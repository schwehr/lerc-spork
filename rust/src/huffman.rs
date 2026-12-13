// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Canonical 8-bit Huffman codec matching `Huffman.{h,cpp}` and libc++ `std::priority_queue`.

#![forbid(unsafe_code)]

use alloc::vec::Vec;
use core::cmp::Reverse;
use core::num::NonZeroU32;

use crate::bitstuffer2;
use crate::error::{ErrCode, LercResult};
use crate::limits::{
    try_extend_from_slice, try_push, try_push_i32_le, try_vec_filled, try_vec_with_capacity,
    try_vec_zeroed, ByteReader,
};

/// Maximum supported histogram size (`1 << 15 = 32768`).
pub const MAX_HISTO_SIZE: usize = 1 << 15;
const MAX_NUM_BITS_LUT: usize = 12;

/// Canonical Huffman symbol table entry: `(code_length_bits, canonical_code)`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct HuffmanCode {
    pub len: u16,
    pub code: u32,
}

#[derive(Copy, Clone, Debug)]
struct ArenaNode {
    value: i16,
    child0: Option<usize>,
    child1: Option<usize>,
}

#[derive(Copy, Clone, Debug)]
struct HeapItem {
    weight: i32,
    node_idx: usize,
}

/// Binary max-heap matching libc++ `std::priority_queue` (`push_heap.h`, `pop_heap.h`,
/// `sift_down.h`) byte-for-byte on weight ties.
struct LibcxxMaxHeap {
    data: Vec<HeapItem>,
}

impl LibcxxMaxHeap {
    fn try_with_capacity(cap: usize) -> LercResult<Self> {
        Ok(Self { data: try_vec_with_capacity(cap)? })
    }

    fn len(&self) -> usize {
        self.data.len()
    }

    /// Matches libc++ `std::__sift_up` (`push_heap.h:31-56`).
    fn sift_up(slice: &mut [HeapItem]) -> LercResult<()> {
        let len = slice.len();
        if len <= 1 {
            return Ok(());
        }
        let mut last = len - 1;
        let mut parent = (len - 2) / 2;
        let parent_item = *slice.get(parent).ok_or(ErrCode::Failed)?;
        let last_item = *slice.get(last).ok_or(ErrCode::Failed)?;
        if parent_item.weight < last_item.weight {
            loop {
                let p_val = *slice.get(parent).ok_or(ErrCode::Failed)?;
                let dst = slice.get_mut(last).ok_or(ErrCode::Failed)?;
                *dst = p_val;
                last = parent;
                if parent == 0 {
                    break;
                }
                parent = (parent - 1) / 2;
                let next_p = *slice.get(parent).ok_or(ErrCode::Failed)?;
                if next_p.weight >= last_item.weight {
                    break;
                }
            }
            let dst = slice.get_mut(last).ok_or(ErrCode::Failed)?;
            *dst = last_item;
        }
        Ok(())
    }

    fn push(&mut self, item: HeapItem) -> LercResult<()> {
        try_push(&mut self.data, item)?;
        Self::sift_up(&mut self.data)
    }

    fn top(&self) -> LercResult<HeapItem> {
        self.data.first().copied().ok_or(ErrCode::Failed)
    }

    /// Matches libc++ `std::__pop_heap` + `__floyd_sift_down` (`pop_heap.h:34-59`,
    /// `sift_down.h:84-113`).
    fn pop(&mut self) -> LercResult<HeapItem> {
        let len = self.data.len();
        if len <= 1 {
            return self.data.pop().ok_or(ErrCode::Failed);
        }
        let top = *self.data.first().ok_or(ErrCode::Failed)?;
        let mut hole: usize = 0;
        loop {
            let mut child = 2 * hole + 1;
            if child + 1 < len {
                let left = *self.data.get(child).ok_or(ErrCode::Failed)?;
                let right = *self.data.get(child + 1).ok_or(ErrCode::Failed)?;
                if left.weight < right.weight {
                    child += 1;
                }
            }
            let child_item = *self.data.get(child).ok_or(ErrCode::Failed)?;
            let hole_slot = self.data.get_mut(hole).ok_or(ErrCode::Failed)?;
            *hole_slot = child_item;
            hole = child;
            if hole > (len - 2) / 2 {
                break;
            }
        }

        let last_idx = len - 1;
        let last_item = self.data.pop().ok_or(ErrCode::Failed)?;
        if hole != last_idx {
            let hole_slot = self.data.get_mut(hole).ok_or(ErrCode::Failed)?;
            *hole_slot = last_item;
            let prefix = self.data.get_mut(..=hole).ok_or(ErrCode::Failed)?;
            Self::sift_up(prefix)?;
        }
        Ok(top)
    }
}

/// Compact 4-byte LUT slot (`len < 0` indicates tree traversal required).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct LutEntry {
    len: i16,
    sym: i16,
}

/// Compact 12-byte Huffman fallback tree node (`NonZeroU32` since root `0` is never a child).
#[derive(Copy, Clone, Debug)]
struct DecodeTreeNode {
    value: i16,
    child0: Option<NonZeroU32>,
    child1: Option<NonZeroU32>,
}

/// Complete Huffman encoder/decoder state (`Huffman`).
#[derive(Clone, Debug, Default)]
pub struct Huffman {
    code_table: Vec<HuffmanCode>,
    decode_lut: Vec<LutEntry>,
    num_bits_lut: usize,
    num_bits_to_skip_in_tree: usize,
    tree_nodes: Vec<DecodeTreeNode>,
}

impl Huffman {
    /// Creates an empty `Huffman` instance.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            code_table: Vec::new(),
            decode_lut: Vec::new(),
            num_bits_lut: 0,
            num_bits_to_skip_in_tree: 0,
            tree_nodes: Vec::new(),
        }
    }

    /// Returns the symbol code table.
    #[must_use]
    pub fn codes(&self) -> &[HuffmanCode] {
        &self.code_table
    }

    /// Sets an externally provided code table and clears any stale decode LUT/tree.
    pub fn set_codes(&mut self, codes: Vec<HuffmanCode>) -> LercResult<()> {
        if codes.is_empty() || codes.len() >= MAX_HISTO_SIZE {
            return Err(ErrCode::Failed);
        }
        self.clear_decode_state();
        self.code_table = codes;
        Ok(())
    }

    /// Clears code table, LUT, and decode tree.
    pub fn clear(&mut self) {
        self.code_table.clear();
        self.clear_decode_state();
    }

    fn clear_decode_state(&mut self) {
        self.decode_lut.clear();
        self.num_bits_lut = 0;
        self.num_bits_to_skip_in_tree = 0;
        self.tree_nodes.clear();
    }

    /// Computes canonical Huffman codes from `histo` (`Huffman::ComputeCodes`, `Huffman.cpp:36-82`).
    pub fn compute_codes(&mut self, histo: &[i32]) -> LercResult<()> {
        if histo.is_empty() || histo.len() >= MAX_HISTO_SIZE {
            return Err(ErrCode::Failed);
        }
        self.clear_decode_state();

        let mut arena: Vec<ArenaNode> = try_vec_with_capacity(histo.len() * 2)?;
        let mut pq = LibcxxMaxHeap::try_with_capacity(histo.len())?;

        for (i, &cnt) in histo.iter().enumerate() {
            if cnt > 0 {
                let node_idx = arena.len();
                let weight = cnt.wrapping_neg();
                try_push(&mut arena, ArenaNode { value: i as i16, child0: None, child1: None })?;
                pq.push(HeapItem { weight, node_idx })?;
            }
        }

        if pq.len() < 2 {
            return Err(ErrCode::Failed);
        }

        while pq.len() > 1 {
            let c0 = pq.pop()?;
            let c1 = pq.pop()?;
            let weight = c0.weight.wrapping_add(c1.weight);
            let node_idx = arena.len();
            try_push(
                &mut arena,
                ArenaNode { value: -1, child0: Some(c0.node_idx), child1: Some(c1.node_idx) },
            )?;
            pq.push(HeapItem { weight, node_idx })?;
        }

        self.code_table = try_vec_zeroed(histo.len())?;
        let root_idx = pq.top()?.node_idx;
        tree_to_lut(&arena, root_idx, 0, 0, &mut self.code_table)?;
        self.convert_codes_to_canonical()
    }

    /// Computes total encoded byte size (`header + code table + compressed payload + 1 guard u32`)
    /// and average bits per symbol (`Huffman::ComputeCompressedSize`, `Huffman.cpp:86-117`).
    pub fn compute_compressed_size(&self, histo: &[i32]) -> LercResult<(usize, f64)> {
        if histo.is_empty() || histo.len() >= MAX_HISTO_SIZE || histo.len() != self.code_table.len()
        {
            return Err(ErrCode::Failed);
        }

        let table_bytes = self.compute_num_bytes_code_table()?;
        let mut num_bits: i64 = 0;
        let mut num_elem: i64 = 0;

        for (&cnt, code) in histo.iter().zip(self.code_table.iter()) {
            if cnt > 0 {
                num_bits += i64::from(cnt) * i64::from(code.len);
                num_elem += i64::from(cnt);
            }
        }

        if num_elem == 0 {
            return Err(ErrCode::Failed);
        }

        // `+ 1` trailing u32 word prevents decode LUT read-ahead past end of buffer.
        let num_uints = ((((num_bits + 7) >> 3) + 3) >> 2) + 1;
        let n_bytes = 4 * num_uints + (table_bytes as i64);
        if n_bytes > i64::from(i32::MAX) {
            return Err(ErrCode::Failed);
        }

        let n_bytes_usize = usize::try_from(n_bytes).map_err(|_| ErrCode::Failed)?;
        let avg_bpp = (8.0 * (n_bytes as f64)) / (num_elem as f64);
        Ok((n_bytes_usize, avg_bpp))
    }

    /// Computes byte size of the serialized code table (`Huffman::ComputeNumBytesCodeTable`).
    pub fn compute_num_bytes_code_table(&self) -> LercResult<usize> {
        let (i0, i1, max_len) = self.get_range()?;
        let size = self.code_table.len();
        let mut sum: i32 = 0;
        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let len = i32::from(self.code_table.get(k).ok_or(ErrCode::Failed)?.len);
            sum += len;
        }

        let num_elem = u32::try_from(i1 - i0).map_err(|_| ErrCode::Failed)?;
        let len_bytes = bitstuffer2::compute_num_bytes_needed_simple(num_elem, max_len as u32)?;
        let num_uints = (((sum + 7) >> 3) + 3) >> 2;
        Ok(16 + len_bytes + (4 * num_uints as usize))
    }

    /// Writes canonical Huffman code table header and bit-stuffed lengths/codes (`WriteCodeTable`).
    pub fn write_code_table(&self, out: &mut Vec<u8>, lerc2_version: i32) -> LercResult<()> {
        let (i0, i1, _max_len) = self.get_range()?;
        let table_bytes = self.compute_num_bytes_code_table()?;
        out.try_reserve(table_bytes).map_err(|_| ErrCode::Failed)?;

        let size = self.code_table.len();
        let mut data_vec = try_vec_zeroed::<u32>(i1 - i0)?;
        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let len = u32::from(self.code_table.get(k).ok_or(ErrCode::Failed)?.len);
            let dst = data_vec.get_mut(i - i0).ok_or(ErrCode::Failed)?;
            *dst = len;
        }

        try_push_i32_le(out, 4)?; // Huffman version 4 = canonical codes
        try_push_i32_le(out, size as i32)?;
        try_push_i32_le(out, i0 as i32)?;
        try_push_i32_le(out, i1 as i32)?;

        bitstuffer2::encode_simple(out, &data_vec, lerc2_version)?;
        self.bit_stuff_codes(out, i0, i1)
    }

    /// Reads Huffman code table (`Huffman::ReadCodeTable`, `Huffman.cpp:176-240`).
    pub fn read_code_table(
        &mut self,
        reader: &mut ByteReader<'_>,
        lerc2_version: i32,
    ) -> LercResult<()> {
        self.clear_decode_state();

        let version = reader.read_i32_le()?;
        let size_i32 = reader.read_i32_le()?;
        let i0_i32 = reader.read_i32_le()?;
        let i1_i32 = reader.read_i32_le()?;

        if version < 2 {
            return Err(ErrCode::Failed);
        }
        if i0_i32 >= i1_i32 || i0_i32 < 0 || size_i32 <= 0 || size_i32 > MAX_HISTO_SIZE as i32 {
            return Err(ErrCode::Failed);
        }

        let size = size_i32 as usize;
        let i0 = i0_i32 as usize;
        let i1 = i1_i32 as usize;

        if get_index_wrap_around(i0, size) >= size || get_index_wrap_around(i1 - 1, size) >= size {
            return Err(ErrCode::Failed);
        }

        let len_count = i1 - i0;
        let lengths = bitstuffer2::decode(reader, len_count, lerc2_version)?;
        if lengths.len() != len_count {
            return Err(ErrCode::Failed);
        }

        let mut table = try_vec_zeroed::<HuffmanCode>(size)?;
        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let len_u32 = *lengths.get(i - i0).ok_or(ErrCode::Failed)?;
            let slot = table.get_mut(k).ok_or(ErrCode::Failed)?;
            // Matches C++ `(unsigned short)dataVec[i - i0]` truncation (`Huffman.cpp:226`).
            slot.len = len_u32 as u16;
        }
        self.code_table = table;

        self.bit_unstuff_codes(reader, i0, i1)
    }

    /// Builds the 12-bit decode LUT and fallback arena tree (`Huffman::BuildTreeFromCodes`,
    /// `Huffman.cpp:244-336`), returning `num_bits_lut`.
    ///
    /// Rejects out-of-range canonical codes (`len < 32 && code >= (1u32 << len)`) to prevent C++
    /// LUT heap-overflow UB (`Huffman.cpp:274-279`). Keeps `self` unchanged on error.
    pub fn build_tree_from_codes(&mut self) -> LercResult<usize> {
        let (i0, i1, max_len) = self.get_range()?;
        let size = self.code_table.len();
        let b_need_tree = max_len > MAX_NUM_BITS_LUT;
        let num_bits_lut = max_len.min(MAX_NUM_BITS_LUT);
        let size_lut = 1usize << num_bits_lut;

        let mut decode_lut = try_vec_filled(size_lut, LutEntry { len: -1, sym: -1 })?;
        let mut min_num_zero_bits: usize = 32;

        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let entry = *self.code_table.get(k).ok_or(ErrCode::Failed)?;
            let len = usize::from(entry.len);
            if len == 0 {
                continue;
            }
            if len < 32 && entry.code >= (1u32 << len) {
                return Err(ErrCode::Failed);
            }

            if len <= num_bits_lut {
                let shift = num_bits_lut - len;
                let base_code = (entry.code as usize) << shift;
                let num_entries = 1usize << shift;
                let lut_entry = LutEntry { len: len as i16, sym: k as i16 };
                decode_lut
                    .get_mut(base_code..base_code + num_entries)
                    .ok_or(ErrCode::Failed)?
                    .fill(lut_entry);
            } else {
                let mut shift = 1usize;
                let mut c = entry.code >> 1;
                while c != 0 {
                    c >>= 1;
                    shift += 1;
                }
                min_num_zero_bits = min_num_zero_bits.min(len - shift);
            }
        }

        let num_bits_to_skip = if b_need_tree { min_num_zero_bits } else { 0 };
        let mut tree_nodes: Vec<DecodeTreeNode> = Vec::new();
        if b_need_tree {
            try_push(&mut tree_nodes, DecodeTreeNode { value: -1, child0: None, child1: None })?;
            for i in i0..i1 {
                let k = get_index_wrap_around(i, size);
                let entry = *self.code_table.get(k).ok_or(ErrCode::Failed)?;
                let len = usize::from(entry.len);
                if len <= num_bits_lut {
                    continue;
                }

                let mut cur_idx: usize = 0;
                let mut j = len - num_bits_to_skip;
                while j > 0 {
                    j -= 1;
                    let bit = (entry.code >> j) & 1;
                    let next_opt = {
                        let cur = tree_nodes.get(cur_idx).ok_or(ErrCode::Failed)?;
                        if bit != 0 {
                            cur.child1
                        } else {
                            cur.child0
                        }
                    };
                    let next_idx = if let Some(existing) = next_opt {
                        existing.get() as usize
                    } else {
                        let new_idx = tree_nodes.len();
                        let nonzero = u32::try_from(new_idx)
                            .ok()
                            .and_then(NonZeroU32::new)
                            .ok_or(ErrCode::Failed)?;
                        try_push(
                            &mut tree_nodes,
                            DecodeTreeNode { value: -1, child0: None, child1: None },
                        )?;
                        let cur = tree_nodes.get_mut(cur_idx).ok_or(ErrCode::Failed)?;
                        if bit != 0 {
                            cur.child1 = Some(nonzero);
                        } else {
                            cur.child0 = Some(nonzero);
                        }
                        new_idx
                    };
                    cur_idx = next_idx;
                    if j == 0 {
                        let leaf = tree_nodes.get_mut(cur_idx).ok_or(ErrCode::Failed)?;
                        leaf.value = k as i16;
                    }
                }
            }
        }

        self.decode_lut = decode_lut;
        self.num_bits_lut = num_bits_lut;
        self.num_bits_to_skip_in_tree = num_bits_to_skip;
        self.tree_nodes = tree_nodes;
        Ok(num_bits_lut)
    }

    /// Pushes one variable-length Huffman code MSB-first into LE 32-bit word stream `out`
    /// (`Huffman::PushValue`, `Huffman.h:219-256`).
    ///
    /// Note: Eagerly appends the 4-byte word when entering a word (`*bit_pos == 0` or on word
    /// wrap), so callers only need to append **one** trailing `[0u8; 4]` guard word before decoding
    /// (`Huffman::ComputeCompressedSize` `+ 1` u32 guard).
    pub fn push_value(
        out: &mut Vec<u8>,
        bit_pos: &mut usize,
        value: u32,
        len: usize,
    ) -> LercResult<()> {
        if *bit_pos >= 32 || len == 0 || len > 32 {
            return Err(ErrCode::Failed);
        }

        if 32 - *bit_pos >= len {
            if *bit_pos == 0 {
                try_extend_from_slice(out, &[0u8; 4])?;
            }
            let word_start = out.len().checked_sub(4).ok_or(ErrCode::Failed)?;
            let word_slice = out.get_mut(word_start..).ok_or(ErrCode::Failed)?;
            let word_arr: [u8; 4] = word_slice.try_into().map_err(|_| ErrCode::Failed)?;
            let temp = u32::from_le_bytes(word_arr) | (value << (32 - *bit_pos - len));
            word_slice.copy_from_slice(&temp.to_le_bytes());

            *bit_pos += len;
            if *bit_pos == 32 {
                *bit_pos = 0;
            }
        } else {
            let new_bit_pos = *bit_pos + len - 32;
            let word_start = out.len().checked_sub(4).ok_or(ErrCode::Failed)?;
            let word_slice = out.get_mut(word_start..).ok_or(ErrCode::Failed)?;
            let word_arr: [u8; 4] = word_slice.try_into().map_err(|_| ErrCode::Failed)?;
            let hi = u32::from_le_bytes(word_arr) | (value >> new_bit_pos);
            word_slice.copy_from_slice(&hi.to_le_bytes());

            let lo = value << (32 - new_bit_pos);
            try_extend_from_slice(out, &lo.to_le_bytes())?;
            *bit_pos = new_bit_pos;
        }

        Ok(())
    }

    /// Decodes a single symbol from `reader` at `bit_pos` (`Huffman::DecodeOneValue`,
    /// `Huffman.h:145-215`).
    pub fn decode_one_value(
        &self,
        reader: &mut ByteReader<'_>,
        bit_pos: &mut usize,
    ) -> LercResult<usize> {
        let num_bits_lut = self.num_bits_lut;
        if *bit_pos >= 32 || num_bits_lut == 0 || num_bits_lut > MAX_NUM_BITS_LUT {
            return Err(ErrCode::Failed);
        }

        let buf = reader.as_slice();
        let w0_bytes = buf.first_chunk::<4>().ok_or(ErrCode::Failed)?;
        let temp = u32::from_le_bytes(*w0_bytes);
        let mut val_tmp = (temp << *bit_pos) >> (32 - num_bits_lut);

        if 32 - *bit_pos < num_bits_lut {
            let w1_slice = buf.get(4..8).ok_or(ErrCode::Failed)?;
            let w1_bytes: [u8; 4] = w1_slice.try_into().map_err(|_| ErrCode::Failed)?;
            let temp2 = u32::from_le_bytes(w1_bytes);
            val_tmp |= temp2 >> (64 - *bit_pos - num_bits_lut);
        }

        let &lut = self.decode_lut.get(val_tmp as usize).ok_or(ErrCode::Failed)?;
        if lut.len >= 0 {
            *bit_pos += lut.len as usize;
            if *bit_pos >= 32 {
                *bit_pos -= 32;
                reader.skip(4)?;
            }
            return Ok(lut.sym as usize);
        }

        if self.tree_nodes.is_empty() {
            return Err(ErrCode::Failed);
        }

        *bit_pos += self.num_bits_to_skip_in_tree;
        if *bit_pos >= 32 {
            *bit_pos -= 32;
            reader.skip(4)?;
        }

        let mut node_idx: usize = 0;
        while reader.remaining() >= 4 {
            let w0 = reader.as_slice().first_chunk::<4>().ok_or(ErrCode::Failed)?;
            let word = u32::from_le_bytes(*w0);
            let bit = (word << *bit_pos) >> 31;
            *bit_pos += 1;
            if *bit_pos == 32 {
                *bit_pos = 0;
                reader.skip(4)?;
            }

            let cur = self.tree_nodes.get(node_idx).ok_or(ErrCode::Failed)?;
            let next_opt = if bit != 0 { cur.child1 } else { cur.child0 };
            let next_idx = next_opt.ok_or(ErrCode::Failed)?.get() as usize;
            let next_node = self.tree_nodes.get(next_idx).ok_or(ErrCode::Failed)?;
            if next_node.value >= 0 {
                return Ok(next_node.value as usize);
            }
            node_idx = next_idx;
        }

        Err(ErrCode::Failed)
    }

    fn get_range(&self) -> LercResult<(usize, usize, usize)> {
        if self.code_table.is_empty() || self.code_table.len() >= MAX_HISTO_SIZE {
            return Err(ErrCode::Failed);
        }

        let size = self.code_table.len();
        let mut i = 0usize;
        while i < size && self.code_table.get(i).ok_or(ErrCode::Failed)?.len == 0 {
            i += 1;
        }
        let mut i0 = i;

        let mut j_rev = size;
        while j_rev > 0 && self.code_table.get(j_rev - 1).ok_or(ErrCode::Failed)?.len == 0 {
            j_rev -= 1;
        }
        let mut i1 = j_rev;

        if i1 <= i0 {
            return Err(ErrCode::Failed);
        }

        let mut best_start = 0usize;
        let mut best_run = 0usize;
        let mut j = 0usize;
        while j < size {
            while j < size && self.code_table.get(j).ok_or(ErrCode::Failed)?.len > 0 {
                j += 1;
            }
            let k0 = j;
            while j < size && self.code_table.get(j).ok_or(ErrCode::Failed)?.len == 0 {
                j += 1;
            }
            let run = j - k0;
            if run > best_run {
                best_start = k0;
                best_run = run;
            }
        }

        if size - best_run < i1 - i0 {
            i0 = best_start + best_run;
            i1 = best_start + size;
        }

        let mut max_len = 0usize;
        for idx in i0..i1 {
            let k = get_index_wrap_around(idx, size);
            let len = usize::from(self.code_table.get(k).ok_or(ErrCode::Failed)?.len);
            max_len = max_len.max(len);
        }

        if max_len == 0 || max_len > 32 {
            return Err(ErrCode::Failed);
        }

        Ok((i0, i1, max_len))
    }

    fn convert_codes_to_canonical(&mut self) -> LercResult<()> {
        let table_size = self.code_table.len();
        let table_size_i32 = table_size as i32;
        let mut sort_vec = try_vec_zeroed::<(i32, usize)>(table_size)?;

        for (i, code) in self.code_table.iter().enumerate() {
            if code.len > 0 {
                let key = i32::from(code.len) * table_size_i32 - (i as i32);
                *sort_vec.get_mut(i).ok_or(ErrCode::Failed)? = (key, i);
            }
        }

        sort_vec.sort_unstable_by_key(|b| Reverse(b.0));

        let first = sort_vec.first().ok_or(ErrCode::Failed)?;
        let mut code_len = self.code_table.get(first.1).ok_or(ErrCode::Failed)?.len;
        let mut code_canonical: u32 = 0;

        for &(key, idx) in &sort_vec {
            if key <= 0 {
                break;
            }
            let target_len = self.code_table.get(idx).ok_or(ErrCode::Failed)?.len;
            let delta = code_len - target_len;
            code_canonical >>= delta;
            code_len -= delta;
            let slot = self.code_table.get_mut(idx).ok_or(ErrCode::Failed)?;
            slot.code = code_canonical;
            code_canonical = code_canonical.wrapping_add(1);
        }

        Ok(())
    }

    fn bit_stuff_codes(&self, out: &mut Vec<u8>, i0: usize, i1: usize) -> LercResult<()> {
        let size = self.code_table.len();
        let mut bit_pos: usize = 0;
        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let entry = *self.code_table.get(k).ok_or(ErrCode::Failed)?;
            if entry.len > 0 {
                Self::push_value(out, &mut bit_pos, entry.code, usize::from(entry.len))?;
            }
        }
        Ok(())
    }

    fn bit_unstuff_codes(
        &mut self,
        reader: &mut ByteReader<'_>,
        i0: usize,
        i1: usize,
    ) -> LercResult<()> {
        let size = self.code_table.len();
        let mut bit_pos: usize = 0;

        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let len = usize::from(self.code_table.get(k).ok_or(ErrCode::Failed)?.len);
            if len == 0 {
                continue;
            }
            if len > 32 || reader.remaining() < 4 {
                return Err(ErrCode::Failed);
            }

            let w0_bytes = reader.as_slice().first_chunk::<4>().ok_or(ErrCode::Failed)?;
            let temp0 = u32::from_le_bytes(*w0_bytes);
            let mut code = (temp0 << bit_pos) >> (32 - len);

            if 32 - bit_pos >= len {
                bit_pos += len;
                if bit_pos == 32 {
                    bit_pos = 0;
                    reader.skip(4)?;
                }
            } else {
                bit_pos = bit_pos + len - 32;
                reader.skip(4)?;
                let w1_bytes = reader.as_slice().first_chunk::<4>().ok_or(ErrCode::Failed)?;
                let temp1 = u32::from_le_bytes(*w1_bytes);
                code |= temp1 >> (32 - bit_pos);
            }

            let slot = self.code_table.get_mut(k).ok_or(ErrCode::Failed)?;
            slot.code = code;
        }

        reader.skip(if bit_pos > 0 { 4 } else { 0 })?;

        Ok(())
    }
}

/// Fast 64-bit register accumulator writer matching `Huffman::push_value` bit-for-bit.
pub struct HuffmanBitWriter {
    acc: u64,
    bit_pos: u32,
}

impl Default for HuffmanBitWriter {
    fn default() -> Self {
        Self::new()
    }
}

impl HuffmanBitWriter {
    /// Creates an empty writer.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { acc: 0, bit_pos: 0 }
    }

    /// Appends `len` MSB-first bits of `code` and flushes full 32-bit little-endian words.
    #[inline]
    pub fn push(&mut self, out: &mut Vec<u8>, code: u32, len: u32) -> LercResult<()> {
        if self.bit_pos >= 32 || len == 0 || len > 32 {
            return Err(ErrCode::Failed);
        }
        let shift = 64u32.wrapping_sub(self.bit_pos).wrapping_sub(len);
        self.acc |= u64::from(code) << shift;
        self.bit_pos = self.bit_pos.wrapping_add(len);
        if self.bit_pos >= 32 {
            let word = (self.acc >> 32) as u32;
            if out.capacity().saturating_sub(out.len()) < 4 {
                out.try_reserve(4).map_err(|_| ErrCode::Failed)?;
            }
            out.extend_from_slice(&word.to_le_bytes());
            self.acc <<= 32;
            self.bit_pos = self.bit_pos.wrapping_sub(32);
        }
        Ok(())
    }

    /// Flushes any partial trailing word plus the 4-byte guard word expected by LUT decoders.
    pub fn finish(self, out: &mut Vec<u8>) -> LercResult<()> {
        let extra = if self.bit_pos > 0 { 8 } else { 4 };
        if out.capacity().saturating_sub(out.len()) < extra {
            out.try_reserve(extra).map_err(|_| ErrCode::Failed)?;
        }
        if self.bit_pos > 0 {
            let word = (self.acc >> 32) as u32;
            out.extend_from_slice(&word.to_le_bytes());
        }
        out.extend_from_slice(&[0u8; 4]);
        Ok(())
    }
}

/// Fast 64-bit LUT bit decoder matching `Huffman::decode_one_value` bit-for-bit.
pub struct HuffmanBitDecoder<'a> {
    buf: u64,
    avail: u32,
    chunks: core::slice::Iter<'a, [u8; 4]>,
    chunks_pulled: usize,
    lut: &'a [LutEntry],
    lut_shift: u32,
    num_bits_lut: u32,
    num_bits_to_skip: u32,
    tree_nodes: &'a [DecodeTreeNode],
}

impl<'a> HuffmanBitDecoder<'a> {
    /// Creates a fast decoder bound to `huffman` and the current `reader` position.
    pub fn new(huffman: &'a Huffman, reader: &ByteReader<'a>) -> LercResult<Self> {
        let num_bits_lut = huffman.num_bits_lut;
        if num_bits_lut == 0 || num_bits_lut > MAX_NUM_BITS_LUT {
            return Err(ErrCode::Failed);
        }
        let (chunks, _) = reader.as_slice().as_chunks::<4>();
        let mut dec = Self {
            buf: 0,
            avail: 0,
            chunks: chunks.iter(),
            chunks_pulled: 0,
            lut: &huffman.decode_lut,
            lut_shift: 64 - (num_bits_lut as u32),
            num_bits_lut: num_bits_lut as u32,
            num_bits_to_skip: huffman.num_bits_to_skip_in_tree as u32,
            tree_nodes: &huffman.tree_nodes,
        };
        dec.refill_one();
        dec.refill_one();
        Ok(dec)
    }

    #[inline(always)]
    fn refill_one(&mut self) -> bool {
        if self.avail <= 32
            && let Some(&c) = self.chunks.next()
        {
            self.buf |= u64::from(u32::from_le_bytes(c)) << (32u32.wrapping_sub(self.avail));
            self.avail = self.avail.wrapping_add(32);
            self.chunks_pulled = self.chunks_pulled.wrapping_add(1);
            true
        } else {
            false
        }
    }

    /// Decodes the next symbol using the in-register 64-bit buffer + LUT fast path.
    #[inline(always)]
    pub fn decode_next(&mut self) -> LercResult<usize> {
        if self.avail < 32 {
            if let Some(&c) = self.chunks.next() {
                self.buf |= u64::from(u32::from_le_bytes(c)) << (32u32.wrapping_sub(self.avail));
                self.avail = self.avail.wrapping_add(32);
                self.chunks_pulled = self.chunks_pulled.wrapping_add(1);
            } else if self.avail < self.num_bits_lut {
                return Err(ErrCode::Failed);
            }
        }
        let lut_idx = (self.buf >> self.lut_shift) as usize;
        let &lut = self.lut.get(lut_idx).ok_or(ErrCode::Failed)?;
        if lut.len >= 0 {
            let len = lut.len as u32;
            self.buf <<= len;
            self.avail = self.avail.wrapping_sub(len);
            return Ok(lut.sym as usize);
        }
        self.decode_tree_slow()
    }

    #[cold]
    fn decode_tree_slow(&mut self) -> LercResult<usize> {
        if self.tree_nodes.is_empty() {
            return Err(ErrCode::Failed);
        }
        let skip = self.num_bits_to_skip;
        if skip > 0 {
            if self.avail < skip {
                let _ = self.refill_one();
                if self.avail < skip {
                    return Err(ErrCode::Failed);
                }
            }
            self.buf <<= skip;
            self.avail = self.avail.wrapping_sub(skip);
        }

        let mut node_idx: usize = 0;
        loop {
            if self.avail == 0 && !self.refill_one() {
                return Err(ErrCode::Failed);
            }
            let bit = self.buf >> 63;
            self.buf <<= 1;
            self.avail = self.avail.wrapping_sub(1);

            let cur = self.tree_nodes.get(node_idx).ok_or(ErrCode::Failed)?;
            let next_opt = if bit != 0 { cur.child1 } else { cur.child0 };
            let next_idx = next_opt.ok_or(ErrCode::Failed)?.get() as usize;
            let next_node = self.tree_nodes.get(next_idx).ok_or(ErrCode::Failed)?;
            if next_node.value >= 0 {
                return Ok(next_node.value as usize);
            }
            node_idx = next_idx;
        }
    }

    /// Specialized fast path for `DeltaHuffman` with `all_valid` and `n_depth == 1` or `3`.
    pub fn decode_delta_all_valid(
        &mut self,
        dst: &mut [u8],
        width: usize,
        height: usize,
        n_depth: usize,
        offset: i32,
    ) -> LercResult<()> {
        if !(n_depth == 1 || n_depth == 3) {
            return Err(ErrCode::Failed);
        }
        macro_rules! dispatch_bits {
            ($bits:expr, $lut_len:expr) => {
                if n_depth == 1 {
                    self.decode_delta_fixed::<1, $bits, $lut_len>(dst, width, height, offset)
                } else {
                    self.decode_delta_fixed::<3, $bits, $lut_len>(dst, width, height, offset)
                }
            };
        }
        match self.num_bits_lut {
            1 => dispatch_bits!(1, 2),
            2 => dispatch_bits!(2, 4),
            3 => dispatch_bits!(3, 8),
            4 => dispatch_bits!(4, 16),
            5 => dispatch_bits!(5, 32),
            6 => dispatch_bits!(6, 64),
            7 => dispatch_bits!(7, 128),
            8 => dispatch_bits!(8, 256),
            9 => dispatch_bits!(9, 512),
            10 => dispatch_bits!(10, 1024),
            11 => dispatch_bits!(11, 2048),
            12 => dispatch_bits!(12, 4096),
            _ => Err(ErrCode::Failed),
        }
    }

    fn decode_delta_fixed<const STRIDE: usize, const BITS: u32, const LUT_LEN: usize>(
        &mut self,
        dst: &mut [u8],
        width: usize,
        height: usize,
        offset: i32,
    ) -> LercResult<()> {
        let lut: &[LutEntry; LUT_LEN] = self.lut.first_chunk::<LUT_LEN>().ok_or(ErrCode::Failed)?;
        let expected_len =
            width.checked_mul(height).and_then(|p| p.checked_mul(STRIDE)).ok_or(ErrCode::Failed)?;
        if dst.len() < expected_len || width == 0 {
            return Err(ErrCode::Failed);
        }
        if expected_len == 0 {
            return Ok(());
        }

        let mut buf = self.buf;
        let mut avail = self.avail;
        let mut chunks = self.chunks.clone();
        let mut init_rem = chunks.len();

        macro_rules! next_sym {
            () => {{
                if avail < 32 {
                    if let Some(&c) = chunks.next() {
                        buf |= u64::from(u32::from_le_bytes(c)) << (32u32.wrapping_sub(avail));
                        avail = avail.wrapping_add(32);
                    } else if avail < BITS {
                        return Err(ErrCode::Failed);
                    }
                }
                let entry = *lut.get((buf >> (64 - BITS)) as usize).ok_or(ErrCode::Failed)?;
                if entry.len >= 0 {
                    let len = entry.len as u32;
                    buf <<= len;
                    avail = avail.wrapping_sub(len);
                    i32::from(entry.sym)
                } else {
                    self.buf = buf;
                    self.avail = avail;
                    self.chunks_pulled = self.chunks_pulled.wrapping_add(init_rem - chunks.len());
                    self.chunks = chunks.clone();
                    let sym = self.decode_tree_slow()? as i32;
                    buf = self.buf;
                    avail = self.avail;
                    chunks = self.chunks.clone();
                    init_rem = chunks.len();
                    sym
                }
            }};
        }

        if STRIDE == 1 {
            let mut row0_prev = 0u8;
            for row in dst.chunks_exact_mut(width).take(height) {
                if let Some((first_slot, tail)) = row.split_first_mut() {
                    let first_sym = next_sym!();
                    let mut prev = row0_prev.wrapping_add(first_sym.wrapping_sub(offset) as u8);
                    *first_slot = prev;
                    row0_prev = prev;
                    for slot in tail {
                        let sym = next_sym!();
                        prev = prev.wrapping_add(sym.wrapping_sub(offset) as u8);
                        *slot = prev;
                    }
                }
            }
        } else {
            let row_stride = width.checked_mul(3).ok_or(ErrCode::Failed)?;
            let exact_dst = dst.get_mut(..expected_len).ok_or(ErrCode::Failed)?;
            for i_depth in 0..3 {
                let mut row0_prev = 0u8;
                for row in exact_dst.chunks_exact_mut(row_stride) {
                    let (pix_chunks, _) = row.as_chunks_mut::<3>();
                    if let Some((first_pix, tail_pix)) = pix_chunks.split_first_mut() {
                        let first_sym = next_sym!();
                        let mut prev = row0_prev.wrapping_add(first_sym.wrapping_sub(offset) as u8);
                        match i_depth {
                            0 => {
                                first_pix[0] = prev;
                                row0_prev = prev;
                                for [s0, _, _] in tail_pix {
                                    let sym = next_sym!();
                                    prev = prev.wrapping_add(sym.wrapping_sub(offset) as u8);
                                    *s0 = prev;
                                }
                            }
                            1 => {
                                first_pix[1] = prev;
                                row0_prev = prev;
                                for [_, s1, _] in tail_pix {
                                    let sym = next_sym!();
                                    prev = prev.wrapping_add(sym.wrapping_sub(offset) as u8);
                                    *s1 = prev;
                                }
                            }
                            _ => {
                                first_pix[2] = prev;
                                row0_prev = prev;
                                for [_, _, s2] in tail_pix {
                                    let sym = next_sym!();
                                    prev = prev.wrapping_add(sym.wrapping_sub(offset) as u8);
                                    *s2 = prev;
                                }
                            }
                        }
                    }
                }
            }
        }

        self.buf = buf;
        self.avail = avail;
        self.chunks_pulled = self.chunks_pulled.wrapping_add(init_rem - chunks.len());
        self.chunks = chunks;
        Ok(())
    }

    /// Advances `reader` past all consumed words plus LERC2 Huffman's trailing alignment/guard words.
    pub fn finish_lerc2(self, reader: &mut ByteReader<'_>) -> LercResult<()> {
        let total_bits = (self.chunks_pulled as u64)
            .checked_mul(32)
            .and_then(|b| b.checked_sub(u64::from(self.avail)))
            .ok_or(ErrCode::Failed)?;
        let words_consumed = usize::try_from(total_bits / 32).map_err(|_| ErrCode::Failed)?;
        let bit_pos = total_bits & 31;
        let tail_words = usize::from(bit_pos > 0) + 1;
        let skip_bytes = words_consumed
            .checked_add(tail_words)
            .and_then(|w| w.checked_mul(4))
            .ok_or(ErrCode::Failed)?;
        reader.skip(skip_bytes)
    }
}

fn get_index_wrap_around(i: usize, size: usize) -> usize {
    if i < size {
        i
    } else {
        i - size
    }
}

fn tree_to_lut(
    arena: &[ArenaNode],
    node_idx: usize,
    num_bits: u16,
    bits: u32,
    lut: &mut [HuffmanCode],
) -> LercResult<()> {
    let node = arena.get(node_idx).ok_or(ErrCode::Failed)?;
    if let (Some(c0), Some(c1)) = (node.child0, node.child1) {
        if num_bits == 32 {
            return Err(ErrCode::Failed);
        }
        tree_to_lut(arena, c0, num_bits + 1, bits << 1, lut)?;
        tree_to_lut(arena, c1, num_bits + 1, (bits << 1) | 1, lut)?;
        Ok(())
    } else {
        let val = usize::try_from(node.value).map_err(|_| ErrCode::Failed)?;
        let slot = lut.get_mut(val).ok_or(ErrCode::Failed)?;
        *slot = HuffmanCode { len: num_bits, code: bits };
        Ok(())
    }
}

#[cfg(test)]
#[path = "huffman_tests.rs"]
mod tests;
