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
use core::num::NonZeroU32;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bitstuffer2;
use crate::error::{ErrCode, LercResult};
use crate::limits::{
    try_extend_from_slice, try_push, try_push_i32_le, try_vec_filled, try_vec_with_capacity,
    try_vec_zeroed, ByteReader,
};

/// Maximum supported histogram size (`1 << 15 = 32768`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_HISTO_SIZE: usize = 32_768;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_NUM_BITS_LUT: usize = 12;

/// Canonical Huffman symbol table entry: `(code_length_bits, canonical_code)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct HuffmanCode {
    pub len: u16,
    pub code: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug)]
struct ArenaNode {
    value: i16,
    child0: Option<usize>,
    child1: Option<usize>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug)]
struct HeapItem {
    weight: i32,
    node_idx: usize,
}

/// Binary max-heap matching libc++ `std::priority_queue` (`push_heap.h`, `pop_heap.h`,
/// `sift_down.h`) byte-for-byte on weight ties.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct LibcxxMaxHeap {
    data: Vec<HeapItem>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LibcxxMaxHeap {
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(h) => h.data@.len() == 0,
                Err(e) => e == ErrCode::Failed,
            }
    ))]
    fn try_with_capacity(cap: usize) -> LercResult<Self> {
        Ok(Self { data: try_vec_with_capacity(cap)? })
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == self.data@.len(),
    ))]
    fn len(&self) -> usize {
        self.data.len()
    }

    /// Matches libc++ `std::__sift_up` (`push_heap.h:31-56`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            final(slice)@.len() == old(slice)@.len(),
            ret is Ok,
    ))]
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
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == slice@.len(),
                    len == old(slice)@.len(),
                    len >= 2,
                    last < len,
                invariant_except_break
                    parent < last,
                decreases parent,
            ))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok ==> final(self).data@.len() == old(self).data@.len() + 1,
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    fn push(&mut self, item: HeapItem) -> LercResult<()> {
        try_push(&mut self.data, item)?;
        Self::sift_up(&mut self.data)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            self.data@.len() > 0 ==> ret is Ok && ret.unwrap() == self.data@[0],
            self.data@.len() == 0 ==> ret is Err,
    ))]
    fn top(&self) -> LercResult<HeapItem> {
        self.data.first().copied().ok_or(ErrCode::Failed)
    }

    /// Matches libc++ `std::__pop_heap` + `__floyd_sift_down` (`pop_heap.h:34-59`,
    /// `sift_down.h:84-113`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            old(self).data@.len() == 0 ==> ret is Err && final(self).data@.len() == 0,
            old(self).data@.len() > 0 ==> ret is Ok && final(self).data@.len() == old(self).data@.len() - 1,
    ))]
    fn pop(&mut self) -> LercResult<HeapItem> {
        let len = self.data.len();
        if len <= 1 {
            return self.data.pop().ok_or(ErrCode::Failed);
        }
        let top = *self.data.first().ok_or(ErrCode::Failed)?;
        let mut hole: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == self.data@.len(),
                len == old(self).data@.len(),
                len >= 2,
                hole < len,
            invariant_except_break
                hole <= (len - 2) / 2,
            decreases len - hole,
        ))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct LutEntry {
    len: i16,
    sym: i16,
}

/// Compact 12-byte Huffman fallback tree node (`NonZeroU32` since root `0` is never a child).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug)]
struct DecodeTreeNode {
    value: i16,
    child0: Option<NonZeroU32>,
    child1: Option<NonZeroU32>,
}

/// Complete Huffman encoder/decoder state (`Huffman`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default)]
pub struct Huffman {
    code_table: Vec<HuffmanCode>,
    decode_lut: Vec<LutEntry>,
    num_bits_lut: usize,
    num_bits_to_skip_in_tree: usize,
    tree_nodes: Vec<DecodeTreeNode>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Huffman {
        pub closed spec fn spec_codes(&self) -> Seq<HuffmanCode> {
            self.code_table@
        }

        pub closed spec fn spec_num_bits_lut(&self) -> usize {
            self.num_bits_lut
        }

        pub closed spec fn spec_lut_len(&self) -> nat {
            self.decode_lut@.len()
        }

        pub closed spec fn spec_tree_len(&self) -> nat {
            self.tree_nodes@.len()
        }

        pub closed spec fn spec_skip_bits(&self) -> usize {
            self.num_bits_to_skip_in_tree
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Huffman {
    /// Creates an empty `Huffman` instance.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret.spec_codes().len() == 0,
            ret.spec_lut_len() == 0,
            ret.spec_num_bits_lut() == 0,
            ret.spec_skip_bits() == 0,
            ret.spec_tree_len() == 0,
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret@ == self.spec_codes(),
    ))]
    pub fn codes(&self) -> &[HuffmanCode] {
        &self.code_table
    }

    /// Sets an externally provided code table and clears any stale decode LUT/tree.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok <==> (0 < codes@.len() && codes@.len() < MAX_HISTO_SIZE),
            ret is Ok ==> final(self).spec_codes() == codes@ && final(self).spec_num_bits_lut() == 0,
    ))]
    pub fn set_codes(&mut self, codes: Vec<HuffmanCode>) -> LercResult<()> {
        if codes.is_empty() || codes.len() >= MAX_HISTO_SIZE {
            return Err(ErrCode::Failed);
        }
        self.clear_decode_state();
        self.code_table = codes;
        Ok(())
    }

    /// Clears code table, LUT, and decode tree.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).spec_codes().len() == 0,
            final(self).spec_lut_len() == 0,
            final(self).spec_num_bits_lut() == 0,
            final(self).spec_skip_bits() == 0,
            final(self).spec_tree_len() == 0,
    ))]
    pub fn clear(&mut self) {
        self.code_table.clear();
        self.clear_decode_state();
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).code_table@ == old(self).code_table@,
            final(self).decode_lut@.len() == 0,
            final(self).num_bits_lut == 0,
            final(self).num_bits_to_skip_in_tree == 0,
            final(self).tree_nodes@.len() == 0,
    ))]
    fn clear_decode_state(&mut self) {
        self.decode_lut.clear();
        self.num_bits_lut = 0;
        self.num_bits_to_skip_in_tree = 0;
        self.tree_nodes.clear();
    }

    /// Computes canonical Huffman codes from `histo` (`Huffman::ComputeCodes`, `Huffman.cpp:36-82`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok ==> (
                0 < histo@.len() && histo@.len() < MAX_HISTO_SIZE
                && final(self).spec_codes().len() == histo@.len()
            ),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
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

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                pq.data@.len() >= 1,
            decreases pq.data@.len(),
        ))]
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

        let mut code_table = try_vec_with_capacity::<HuffmanCode>(histo.len())?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                code_table@.len() == _i,
                forall|k: int| 0 <= k < code_table@.len() ==> (#[trigger] code_table@[k]).len == 0,
        ))]
        for _i in 0..histo.len() {
            code_table.push(HuffmanCode { len: 0, code: 0 });
        }
        self.code_table = code_table;
        let root_idx = pq.top()?.node_idx;
        tree_to_lut(&arena, root_idx, 0, 0, &mut self.code_table)?;
        self.convert_codes_to_canonical()
    }

    /// Computes total encoded byte size (`header + code table + compressed payload + 1 guard u32`)
    /// and average bits per symbol (`Huffman::ComputeCompressedSize`, `Huffman.cpp:86-117`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret matches Ok((n_bytes, _)) ==> n_bytes <= i32::MAX as usize,
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    pub fn compute_compressed_size(&self, histo: &[i32]) -> LercResult<(usize, f64)> {
        if histo.is_empty() || histo.len() >= MAX_HISTO_SIZE || histo.len() != self.code_table.len()
        {
            return Err(ErrCode::Failed);
        }

        let table_bytes = self.compute_num_bytes_code_table()?;
        let mut num_bits: i64 = 0;
        let mut num_elem: i64 = 0;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            it =>
            invariant
                histo@.len() < MAX_HISTO_SIZE,
                self.code_table@.len() == histo@.len(),
                0 <= num_bits && num_bits <= (it.index() as int) * (i32::MAX as int) * (u16::MAX as int),
                0 <= num_elem && num_elem <= (it.index() as int) * (i32::MAX as int),
        ))]
        for (&cnt, code) in histo.iter().zip(self.code_table.iter()) {
            if cnt > 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(0 <= (cnt as int) * (code.len as int) <= (i32::MAX as int) * (u16::MAX as int)) by (nonlinear_arith)
                        requires 0 < cnt <= i32::MAX, 0 <= code.len <= u16::MAX;
                    assert(num_bits + (cnt as int) * (code.len as int) <= (MAX_HISTO_SIZE as int) * (i32::MAX as int) * (u16::MAX as int)) by (nonlinear_arith)
                        requires
                            it.index() < MAX_HISTO_SIZE,
                            num_bits <= (it.index() as int) * (i32::MAX as int) * (u16::MAX as int),
                            (cnt as int) * (code.len as int) <= (i32::MAX as int) * (u16::MAX as int);
                    assert(num_elem + (cnt as int) <= (MAX_HISTO_SIZE as int) * (i32::MAX as int)) by (nonlinear_arith)
                        requires
                            it.index() < MAX_HISTO_SIZE,
                            num_elem <= (it.index() as int) * (i32::MAX as int),
                            cnt <= i32::MAX;
                }
                num_bits += i64::from(cnt) * i64::from(code.len);
                num_elem += i64::from(cnt);
            }
        }

        if num_elem == 0 {
            return Err(ErrCode::Failed);
        }

        // `+ 1` trailing u32 word prevents decode LUT read-ahead past end of buffer.
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(0i64 <= num_bits && num_bits <= 0x4000_0000_0000_0000i64) by (nonlinear_arith)
                requires
                    histo@.len() < MAX_HISTO_SIZE,
                    MAX_HISTO_SIZE == 32_768usize,
                    0i64 <= num_bits && num_bits <= (histo@.len() as int) * (i32::MAX as int) * (u16::MAX as int);
            let nb_plus: i64 = (num_bits + 7i64) as i64;
            assert(0i64 <= (nb_plus >> 3i64) && (nb_plus >> 3i64) <= 0x1000_0000_0000_0000i64) by (bit_vector)
                requires 0i64 <= nb_plus && nb_plus <= 0x4000_0000_0000_0007i64;
            let bytes_plus: i64 = ((nb_plus >> 3i64) + 3i64) as i64;
            assert(0i64 <= (bytes_plus >> 2i64) && (bytes_plus >> 2i64) <= 0x0800_0000_0000_0000i64) by (bit_vector)
                requires 0i64 <= bytes_plus && bytes_plus <= 0x1000_0000_0000_0003i64;
        }
        let num_uints = ((((num_bits + 7) >> 3) + 3) >> 2) + 1;
        let Ok(table_bytes_i64) = i64::try_from(table_bytes) else {
            return Err(ErrCode::Failed);
        };
        let n_bytes = (4i64).checked_mul(num_uints).and_then(|v| v.checked_add(table_bytes_i64)).ok_or(ErrCode::Failed)?;
        if n_bytes > i64::from(i32::MAX) {
            return Err(ErrCode::Failed);
        }

        let Ok(n_bytes_usize) = usize::try_from(n_bytes) else {
            return Err(ErrCode::Failed);
        };
        let avg_bpp = (8.0 * (n_bytes as f64)) / (num_elem as f64);
        Ok((n_bytes_usize, avg_bpp))
    }

    /// Computes byte size of the serialized code table (`Huffman::ComputeNumBytesCodeTable`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret matches Ok(n) ==> n >= 16,
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    pub fn compute_num_bytes_code_table(&self) -> LercResult<usize> {
        let (i0, i1, max_len) = self.get_range()?;
        let size = self.code_table.len();
        let mut sum: i32 = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 < size && size < MAX_HISTO_SIZE,
                size == self.code_table@.len(),
                i0 < i1 && i1 - i0 <= size && i1 < 2 * size,
                1 <= max_len && max_len <= 32,
                forall|k: int| 0 <= k < size ==> (#[trigger] self.code_table@[k]).len <= max_len,
                0 <= sum && sum <= ((i - i0) as int) * 32,
        ))]
        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let len = i32::from(self.code_table.get(k).ok_or(ErrCode::Failed)?.len);
            sum += len;
        }

        let Ok(num_elem) = u32::try_from(i1 - i0) else {
            return Err(ErrCode::Failed);
        };
        let len_bytes = bitstuffer2::compute_num_bytes_needed_simple(num_elem, max_len as u32)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let sum_plus: i32 = (sum + 7i32) as i32;
            assert(0i32 <= (sum_plus >> 3i32) && (sum_plus >> 3i32) <= 200_000i32) by (bit_vector)
                requires 0i32 <= sum_plus && sum_plus <= 1_048_583i32;
            let bytes_plus: i32 = ((sum_plus >> 3i32) + 3i32) as i32;
            assert(0i32 <= (bytes_plus >> 2i32) && (bytes_plus >> 2i32) <= 100_000i32) by (bit_vector)
                requires 0i32 <= bytes_plus && bytes_plus <= 200_003i32;
        }
        let num_uints = (((sum + 7) >> 3) + 3) >> 2;
        let code_bytes = (num_uints as usize).checked_mul(4).ok_or(ErrCode::Failed)?;
        let header_and_lens = 16usize.checked_add(len_bytes).ok_or(ErrCode::Failed)?;
        header_and_lens.checked_add(code_bytes).ok_or(ErrCode::Failed)
    }

    /// Writes canonical Huffman code table header and bit-stuffed lengths/codes (`WriteCodeTable`).
    pub fn write_code_table(&self, out: &mut Vec<u8>, lerc2_version: i32) -> LercResult<()> {
        let (i0, i1, _max_len) = self.get_range()?;
        let table_bytes = self.compute_num_bytes_code_table()?;
        if out.try_reserve(table_bytes).is_err() {
            return Err(ErrCode::Failed);
        }

        let size = self.code_table.len();
        let mut data_vec = try_vec_zeroed::<u32>(i1 - i0)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 < size && size < MAX_HISTO_SIZE,
                size == self.code_table@.len(),
                i0 < i1 && i1 - i0 <= size && i1 < 2 * size,
                data_vec@.len() == i1 - i0,
        ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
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

        if i0 >= size || i1 > 2 * size {
            return Err(ErrCode::Failed);
        }
        if get_index_wrap_around(i0, size) >= size || get_index_wrap_around(i1 - 1, size) >= size {
            return Err(ErrCode::Failed);
        }

        let len_count = i1 - i0;
        let lengths = bitstuffer2::decode(reader, len_count, lerc2_version)?;
        if lengths.len() != len_count {
            return Err(ErrCode::Failed);
        }

        let mut table = try_vec_zeroed::<HuffmanCode>(size)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 < size && size <= MAX_HISTO_SIZE,
                i0 < i1 && i1 <= 2 * size,
                table@.len() == size,
                lengths@.len() == i1 - i0,
        ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret matches Ok(n) ==> (
                1 <= n && n <= 12usize
                && final(self).spec_num_bits_lut() == n
                && final(self).spec_lut_len() == (1usize << n)
            ),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    pub fn build_tree_from_codes(&mut self) -> LercResult<usize> {
        let (i0, i1, max_len) = self.get_range()?;
        let size = self.code_table.len();
        let b_need_tree = max_len > MAX_NUM_BITS_LUT;
        let num_bits_lut = max_len.min(MAX_NUM_BITS_LUT);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((1usize << num_bits_lut) <= 4096usize) by (bit_vector)
                requires 1usize <= num_bits_lut && num_bits_lut <= 12usize;
        }
        let size_lut = 1usize << num_bits_lut;

        let mut decode_lut = try_vec_filled(size_lut, LutEntry { len: -1, sym: -1 })?;
        let mut min_num_zero_bits: usize = 32;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 < size && size < MAX_HISTO_SIZE,
                size == self.code_table@.len(),
                i0 < i1 && i1 - i0 <= size && i1 < 2 * size,
                1 <= num_bits_lut && num_bits_lut <= MAX_NUM_BITS_LUT,
                size_lut == (1usize << num_bits_lut),
                decode_lut@.len() == size_lut,
                min_num_zero_bits <= 32,
                forall|k: int| 0 <= k < size ==> (#[trigger] self.code_table@[k]).len <= max_len,
                max_len <= 32,
        ))]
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
                let end = base_code.checked_add(num_entries).ok_or(ErrCode::Failed)?;
                let lut_entry = LutEntry { len: len as i16, sym: k as i16 };
                decode_lut
                    .get_mut(base_code..end)
                    .ok_or(ErrCode::Failed)?
                    .fill(lut_entry);
            } else {
                let mut shift = 1usize;
                let code_val = entry.code;
                let mut c = code_val >> 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(((code_val >> 1u32) >> 31u32) == 0u32) by (bit_vector);
                }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        1 <= shift && shift <= 32,
                        (c >> ((32usize - shift) as u32)) == 0u32,
                    decreases c,
                ))]
                while c != 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert((c >> 1u32) < c) by (bit_vector) requires c != 0u32;
                        let rem_bits: u32 = (32usize - shift) as u32;
                        assert(rem_bits <= 31u32 && (c >> rem_bits) == 0u32 && c != 0u32 ==> rem_bits >= 1u32 && ((c >> 1u32) >> sub(rem_bits, 1u32)) == 0u32) by (bit_vector);
                    }
                    c >>= 1;
                    shift += 1;
                }
                if len >= shift {
                    min_num_zero_bits = min_num_zero_bits.min(len - shift);
                } else {
                    return Err(ErrCode::Failed);
                }
            }
        }

        let num_bits_to_skip = if b_need_tree { min_num_zero_bits } else { 0 };
        let mut tree_nodes: Vec<DecodeTreeNode> = Vec::new();
        if b_need_tree {
            try_push(&mut tree_nodes, DecodeTreeNode { value: -1, child0: None, child1: None })?;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 < size && size < MAX_HISTO_SIZE,
                    size == self.code_table@.len(),
                    i0 < i1 && i1 - i0 <= size && i1 < 2 * size,
                    1 <= num_bits_lut && num_bits_lut <= MAX_NUM_BITS_LUT,
                    max_len <= 32,
                    forall|k: int| 0 <= k < size ==> (#[trigger] self.code_table@[k]).len <= max_len,
            ))]
            for i in i0..i1 {
                let k = get_index_wrap_around(i, size);
                let entry = *self.code_table.get(k).ok_or(ErrCode::Failed)?;
                let len = usize::from(entry.len);
                if len <= num_bits_lut {
                    continue;
                }

                let mut cur_idx: usize = 0;
                let mut j = len.checked_sub(num_bits_to_skip).ok_or(ErrCode::Failed)?;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        j <= 32,
                    decreases j,
                ))]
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
                        let Ok(new_idx_u32) = u32::try_from(new_idx) else {
                            return Err(ErrCode::Failed);
                        };
                        let Some(nonzero) = NonZeroU32::new(new_idx_u32) else {
                            return Err(ErrCode::Failed);
                        };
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok ==> *final(bit_pos) < 32,
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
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
            let word_arr = *word_slice.first_chunk::<4>().ok_or(ErrCode::Failed)?;
            let temp = u32::from_le_bytes(word_arr) | (value << (32 - *bit_pos - len));
            let dst = word_slice.get_mut(..4).ok_or(ErrCode::Failed)?;
            dst.copy_from_slice(&temp.to_le_bytes());

            *bit_pos += len;
            if *bit_pos == 32 {
                *bit_pos = 0;
            }
        } else {
            let new_bit_pos = *bit_pos + len - 32;
            let word_start = out.len().checked_sub(4).ok_or(ErrCode::Failed)?;
            let word_slice = out.get_mut(word_start..).ok_or(ErrCode::Failed)?;
            let word_arr = *word_slice.first_chunk::<4>().ok_or(ErrCode::Failed)?;
            let hi = u32::from_le_bytes(word_arr) | (value >> new_bit_pos);
            let dst = word_slice.get_mut(..4).ok_or(ErrCode::Failed)?;
            dst.copy_from_slice(&hi.to_le_bytes());

            let lo = value << (32 - new_bit_pos);
            try_extend_from_slice(out, &lo.to_le_bytes())?;
            *bit_pos = new_bit_pos;
        }

        Ok(())
    }

    /// Decodes a single symbol from `reader` at `bit_pos` (`Huffman::DecodeOneValue`,
    /// `Huffman.h:145-215`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok ==> *final(bit_pos) < 32,
    ))]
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
            let w1_bytes = w1_slice.first_chunk::<4>().ok_or(ErrCode::Failed)?;
            let temp2 = u32::from_le_bytes(*w1_bytes);
            val_tmp |= temp2 >> (64 - *bit_pos - num_bits_lut);
        }

        let &lut = self.decode_lut.get(val_tmp as usize).ok_or(ErrCode::Failed)?;
        if lut.len >= 0 {
            if lut.len > 32 || lut.sym < 0 {
                return Err(ErrCode::Failed);
            }
            *bit_pos += lut.len as usize;
            if *bit_pos >= 32 {
                *bit_pos -= 32;
                reader.skip(4)?;
            }
            return Ok(lut.sym as usize);
        }

        if self.tree_nodes.is_empty() || self.num_bits_to_skip_in_tree > 32 {
            return Err(ErrCode::Failed);
        }

        *bit_pos += self.num_bits_to_skip_in_tree;
        if *bit_pos >= 32 {
            *bit_pos -= 32;
            reader.skip(4)?;
        }

        let mut node_idx: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *bit_pos < 32,
            decreases (reader.spec_buf().len() as int) * 32 - (*bit_pos as int),
        ))]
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

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret matches Ok((i0, i1, max_len)) ==> (
                0 < self.code_table@.len() && self.code_table@.len() < MAX_HISTO_SIZE
                && i0 < i1
                && i1 - i0 <= self.code_table@.len()
                && i0 < self.code_table@.len()
                && i1 < 2 * self.code_table@.len()
                && 1 <= max_len && max_len <= 32
                && forall|k: int| 0 <= k < self.code_table@.len() ==> (#[trigger] self.code_table@[k]).len <= max_len
            ),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    fn get_range(&self) -> LercResult<(usize, usize, usize)> {
        if self.code_table.is_empty() || self.code_table.len() >= MAX_HISTO_SIZE {
            return Err(ErrCode::Failed);
        }

        let size = self.code_table.len();
        let mut i = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                size == self.code_table@.len(),
                0 < size && size < MAX_HISTO_SIZE,
                i <= size,
                forall|k: int| 0 <= k < i ==> (#[trigger] self.code_table@[k]).len == 0,
            decreases size - i,
        ))]
        while i < size && self.code_table.get(i).ok_or(ErrCode::Failed)?.len == 0 {
            i += 1;
        }
        let mut i0 = i;

        let mut j_rev = size;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                size == self.code_table@.len(),
                0 < size && size < MAX_HISTO_SIZE,
                j_rev <= size,
                forall|k: int| j_rev <= k < size ==> (#[trigger] self.code_table@[k]).len == 0,
            decreases j_rev,
        ))]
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
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                size == self.code_table@.len(),
                0 < size && size < MAX_HISTO_SIZE,
                j <= size,
                best_start <= size,
                best_start + best_run <= size,
                forall|k: int| best_start <= k < best_start + best_run ==> (#[trigger] self.code_table@[k]).len == 0,
            decreases size - j,
        ))]
        while j < size {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost j_start: usize = j; }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    size == self.code_table@.len(),
                    j_start <= j && j <= size,
                decreases size - j,
            ))]
            while j < size && self.code_table.get(j).ok_or(ErrCode::Failed)?.len > 0 {
                j += 1;
            }
            let k0 = j;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    size == self.code_table@.len(),
                    k0 <= j && j <= size,
                    forall|k: int| k0 <= k < j ==> (#[trigger] self.code_table@[k]).len == 0,
                decreases size - j,
            ))]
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
            #[cfg(verus_keep_ghost)]
            proof! {
                // `i0` and `i1 - 1` have `len > 0`, whereas `best_start..best_start + best_run`
                // has all `len == 0`, so `best_start + best_run <= i1 - 1 < size` and `best_start < i1`.
                assert(self.code_table@[i0 as int].len > 0);
                assert(self.code_table@[(i1 - 1) as int].len > 0);
                assert(best_start < size);
                if best_start + best_run >= size {
                    assert(best_start <= i0 || best_start >= i1);
                    assert(false);
                }
            }
            i0 = best_start + best_run;
            i1 = best_start + size;
        }

        let mut max_len = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                size == self.code_table@.len(),
                0 < size && size < MAX_HISTO_SIZE,
                i0 < i1 && i1 - i0 <= size && i0 < size && i1 < 2 * size,
                forall|idx_prev: int| i0 <= idx_prev < idx ==> self.code_table@[#[trigger] spec_wrap_idx(idx_prev, size as int)].len <= max_len,
        ))]
        for idx in i0..i1 {
            let k = get_index_wrap_around(idx, size);
            let len = usize::from(self.code_table.get(k).ok_or(ErrCode::Failed)?.len);
            max_len = max_len.max(len);
        }

        if max_len == 0 || max_len > 32 {
            return Err(ErrCode::Failed);
        }

        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < size implies (#[trigger] self.code_table@[k]).len <= max_len by {
                if k >= i0 && k < i1 {
                    assert(spec_wrap_idx(k, size as int) == k);
                } else if k + size >= i0 && k + size < i1 {
                    assert(spec_wrap_idx(k + size, size as int) == k);
                } else {
                    assert(self.code_table@[k].len == 0);
                }
            }
        }

        Ok((i0, i1, max_len))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            0 < old(self).code_table@.len() && old(self).code_table@.len() < MAX_HISTO_SIZE,
            forall|k: int| 0 <= k < old(self).code_table@.len() ==> (#[trigger] old(self).code_table@[k]).len <= 32,
        ensures
            final(self).code_table@.len() == old(self).code_table@.len(),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    fn convert_codes_to_canonical(&mut self) -> LercResult<()> {
        let table_size = self.code_table.len();
        let table_size_i64 = table_size as i64;
        // Pack `((-key) << 16) | idx` into a single `i64` so ascending `sort_unstable()` sorts
        // active symbols (`entry < 0`) in strictly descending `key` order before inactive (`0`).
        let mut sort_vec = try_vec_zeroed::<i64>(table_size)?;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                table_size == old(self).code_table@.len(),
                table_size == self.code_table@.len(),
                0 < table_size && table_size < MAX_HISTO_SIZE,
                table_size_i64 == table_size as i64,
                sort_vec@.len() == table_size,
                forall|k: int| 0 <= k < table_size ==> (#[trigger] self.code_table@[k]).len <= 32,
        ))]
        for (i, code) in self.code_table.iter().enumerate() {
            if code.len > 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((code.len as int) * (table_size_i64 as int) <= 32 * (MAX_HISTO_SIZE as int)) by (nonlinear_arith)
                        requires 0 < code.len <= 32, 0 < table_size_i64 < MAX_HISTO_SIZE;
                }
                let key = i64::from(code.len) * table_size_i64 - (i as i64);
                *sort_vec.get_mut(i).ok_or(ErrCode::Failed)? = ((-key) << 16) | (i as i64);
            }
        }

        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use vstd::laws_cmp::group_laws_cmp;
        }
        sort_vec.sort_unstable();

        let first = *sort_vec.first().ok_or(ErrCode::Failed)?;
        let first_idx = (first & 0xFFFF) as usize;
        let mut code_len = self.code_table.get(first_idx).ok_or(ErrCode::Failed)?.len;
        let mut code_canonical: u32 = 0;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                table_size == old(self).code_table@.len(),
                self.code_table@.len() == table_size,
                code_len <= 32,
                forall|k: int| 0 <= k < table_size ==> (#[trigger] self.code_table@[k]).len <= 32,
        ))]
        for &entry in &sort_vec {
            if entry >= 0 {
                break;
            }
            let idx = (entry & 0xFFFF) as usize;
            let target_len = self.code_table.get(idx).ok_or(ErrCode::Failed)?.len;
            let delta = code_len.checked_sub(target_len).ok_or(ErrCode::Failed)?;
            if delta >= 32 {
                return Err(ErrCode::Failed);
            }
            code_canonical >>= delta;
            code_len -= delta;
            let slot = self.code_table.get_mut(idx).ok_or(ErrCode::Failed)?;
            slot.code = code_canonical;
            code_canonical = code_canonical.wrapping_add(1);
        }

        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            0 < self.code_table@.len(),
            i0 < i1 && i1 <= 2 * self.code_table@.len(),
        ensures
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    fn bit_stuff_codes(&self, out: &mut Vec<u8>, i0: usize, i1: usize) -> LercResult<()> {
        let size = self.code_table.len();
        let mut bit_pos: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                size == self.code_table@.len(),
                0 < size,
                i0 < i1 && i1 <= 2 * size,
                bit_pos < 32,
        ))]
        for i in i0..i1 {
            let k = get_index_wrap_around(i, size);
            let entry = *self.code_table.get(k).ok_or(ErrCode::Failed)?;
            if entry.len > 0 {
                Self::push_value(out, &mut bit_pos, entry.code, usize::from(entry.len))?;
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            0 < old(self).code_table@.len(),
            i0 < i1 && i1 <= 2 * old(self).code_table@.len(),
        ensures
            final(self).code_table@.len() == old(self).code_table@.len(),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    fn bit_unstuff_codes(
        &mut self,
        reader: &mut ByteReader<'_>,
        i0: usize,
        i1: usize,
    ) -> LercResult<()> {
        let size = self.code_table.len();
        let mut bit_pos: usize = 0;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                size == self.code_table@.len(),
                size == old(self).code_table@.len(),
                0 < size,
                i0 < i1 && i1 <= 2 * size,
                bit_pos < 32,
        ))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct HuffmanBitWriter {
    acc: u64,
    bit_pos: u32,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl HuffmanBitWriter {
        pub closed spec fn spec_bit_pos(&self) -> u32 {
            self.bit_pos
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for HuffmanBitWriter {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HuffmanBitWriter {
    /// Creates an empty writer.
    #[inline]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret.spec_bit_pos() == 0,
    ))]
    pub const fn new() -> Self {
        Self { acc: 0, bit_pos: 0 }
    }

    /// Appends `len` MSB-first bits of `code` and flushes full 32-bit little-endian words.
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok ==> final(self).spec_bit_pos() < 32,
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    pub fn push(&mut self, out: &mut Vec<u8>, code: u32, len: u32) -> LercResult<()> {
        if self.bit_pos >= 32 || len == 0 || len > 32 {
            return Err(ErrCode::Failed);
        }
        let bp = self.bit_pos;
        let shift = 64u32.wrapping_sub(bp).wrapping_sub(len);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(shift < 64u32) by (bit_vector)
                requires bp < 32u32, 1u32 <= len && len <= 32u32,
                    shift == sub(sub(64u32, bp), len);
        }
        self.acc |= u64::from(code) << shift;
        self.bit_pos = self.bit_pos.wrapping_add(len);
        if self.bit_pos >= 32 {
            let word = (self.acc >> 32) as u32;
            if out.try_reserve(4).is_err() {
                return Err(ErrCode::Failed);
            }
            out.extend_from_slice(&word.to_le_bytes());
            self.acc <<= 32;
            self.bit_pos = self.bit_pos.wrapping_sub(32);
        }
        Ok(())
    }

    /// Flushes any partial trailing word plus the 4-byte guard word expected by LUT decoders.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Ok ==> final(out)@.len() == old(out)@.len() + (if self.spec_bit_pos() > 0 { 8int } else { 4int }),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    pub fn finish(self, out: &mut Vec<u8>) -> LercResult<()> {
        let extra = if self.bit_pos > 0 { 8 } else { 4 };
        if out.try_reserve(extra).is_err() {
            return Err(ErrCode::Failed);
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> HuffmanBitDecoder<'a> {
        pub closed spec fn inv(&self) -> bool {
            1 <= self.num_bits_lut && self.num_bits_lut <= MAX_NUM_BITS_LUT as u32
            && self.lut_shift == 64u32 - self.num_bits_lut
            && self.avail <= 64u32
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> HuffmanBitDecoder<'a> {
    /// Creates a fast decoder bound to `huffman` and the current `reader` position.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(dec) => dec.inv(),
                Err(e) => e == ErrCode::Failed,
            }
    ))]
    pub fn new(huffman: &'a Huffman, reader: &ByteReader<'a>) -> LercResult<Self> {
        let num_bits_lut = huffman.num_bits_lut;
        if num_bits_lut == 0 || num_bits_lut > MAX_NUM_BITS_LUT {
            return Err(ErrCode::Failed);
        }
        let Ok(num_bits_to_skip) = u32::try_from(huffman.num_bits_to_skip_in_tree) else {
            return Err(ErrCode::Failed);
        };
        let (chunks, _) = reader.as_slice().as_chunks::<4>();
        let mut dec = Self {
            buf: 0,
            avail: 0,
            chunks: chunks.iter(),
            chunks_pulled: 0,
            lut: &huffman.decode_lut,
            lut_shift: 64 - (num_bits_lut as u32),
            num_bits_lut: num_bits_lut as u32,
            num_bits_to_skip,
            tree_nodes: &huffman.tree_nodes,
        };
        dec.refill_one();
        dec.refill_one();
        Ok(dec)
    }

    #[inline(always)]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).avail <= 64u32,
        ensures
            final(self).avail <= 64u32,
            final(self).num_bits_lut == old(self).num_bits_lut,
            final(self).lut_shift == old(self).lut_shift,
            final(self).num_bits_to_skip == old(self).num_bits_to_skip,
            ret ==> final(self).avail == old(self).avail + 32u32
                && vstd::std_specs::iter::IteratorSpec::remaining(&final(self).chunks).len()
                    + 1 == vstd::std_specs::iter::IteratorSpec::remaining(&old(self).chunks).len(),
            !ret ==> final(self).avail == old(self).avail
                && vstd::std_specs::iter::IteratorSpec::remaining(&final(self).chunks).len()
                    == vstd::std_specs::iter::IteratorSpec::remaining(&old(self).chunks).len(),
    ))]
    fn refill_one(&mut self) -> bool {
        if self.avail > 32 {
            return false;
        }
        if let Some(&c) = self.chunks.next() {
            self.buf |= u64::from(u32::from_le_bytes(c)) << (32u32.wrapping_sub(self.avail));
            self.avail = self.avail.wrapping_add(32);
            self.chunks_pulled = self.chunks_pulled.wrapping_add(1);
            return true;
        }
        false
    }

    /// Decodes the next symbol using the in-register 64-bit buffer + LUT fast path.
    #[inline(always)]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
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
            if len > self.avail || len >= 64 || lut.sym < 0 {
                return Err(ErrCode::Failed);
            }
            self.buf <<= len;
            self.avail = self.avail.wrapping_sub(len);
            return Ok(lut.sym as usize);
        }
        self.decode_tree_slow()
    }

    #[cold]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).avail <= 64u32,
        ensures
            final(self).avail <= 64u32,
            final(self).num_bits_lut == old(self).num_bits_lut,
            final(self).lut_shift == old(self).lut_shift,
            final(self).num_bits_to_skip == old(self).num_bits_to_skip,
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    fn decode_tree_slow(&mut self) -> LercResult<usize> {
        if self.tree_nodes.is_empty() {
            return Err(ErrCode::Failed);
        }
        let skip = self.num_bits_to_skip;
        if skip > 0 {
            if skip >= 64 {
                return Err(ErrCode::Failed);
            }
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
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.avail <= 64u32,
                self.num_bits_lut == old(self).num_bits_lut,
                self.lut_shift == old(self).lut_shift,
                self.num_bits_to_skip == old(self).num_bits_to_skip,
            decreases (vstd::std_specs::iter::IteratorSpec::remaining(&self.chunks).len() as int) * 32 + (self.avail as int),
        ))]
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
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            final(dst)@.len() == old(dst)@.len(),
    ))]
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

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    ))]
    pub fn finish_lerc2(self, reader: &mut ByteReader<'_>) -> LercResult<()> {
        let Some(pulled_bits) = (self.chunks_pulled as u64).checked_mul(32) else {
            return Err(ErrCode::Failed);
        };
        let Some(total_bits) = pulled_bits.checked_sub(u64::from(self.avail)) else {
            return Err(ErrCode::Failed);
        };
        let Ok(words_consumed) = usize::try_from(total_bits / 32) else {
            return Err(ErrCode::Failed);
        };
        let bit_pos = total_bits & 31;
        let tail_words: usize = if bit_pos > 0 { 2 } else { 1 };
        let Some(total_words) = words_consumed.checked_add(tail_words) else {
            return Err(ErrCode::Failed);
        };
        let Some(skip_bytes) = total_words.checked_mul(4) else {
            return Err(ErrCode::Failed);
        };
        reader.skip(skip_bytes)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn spec_wrap_idx(idx: int, size: int) -> int {
        if idx < size { idx } else { idx - size }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        i < 2 * size,
    ensures
        ret as int == spec_wrap_idx(i as int, size as int),
        ret < size,
))]
fn get_index_wrap_around(i: usize, size: usize) -> usize {
    if i < size {
        i
    } else {
        i - size
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        num_bits <= 32,
        forall|k: int| 0 <= k < old(lut)@.len() ==> (#[trigger] old(lut)@[k]).len <= 32,
    ensures
        final(lut)@.len() == old(lut)@.len(),
        forall|k: int| 0 <= k < final(lut)@.len() ==> (#[trigger] final(lut)@[k]).len <= 32,
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
    decreases 32usize - num_bits as usize,
))]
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
        let Ok(val) = usize::try_from(node.value) else {
            return Err(ErrCode::Failed);
        };
        let slot = lut.get_mut(val).ok_or(ErrCode::Failed)?;
        *slot = HuffmanCode { len: num_bits, code: bits };
        Ok(())
    }
}

#[cfg(test)]
#[path = "huffman_tests.rs"]
mod tests;

#[cfg(kani)]
mod kani_huffman {
    use super::*;
    use crate::limits::ByteReader;

    fn run_scalar_delta(
        dec: &mut HuffmanBitDecoder<'_>,
        dst: &mut [u8],
        width: usize,
        height: usize,
        n_depth: usize,
        offset: i32,
    ) -> LercResult<()> {
        for i_depth in 0..n_depth {
            let mut row0_prev = 0u8;
            for i in 0..height {
                let first_sym = dec.decode_next()? as i32;
                let mut prev = row0_prev.wrapping_add(first_sym.wrapping_sub(offset) as u8);
                dst[i * width * n_depth + i_depth] = prev;
                row0_prev = prev;
                for j in 1..width {
                    let sym = dec.decode_next()? as i32;
                    prev = prev.wrapping_add(sym.wrapping_sub(offset) as u8);
                    dst[(i * width + j) * n_depth + i_depth] = prev;
                }
            }
        }
        Ok(())
    }

    #[kani::proof]
    #[kani::unwind(12)]
    fn kani_decode_delta_fixed_equiv_scalar_stride1() {
        // 2-symbol canonical Huffman table: sym 0 -> code 0 (len 1), sym 1 -> code 1 (len 1).
        let mut h = Huffman::new();
        h.code_table = vec![
            HuffmanCode { len: 1, code: 0 },
            HuffmanCode { len: 1, code: 1 },
        ];
        h.build_tree_from_codes().unwrap();

        let bytes: [u8; 8] = kani::any();
        let mut r1 = ByteReader::new(&bytes);
        let mut r2 = ByteReader::new(&bytes);
        let mut d_fast = HuffmanBitDecoder::new(&h, &mut r1).unwrap();
        let mut d_slow = HuffmanBitDecoder::new(&h, &mut r2).unwrap();

        let mut out_fast = [0u8; 4];
        let mut out_slow = [0u8; 4];
        let offset: i32 = if kani::any() { 128 } else { 0 };
        let res_fast = d_fast.decode_delta_all_valid(&mut out_fast, 2, 2, 1, offset);
        let res_slow = run_scalar_delta(&mut d_slow, &mut out_slow, 2, 2, 1, offset);
        assert_eq!(res_fast.is_ok(), res_slow.is_ok());
        if res_fast.is_ok() {
            assert_eq!(out_fast, out_slow);
        }
    }

    #[kani::proof]
    #[kani::unwind(14)]
    fn kani_decode_delta_fixed_equiv_scalar_stride3() {
        let mut h = Huffman::new();
        h.code_table = vec![
            HuffmanCode { len: 1, code: 0 },
            HuffmanCode { len: 2, code: 2 },
            HuffmanCode { len: 2, code: 3 },
        ];
        h.build_tree_from_codes().unwrap();

        let bytes: [u8; 8] = kani::any();
        let mut r1 = ByteReader::new(&bytes);
        let mut r2 = ByteReader::new(&bytes);
        let mut d_fast = HuffmanBitDecoder::new(&h, &mut r1).unwrap();
        let mut d_slow = HuffmanBitDecoder::new(&h, &mut r2).unwrap();

        let mut out_fast = [0u8; 6];
        let mut out_slow = [0u8; 6];
        let res_fast = d_fast.decode_delta_all_valid(&mut out_fast, 2, 1, 3, 0);
        let res_slow = run_scalar_delta(&mut d_slow, &mut out_slow, 2, 1, 3, 0);
        assert_eq!(res_fast.is_ok(), res_slow.is_ok());
        if res_fast.is_ok() {
            assert_eq!(out_fast, out_slow);
        }
    }
}
