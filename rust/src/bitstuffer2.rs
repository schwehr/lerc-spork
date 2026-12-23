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

//! BitStuffer2 integer array codec matching `BitStuffer2.{h,cpp}`.

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::error::{ErrCode, LercResult};
use crate::limits::{try_extend_from_slice, try_resize_zeroed, try_vec_zeroed, ByteReader};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    proof fn lemma_num_bits_u32_bound(max_elem: u32)
        ensures
            0 <= 32 - vstd::std_specs::bits::u32_leading_zeros(max_elem) <= 32,
            (32 - vstd::std_specs::bits::u32_leading_zeros(max_elem) == 0) <==> (max_elem == 0u32),
            ({
                let nb: int = 32 - vstd::std_specs::bits::u32_leading_zeros(max_elem);
                nb < 32 ==> max_elem < (1u32 << (nb as u32))
            }),
    {
        broadcast use vstd::std_specs::bits::group_bits_axioms;
        let lz_int = vstd::std_specs::bits::u32_leading_zeros(max_elem);
        assert(0 <= lz_int <= 32);
        if max_elem != 0u32 {
            assert(lz_int < 32);
            assert(max_elem >> sub(32u32, vstd::std_specs::bits::u32_leading_zeros(max_elem) as u32) == 0u32);
            let nb: u32 = (32 - lz_int) as u32;
            assert(nb < 32u32 ==> max_elem < (1u32 << nb)) by (bit_vector)
                requires
                    1u32 <= nb && nb <= 32u32,
                    (max_elem >> nb) == 0u32;
        } else {
            assert(0u32 < (1u32 << 0u32)) by (bit_vector);
        }
    }
}

/// Returns the number of bits (`0..=32`) needed to represent `max_elem`.
#[inline]
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret as int == 32 - vstd::std_specs::bits::u32_leading_zeros(max_elem),
        ret <= 32usize,
        (ret == 0usize) <==> (max_elem == 0u32),
        ret < 32usize ==> max_elem < (1u32 << (ret as u32)),
))]
pub const fn num_bits_for_max(max_elem: u32) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_num_bits_u32_bound(max_elem);
    }
    (32 - max_elem.leading_zeros()) as usize
}

/// Returns the compact byte width (`1`, `2`, or `4`) for `num_elements`.
#[inline]
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == 1usize || ret == 2usize || ret == 4usize,
        ret == 1usize <==> k < 256u32,
        ret == 2usize <==> (256u32 <= k && k < 65_536u32),
        ret == 4usize <==> k >= 65_536u32,
))]
pub const fn num_bytes_uint(k: u32) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((1u32 << 16u32) == 65_536u32) by (bit_vector);
    }
    if k < 256 {
        1
    } else if k < (1 << 16) {
        2
    } else {
        4
    }
}

/// Returns trailing unused bytes (`0..=3`) in the final 32-bit stuffed word.
#[inline]
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret <= 3usize,
))]
pub(crate) const fn tail_bytes_unused(num_elem: u32, num_bits: usize) -> usize {
    let num_bits_tail = (num_elem as u64).wrapping_mul(num_bits as u64) & 31;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(num_bits_tail <= 31u64) by (bit_vector)
            requires num_bits_tail == ((num_elem as u64).wrapping_mul(num_bits as u64) & 31u64);
        assert((add(num_bits_tail, 7u64) >> 3u64) <= 4u64) by (bit_vector)
            requires num_bits_tail <= 31u64;
    }
    let num_bytes_tail = (num_bits_tail + 7) >> 3;
    if num_bytes_tail > 0 {
        4 - (num_bytes_tail as usize)
    } else {
        0
    }
}

/// Computes encoded byte length for `encode_simple` (`BitStuffer2::ComputeNumBytesNeededSimple`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok(n) => n >= 2usize,
            Err(e) => e == ErrCode::Failed,
        }
))]
pub fn compute_num_bytes_needed_simple(num_elem: u32, max_elem: u32) -> LercResult<usize> {
    let num_bits = num_bits_for_max(max_elem);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((num_elem as int) * (num_bits as int) + 7 <= 0x20_0000_0007int) by (nonlinear_arith)
            requires 0 <= num_elem <= u32::MAX, 0 <= num_bits <= 32;
        let bits_plus: u64 = ((num_elem as u64) * (num_bits as u64) + 7u64) as u64;
        assert((bits_plus >> 3u64) <= 0x4_0000_0001u64) by (bit_vector)
            requires bits_plus <= 0x20_0000_0007u64;
    }
    let data_bytes = (u64::from(num_elem) * (num_bits as u64) + 7) >> 3;
    let total = 1u64 + (num_bytes_uint(num_elem) as u64) + data_bytes;
    match usize::try_from(total) {
        Ok(n) => Ok(n),
        Err(_) => Err(ErrCode::Failed),
    }
}

/// Computes minimum encoded byte length between simple and LUT modes (`(num_bytes, do_lut)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_num_bytes_needed_lut(sorted_data: &[(u32, u32)]) -> LercResult<(usize, bool)> {
    let Some(&(max_elem, _)) = sorted_data.last() else {
        return Err(ErrCode::Failed);
    };
    let Ok(num_elem_u32) = u32::try_from(sorted_data.len()) else {
        return Err(ErrCode::Failed);
    };
    let num_bits = num_bits_for_max(max_elem);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((num_elem_u32 as int) * (num_bits as int) + 7 <= 0x20_0000_0007int) by (nonlinear_arith)
            requires 0 <= num_elem_u32 <= u32::MAX, 0 <= num_bits <= 32;
        let bp: u64 = ((num_elem_u32 as u64) * (num_bits as u64) + 7u64) as u64;
        assert((bp >> 3u64) <= 0x4_0000_0001u64) by (bit_vector)
            requires bp <= 0x20_0000_0007u64;
    }
    let num_bytes = 1u64
        + (num_bytes_uint(num_elem_u32) as u64)
        + ((u64::from(num_elem_u32) * (num_bits as u64) + 7) >> 3);

    let mut n_lut: u32 = 0;
    for (prev, cur) in sorted_data.iter().zip(sorted_data.iter().skip(1)) {
        if cur.0 < prev.0 {
            return Err(ErrCode::Failed);
        }
        if cur.0 != prev.0 {
            n_lut = n_lut.saturating_add(1);
        }
    }

    let n_bits_lut = num_bits_for_max(n_lut);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((n_lut as int) * (num_bits as int) + 7 <= 0x20_0000_0007int) by (nonlinear_arith)
            requires 0 <= n_lut <= u32::MAX, 0 <= num_bits <= 32;
        assert((num_elem_u32 as int) * (n_bits_lut as int) + 7 <= 0x20_0000_0007int) by (nonlinear_arith)
            requires 0 <= num_elem_u32 <= u32::MAX, 0 <= n_bits_lut <= 32;
        let b1: u64 = ((n_lut as u64) * (num_bits as u64) + 7u64) as u64;
        let b2: u64 = ((num_elem_u32 as u64) * (n_bits_lut as u64) + 7u64) as u64;
        assert((b1 >> 3u64) <= 0x4_0000_0001u64) by (bit_vector) requires b1 <= 0x20_0000_0007u64;
        assert((b2 >> 3u64) <= 0x4_0000_0001u64) by (bit_vector) requires b2 <= 0x20_0000_0007u64;
    }
    let num_bits_total_lut = u64::from(n_lut) * (num_bits as u64);
    let num_bytes_lut = 1u64
        + (num_bytes_uint(num_elem_u32) as u64)
        + 1
        + ((num_bits_total_lut + 7) >> 3)
        + ((u64::from(num_elem_u32) * (n_bits_lut as u64) + 7) >> 3);

    let do_lut = (1..255).contains(&n_lut) && num_bytes_lut < num_bytes;
    let chosen = if do_lut { num_bytes_lut } else { num_bytes };
    match usize::try_from(chosen) {
        Ok(c) => Ok((c, do_lut)),
        Err(_) => Err(ErrCode::Failed),
    }
}

/// Encodes `data` in simple bit-stuffed format (`BitStuffer2::EncodeSimple`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_simple(out: &mut Vec<u8>, data: &[u32], lerc2_version: i32) -> LercResult<()> {
    let Some(&first) = data.first() else {
        return Err(ErrCode::Failed);
    };
    let mut max_elem = first;
    for &v in data {
        if v > max_elem {
            max_elem = v;
        }
    }
    let num_bits = num_bits_for_max(max_elem);
    if num_bits >= 32 {
        return Err(ErrCode::Failed);
    }

    let Ok(num_elements) = u32::try_from(data.len()) else {
        return Err(ErrCode::Failed);
    };
    let needed = compute_num_bytes_needed_simple(num_elements, max_elem)?;
    if out.try_reserve(needed).is_err() {
        return Err(ErrCode::Failed);
    }

    let n = num_bytes_uint(num_elements);
    let bits67: u8 = if n == 4 { 0 } else { (3 - n) as u8 };
    let num_bits_byte = (num_bits as u8) | (bits67 << 6);

    out.push(num_bits_byte);
    encode_uint(out, num_elements, n)?;

    #[cfg(verus_keep_ghost)]
    proof! {
        assert((num_elements as int) * (num_bits as int) <= u64::MAX as int) by (nonlinear_arith)
            requires 0 <= num_elements <= u32::MAX, 0 <= num_bits < 32;
    }
    let num_uints = (u64::from(num_elements) * (num_bits as u64)).div_ceil(32);
    if num_uints > 0 {
        if lerc2_version >= 3 {
            bit_stuff(out, data, num_bits)?;
        } else {
            bit_stuff_before_v3(out, data, num_bits)?;
        }
    }
    Ok(())
}

/// Encodes non-decreasing `(value, index)` pairs in BitStuffer2 LUT mode
/// (`BitStuffer2::EncodeLut`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_lut(
    out: &mut Vec<u8>,
    sorted_data: &[(u32, u32)],
    lerc2_version: i32,
) -> LercResult<()> {
    let Some(&(first_val, _)) = sorted_data.first() else {
        return Err(ErrCode::Failed);
    };
    if first_val != 0 {
        return Err(ErrCode::Failed);
    }

    let num_elem = sorted_data.len();
    let Ok(num_elem_u32) = u32::try_from(num_elem) else {
        return Err(ErrCode::Failed);
    };

    let mut lut_vals = [0u32; 254];
    let mut lut_len: usize = 0;
    let mut index_stack = [0u32; 64];
    let mut index_heap: Vec<u32>;
    let index_vec: &mut [u32] = if num_elem <= index_stack.len() {
        index_stack.get_mut(..num_elem).ok_or(ErrCode::Failed)?
    } else {
        index_heap = try_vec_zeroed::<u32>(num_elem)?;
        &mut index_heap
    };
    let mut index_lut: u32 = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lut_len <= 254usize,
            index_lut as usize == lut_len,
    ))]
    for (prev, cur) in sorted_data.iter().zip(sorted_data.iter().skip(1)) {
        if cur.0 < prev.0 {
            return Err(ErrCode::Failed);
        }
        let slot = index_vec.get_mut(prev.1 as usize).ok_or(ErrCode::Failed)?;
        *slot = index_lut;
        if cur.0 != prev.0 {
            let lut_slot = lut_vals.get_mut(lut_len).ok_or(ErrCode::Failed)?;
            *lut_slot = cur.0;
            lut_len += 1;
            index_lut += 1;
        }
    }
    let last_pair = sorted_data.last().ok_or(ErrCode::Failed)?;
    let last_slot = index_vec.get_mut(last_pair.1 as usize).ok_or(ErrCode::Failed)?;
    *last_slot = index_lut;

    let lut_slice = lut_vals.get(..lut_len).ok_or(ErrCode::Failed)?;
    let Some(&max_elem) = lut_slice.last() else {
        return Err(ErrCode::Failed);
    };
    let num_bits = num_bits_for_max(max_elem);
    if num_bits == 0 || num_bits >= 32 {
        return Err(ErrCode::Failed);
    }

    let Ok(n_lut) = u32::try_from(lut_slice.len()) else {
        return Err(ErrCode::Failed);
    };
    let n_bits_lut = num_bits_for_max(n_lut);
    let n = num_bytes_uint(num_elem_u32);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1u32 <= n_lut && n_lut <= 254u32);
        assert(1usize <= n_bits_lut && n_bits_lut <= 8usize) by {
            vstd::std_specs::bits::axiom_u32_leading_zeros(n_lut);
            let lz: u32 = vstd::std_specs::bits::u32_leading_zeros(n_lut) as u32;
            assert(lz >= 24u32) by (bit_vector)
                requires
                    1u32 <= n_lut && n_lut <= 254u32,
                    lz <= 31u32,
                    ((n_lut >> sub(31u32, lz)) & 1u32) != 0u32;
        };
        assert((n_lut as int) * (num_bits as int) + 7 <= 254 * 31 + 7) by (nonlinear_arith)
            requires 1 <= n_lut <= 254, 1 <= num_bits < 32;
        assert((num_elem_u32 as int) * (n_bits_lut as int) + 7 <= 0x8_0000_0007int) by (nonlinear_arith)
            requires 0 <= num_elem_u32 <= u32::MAX, 1 <= n_bits_lut <= 8;
        let b1: u64 = ((n_lut as u64) * (num_bits as u64) + 7u64) as u64;
        let b2: u64 = ((num_elem_u32 as u64) * (n_bits_lut as u64) + 7u64) as u64;
        assert((b1 >> 3u64) <= 1024u64) by (bit_vector) requires b1 <= 254 * 31 + 7;
        assert((b2 >> 3u64) <= 0x1_0000_0001u64) by (bit_vector) requires b2 <= 0x8_0000_0007u64;
    }
    let lut_bytes = (u64::from(n_lut) * (num_bits as u64) + 7) >> 3;
    let idx_bytes = (u64::from(num_elem_u32) * (n_bits_lut as u64) + 7) >> 3;
    let total_needed_u64 = 1_u64 + (n as u64) + 1_u64 + lut_bytes + idx_bytes;
    let Ok(total_needed) = usize::try_from(total_needed_u64) else {
        return Err(ErrCode::Failed);
    };
    if out.try_reserve(total_needed).is_err() {
        return Err(ErrCode::Failed);
    }

    let bits67: u8 = if n == 4 { 0 } else { (3 - n) as u8 };
    let num_bits_byte = (num_bits as u8) | (bits67 << 6) | (1 << 5);

    out.push(num_bits_byte);
    encode_uint(out, num_elem_u32, n)?;
    out.push((n_lut + 1) as u8);

    if lerc2_version >= 3 {
        bit_stuff(out, lut_slice, num_bits)?;
        bit_stuff(out, index_vec, n_bits_lut)?;
    } else {
        bit_stuff_before_v3(out, lut_slice, num_bits)?;
        bit_stuff_before_v3(out, index_vec, n_bits_lut)?;
    }

    Ok(())
}

/// Decodes a BitStuffer2 block into a newly allocated `Vec<u32>` (`BitStuffer2::Decode`).
///
/// Unlike C++ `BitStuffer2::Decode` (`BitStuffer2.cpp:181`), when `!do_lut && num_bits == 0`, this
/// explicitly returns a zero-filled `Vec<u32>` of `num_elements` so stale buffer contents are
/// never reused (`spec/lerc_format_spec.md` §1.2).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok(v) => v@.len() <= max_element_count,
            Err(e) => e == ErrCode::Failed,
        }
))]
pub fn decode(
    reader: &mut ByteReader<'_>,
    max_element_count: usize,
    lerc2_version: i32,
) -> LercResult<Vec<u32>> {
    let mut out = Vec::new();
    let _ = decode_into(reader, &mut out, max_element_count, lerc2_version)?;
    Ok(out)
}

/// Decodes a BitStuffer2 block directly into reusable buffer `out`, clearing stale contents, and
/// returns an upper bound on all decoded code values written to `out`.
///
/// Matches [`decode`] while avoiding repeated `Vec` allocations across micro-blocks and unpacking
/// straight from serialized byte chunks without an intermediate `Vec<u32>`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok(_) => final(out)@.len() <= max_element_count,
            Err(e) => e == ErrCode::Failed,
        }
))]
pub fn decode_into(
    reader: &mut ByteReader<'_>,
    out: &mut Vec<u32>,
    max_element_count: usize,
    lerc2_version: i32,
) -> LercResult<u32> {
    let header_byte = reader.read_u8()?;
    let bits67 = header_byte >> 6;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((header_byte >> 6u8) <= 3u8) by (bit_vector);
        assert((header_byte & 31u8) <= 31u8) by (bit_vector);
    }
    if bits67 == 3 {
        return Err(ErrCode::Failed);
    }
    let nb = if bits67 == 0 { 4 } else { usize::from(3 - bits67) };
    let do_lut = (header_byte & (1 << 5)) != 0;
    let num_bits = usize::from(header_byte & 31);

    let num_elements = decode_uint(reader, nb)?;
    let Ok(num_elements_usize) = usize::try_from(num_elements) else {
        return Err(ErrCode::Failed);
    };
    if num_elements_usize > max_element_count {
        return Err(ErrCode::Failed);
    }

    if !do_lut {
        if num_bits == 0 {
            if out.len() >= num_elements_usize {
                out.truncate(num_elements_usize);
                out.fill(0);
                return Ok(0);
            }
            try_resize_zeroed(out, num_elements_usize)?;
            return Ok(0);
        }
        unstuff_into_vec(reader, out, num_elements, num_bits, lerc2_version)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let nb64: u64 = num_bits as u64;
            assert((1u64 << nb64) >= 2u64 && ((1u64 << nb64) - 1) <= u32::MAX as int) by (bit_vector)
                requires 1u64 <= nb64 && nb64 <= 31u64;
        }
        return Ok(((1u64 << num_bits) - 1) as u32);
    }

    if num_bits == 0 {
        return Err(ErrCode::Failed);
    }
    let n_lut_byte = reader.read_u8()?;
    if n_lut_byte < 2 {
        return Err(ErrCode::Failed);
    }
    let n_lut = u32::from(n_lut_byte - 1);
    let n_lut_usize = n_lut as usize;

    let mut lut = [0u32; 255];
    let lut_nonzero = lut.get_mut(1..=n_lut_usize).ok_or(ErrCode::Failed)?;
    let lut_raw = read_stuffed_slice(reader, n_lut, num_bits)?;
    unstuff_slice(lut_raw, num_bits, lerc2_version, lut_nonzero);

    let n_bits_lut = num_bits_for_max(n_lut);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1usize <= n_bits_lut && n_bits_lut < 32usize) by {
            vstd::std_specs::bits::axiom_u32_leading_zeros(n_lut);
            let lz: u32 = vstd::std_specs::bits::u32_leading_zeros(n_lut) as u32;
            assert(lz >= 24u32) by (bit_vector)
                requires
                    1u32 <= n_lut && n_lut <= 254u32,
                    lz <= 31u32,
                    ((n_lut >> sub(31u32, lz)) & 1u32) != 0u32;
        };
    }
    unstuff_into_vec(reader, out, num_elements, n_bits_lut, lerc2_version)?;

    let lut_slice = lut.get(..=n_lut_usize).ok_or(ErrCode::Failed)?;
    let mut max_lut = 0u32;
    for &v in lut_slice {
        if v > max_lut {
            max_lut = v;
        }
    }
    for val in out.iter_mut() {
        *val = *lut_slice.get(*val as usize).ok_or(ErrCode::Failed)?;
    }

    Ok(max_lut)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn encode_uint(out: &mut Vec<u8>, k: u32, num_bytes: usize) -> LercResult<()> {
    let bytes = k.to_le_bytes();
    try_extend_from_slice(out, bytes.get(..num_bytes).ok_or(ErrCode::Failed)?)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
))]
fn decode_uint(reader: &mut ByteReader<'_>, num_bytes: usize) -> LercResult<u32> {
    match num_bytes {
        1 => Ok(u32::from(reader.read_u8()?)),
        2 => Ok(u32::from(reader.read_u16_le()?)),
        _ => reader.read_u32_le(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1usize <= num_bits && num_bits < 32usize,
))]
fn bit_stuff_before_v3(out: &mut Vec<u8>, data: &[u32], num_bits: usize) -> LercResult<()> {
    let Ok(num_elements) = u32::try_from(data.len()) else {
        return Err(ErrCode::Failed);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((num_elements as int) * (num_bits as int) <= u64::MAX as int) by (nonlinear_arith)
            requires 0 <= num_elements <= u32::MAX, 1 <= num_bits < 32;
    }
    let num_uints = (u64::from(num_elements) * (num_bits as u64)).div_ceil(32);
    let Ok(num_uints_usize) = usize::try_from(num_uints) else {
        return Err(ErrCode::Failed);
    };
    let mut stack_words = [0u32; 64];
    let mut heap_words: Vec<u32>;
    let words: &mut [u32] = if num_uints_usize <= stack_words.len() {
        stack_words.get_mut(..num_uints_usize).ok_or(ErrCode::Failed)?
    } else {
        heap_words = try_vec_zeroed::<u32>(num_uints_usize)?;
        &mut heap_words
    };

    let mut dst_idx: usize = 0;
    let mut bit_pos: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            1usize <= num_bits && num_bits < 32usize,
            bit_pos < 32usize,
            dst_idx <= it.index(),
            it.seq().len() == data@.len(),
            data@.len() == num_elements as int,
    ))]
    for &src in data {
        if 32 - bit_pos >= num_bits {
            let word = words.get_mut(dst_idx).ok_or(ErrCode::Failed)?;
            *word |= src << (32 - bit_pos - num_bits);
            bit_pos += num_bits;
            if bit_pos == 32 {
                bit_pos = 0;
                dst_idx += 1;
            }
        } else {
            let n = num_bits - (32 - bit_pos);
            let w0 = words.get_mut(dst_idx).ok_or(ErrCode::Failed)?;
            *w0 |= src >> n;
            dst_idx += 1;
            let w1 = words.get_mut(dst_idx).ok_or(ErrCode::Failed)?;
            *w1 |= src << (32 - n);
            bit_pos = n;
        }
    }

    let tail_unused = tail_bytes_unused(num_elements, num_bits);
    if tail_unused > 0 {
        let last_word = words.get_mut(dst_idx).ok_or(ErrCode::Failed)?;
        *last_word >>= 8 * tail_unused;
    }

    append_words_trimmed(out, words, tail_unused)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bit_stuff(out: &mut Vec<u8>, data: &[u32], num_bits: usize) -> LercResult<()> {
    if num_bits == 0 || num_bits >= 32 || data.is_empty() {
        return Ok(());
    }
    let Ok(num_elements) = u32::try_from(data.len()) else {
        return Err(ErrCode::Failed);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((num_elements as int) * (num_bits as int) <= u64::MAX as int) by (nonlinear_arith)
            requires 1 <= num_elements <= u32::MAX, 1 <= num_bits < 32;
    }
    let Ok(num_bytes) = usize::try_from((u64::from(num_elements) * (num_bits as u64)).div_ceil(8))
    else {
        return Err(ErrCode::Failed);
    };
    if out.try_reserve(num_bytes).is_err() {
        return Err(ErrCode::Failed);
    }

    let mut acc: u64 = 0;
    let mut bit_pos: usize = 0;
    let nb = num_bits;

    if num_bytes <= 256 {
        let mut buf = [0u8; 256];
        let mut pos = 0usize;
        {
            let (words, _) = buf.as_chunks_mut::<4>();
            let mut word_iter = words.iter_mut();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                it =>
                invariant
                    1usize <= nb && nb < 32usize,
                    bit_pos < 32usize,
                    pos <= 256usize,
                    it.seq().len() == data@.len(),
            ))]
            for &src in data {
                acc |= u64::from(src) << bit_pos;
                bit_pos = bit_pos.wrapping_add(nb);
                if bit_pos >= 32 {
                    if let Some(slot) = word_iter.next() {
                        *slot = (acc as u32).to_le_bytes();
                        if pos <= 252 {
                            pos += 4;
                        }
                    }
                    acc >>= 32;
                    bit_pos = bit_pos.wrapping_sub(32);
                }
            }
        }
        if bit_pos > 0 {
            let tail_bytes = bit_pos.div_ceil(8);
            let tail = (acc as u32).to_le_bytes();
            if let (Some(dst), Some(src)) =
                (buf.get_mut(pos..pos + tail_bytes), tail.get(..tail_bytes))
            {
                dst.copy_from_slice(src);
                pos += tail_bytes;
            }
        }
        if let Some(slice) = buf.get(..pos) {
            out.extend_from_slice(slice);
        }
        return Ok(());
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            1usize <= nb && nb < 32usize,
            bit_pos < 32usize,
            it.seq().len() == data@.len(),
    ))]
    for &src in data {
        acc |= u64::from(src) << bit_pos;
        bit_pos = bit_pos.wrapping_add(nb);
        if bit_pos >= 32 {
            out.extend_from_slice(&(acc as u32).to_le_bytes());
            acc >>= 32;
            bit_pos = bit_pos.wrapping_sub(32);
        }
    }

    if bit_pos > 0 {
        let tail_bytes = bit_pos.div_ceil(8);
        let tail = (acc as u32).to_le_bytes();
        if let Some(slice) = tail.get(..tail_bytes) {
            out.extend_from_slice(slice);
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        tail_unused <= 3usize,
))]
fn append_words_trimmed(out: &mut Vec<u8>, words: &[u32], tail_unused: usize) -> LercResult<()> {
    let last_idx = words.len().checked_sub(1).ok_or(ErrCode::Failed)?;
    let full_words = words.get(..last_idx).ok_or(ErrCode::Failed)?;
    for &w in full_words {
        try_extend_from_slice(out, &w.to_le_bytes())?;
    }
    let last_bytes = words.get(last_idx).ok_or(ErrCode::Failed)?.to_le_bytes();
    try_extend_from_slice(out, last_bytes.get(..4 - tail_unused).ok_or(ErrCode::Failed)?)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok(slice) => slice@.len() <= usize::MAX / 8,
            Err(e) => e == ErrCode::Failed,
        }
))]
fn read_stuffed_slice<'buf>(
    reader: &mut ByteReader<'buf>,
    num_elements: u32,
    num_bits: usize,
) -> LercResult<&'buf [u8]> {
    if num_elements == 0 || num_bits == 0 || num_bits >= 32 {
        return Err(ErrCode::Failed);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(1 <= (num_elements as int) * (num_bits as int) && (num_elements as int) * (num_bits as int) <= u64::MAX as int) by (nonlinear_arith)
            requires 1 <= num_elements <= u32::MAX, 1 <= num_bits < 32;
    }
    let num_uints_u64 = (u64::from(num_elements) * (num_bits as u64)).div_ceil(32);
    let Ok(num_uints) = usize::try_from(num_uints_u64) else {
        return Err(ErrCode::Failed);
    };
    let num_bytes = num_uints.checked_mul(4).ok_or(ErrCode::Failed)?;
    if num_bytes > usize::MAX / 8 {
        return Err(ErrCode::Failed);
    }
    let tail_unused = tail_bytes_unused(num_elements, num_bits);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(num_uints >= 1usize);
        assert(num_bytes >= 4usize);
    }
    reader.read_bytes(num_bytes - tail_unused)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        1usize <= num_bits && num_bits < 32usize,
    ensures
        match ret {
            Ok(()) => final(out)@.len() == num_elements as int,
            Err(e) => e == ErrCode::Failed,
        }
))]
fn unstuff_into_vec(
    reader: &mut ByteReader<'_>,
    out: &mut Vec<u32>,
    num_elements: u32,
    num_bits: usize,
    lerc2_version: i32,
) -> LercResult<()> {
    let Ok(count) = usize::try_from(num_elements) else {
        return Err(ErrCode::Failed);
    };
    match count.checked_mul(4) {
        Some(b) if b <= isize::MAX as usize => {}
        _ => return Err(ErrCode::Failed),
    }
    let raw = read_stuffed_slice(reader, num_elements, num_bits)?;
    if out.len() >= count {
        out.truncate(count);
    } else {
        let extra = count - out.len();
        if out.try_reserve_exact(extra).is_err() {
            return Err(ErrCode::Failed);
        }
        out.resize(count, 0);
    }
    unstuff_slice(raw, num_bits, lerc2_version, out);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1usize <= num_bits && num_bits < 32usize,
        raw@.len() <= usize::MAX / 8,
    ensures
        final(out)@.len() == old(out)@.len(),
))]
fn unstuff_slice(raw: &[u8], num_bits: usize, lerc2_version: i32, out: &mut [u32]) {
    if lerc2_version >= 3 {
        unstuff_lsb(raw, num_bits, out);
        return;
    }

    let (chunks, tail) = raw.as_chunks::<4>();
    let last_word = if !tail.is_empty() {
        let mut last_bytes = [0u8; 4];
        if let Some(dst) = last_bytes.get_mut(4 - tail.len()..) {
            dst.copy_from_slice(tail);
        }
        u32::from_le_bytes(last_bytes)
    } else {
        0
    };

    unstuff_msb(chunks, last_word, num_bits, out);
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn word_at(chunks: &[[u8; 4]], last_word: u32, idx: usize) -> u32 {
    match chunks.get(idx) {
        Some(&c) => u32::from_le_bytes(c),
        None => last_word,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1usize <= num_bits && num_bits < 32usize,
    ensures
        final(out)@.len() == old(out)@.len(),
))]
fn unstuff_msb(chunks: &[[u8; 4]], last_word: u32, num_bits: usize, out: &mut [u32]) {
    let mut src_idx: usize = 0;
    let mut bit_pos: usize = 0;
    let nb = 32 - num_bits;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost out_len: int = out@.len() as int;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            1usize <= num_bits && num_bits < 32usize,
            nb == 32usize - num_bits,
            bit_pos < 32usize,
            src_idx <= it.index(),
            it.seq().len() == out_len,
            out_len <= usize::MAX,
    ))]
    for dst in out.iter_mut() {
        let w0 = word_at(chunks, last_word, src_idx);
        if nb >= bit_pos {
            *dst = (w0 << bit_pos) >> nb;
            bit_pos += num_bits;
            if bit_pos == 32 {
                bit_pos = 0;
                src_idx += 1;
            }
        } else {
            let mut val = (w0 << bit_pos) >> nb;
            src_idx += 1;
            bit_pos -= nb;
            val |= word_at(chunks, last_word, src_idx) >> (32 - bit_pos);
            *dst = val;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1usize <= NB && NB <= 31usize,
        raw@.len() <= usize::MAX / 8,
    ensures
        final(out)@.len() == old(out)@.len(),
))]
fn unstuff_lsb_fixed<const NB: usize>(raw: &[u8], out: &mut [u32]) {
    let (in_blocks, _) = raw.as_chunks::<NB>();
    let (out_blocks, _) = out.as_chunks_mut::<8>();
    let n_full = in_blocks.len().min(out_blocks.len());

    if NB <= 8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let nb64: u64 = NB as u64;
            assert((1u64 << nb64) >= 2u64) by (bit_vector)
                requires 1u64 <= nb64 && nb64 <= 8u64;
        }
        let mask = (1u64 << NB) - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1usize <= NB && NB <= 8usize,
        ))]
        for (src, dst) in in_blocks.iter().take(n_full).zip(out_blocks.iter_mut()) {
            let mut buf = [0u8; 8];
            if let Some(d) = buf.get_mut(..NB) {
                d.copy_from_slice(src);
            }
            let w = u64::from_le_bytes(buf);
            *dst = [
                (w & mask) as u32,
                ((w >> NB) & mask) as u32,
                ((w >> (2 * NB)) & mask) as u32,
                ((w >> (3 * NB)) & mask) as u32,
                ((w >> (4 * NB)) & mask) as u32,
                ((w >> (5 * NB)) & mask) as u32,
                ((w >> (6 * NB)) & mask) as u32,
                ((w >> (7 * NB)) & mask) as u32,
            ];
        }
    } else if NB <= 16 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let nb128: u128 = NB as u128;
            assert((1u128 << nb128) >= 2u128) by (bit_vector)
                requires 9u128 <= nb128 && nb128 <= 16u128;
        }
        let mask = (1u128 << NB) - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                9usize <= NB && NB <= 16usize,
        ))]
        for (src, dst) in in_blocks.iter().take(n_full).zip(out_blocks.iter_mut()) {
            let mut buf = [0u8; 16];
            if let Some(d) = buf.get_mut(..NB) {
                d.copy_from_slice(src);
            }
            let w = u128::from_le_bytes(buf);
            *dst = [
                (w & mask) as u32,
                ((w >> NB) & mask) as u32,
                ((w >> (2 * NB)) & mask) as u32,
                ((w >> (3 * NB)) & mask) as u32,
                ((w >> (4 * NB)) & mask) as u32,
                ((w >> (5 * NB)) & mask) as u32,
                ((w >> (6 * NB)) & mask) as u32,
                ((w >> (7 * NB)) & mask) as u32,
            ];
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let nb128: u128 = NB as u128;
            assert((1u128 << nb128) >= 2u128) by (bit_vector)
                requires 17u128 <= nb128 && nb128 <= 31u128;
        }
        let mask = (1u128 << NB) - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                17usize <= NB && NB <= 31usize,
        ))]
        for (src, dst) in in_blocks.iter().take(n_full).zip(out_blocks.iter_mut()) {
            if let (Some(c0), Some(c1)) = (src.first_chunk::<16>(), src.last_chunk::<16>()) {
                let w0 = u128::from_le_bytes(*c0);
                let w1 = u128::from_le_bytes(*c1);
                *dst = [
                    (w0 & mask) as u32,
                    ((w0 >> NB) & mask) as u32,
                    ((w0 >> (2 * NB)) & mask) as u32,
                    ((w0 >> (3 * NB)) & mask) as u32,
                    ((w1 >> (128 - 4 * NB)) & mask) as u32,
                    ((w1 >> (128 - 3 * NB)) & mask) as u32,
                    ((w1 >> (128 - 2 * NB)) & mask) as u32,
                    ((w1 >> (128 - NB)) & mask) as u32,
                ];
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert((n_full as int) * (NB as int) <= raw@.len()) by (nonlinear_arith)
            requires n_full <= (raw@.len() as int) / (NB as int), NB >= 1, raw@.len() >= 0;
        assert((n_full as int) * 8 <= out@.len());
    }
    let done_elems = n_full * 8;
    if done_elems < out.len() {
        let raw_rem = raw.get(n_full * NB..).unwrap_or(&[]);
        let out_rem = out.get_mut(done_elems..).unwrap_or(&mut []);
        unstuff_lsb_tail(raw_rem, NB, out_rem);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1usize <= nb && nb < 32usize,
        raw@.len() <= usize::MAX / 8,
    ensures
        final(out)@.len() == old(out)@.len(),
))]
fn unstuff_lsb_tail(raw: &[u8], nb: usize, out: &mut [u32]) {
    #[cfg(verus_keep_ghost)]
    proof! {
        let nb64: u64 = nb as u64;
        assert((1u64 << nb64) >= 2u64) by (bit_vector)
            requires 1u64 <= nb64 && nb64 < 32u64;
    }
    let mask: u64 = (1u64 << nb) - 1;
    let mut bit_pos: usize = 0;
    let mut rem_out = out;

    if raw.len() >= 8 {
        let safe_bit_limit = (raw.len() - 8) * 8 + 7;
        let fast_count = (safe_bit_limit / nb + 1).min(rem_out.len());
        let (fast_out, tail_out) = rem_out.split_at_mut(fast_count);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((fast_count as int) * (nb as int) <= (safe_bit_limit as int) + (nb as int)) by (nonlinear_arith)
                requires
                    fast_count <= safe_bit_limit / nb + 1,
                    1 <= nb < 32,
                    safe_bit_limit >= 0;
            assert((safe_bit_limit as int) + (nb as int) <= usize::MAX as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            it =>
            invariant
                1usize <= nb && nb < 32usize,
                it.seq().len() == fast_count,
                bit_pos == it.index() * nb,
                (fast_count as int) * (nb as int) <= (safe_bit_limit as int) + (nb as int),
                (safe_bit_limit as int) + (nb as int) <= usize::MAX as int,
                safe_bit_limit == (raw@.len() - 8) * 8 + 7,
                raw@.len() >= 8,
                raw@.len() <= usize::MAX / 8,
        ))]
        for dst in fast_out.iter_mut() {
            let byte_idx = bit_pos >> 3;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((bit_pos >> 3usize) == bit_pos / 8usize) by (bit_vector);
                assert((bit_pos & 7usize) < 8usize) by (bit_vector);
                assert((it.index() + 1) * (nb as int) == it.index() * (nb as int) + (nb as int)) by (nonlinear_arith);
                assert((it.index() + 1) * (nb as int) <= (fast_count as int) * (nb as int)) by (nonlinear_arith)
                    requires it.index() + 1 <= fast_count, nb >= 1;
                assert(byte_idx <= usize::MAX - 8usize);
            }
            if let Some(chunk) = raw.get(byte_idx..byte_idx + 8).and_then(|s| s.first_chunk::<8>())
            {
                let w = u64::from_le_bytes(*chunk);
                *dst = ((w >> (bit_pos & 7)) & mask) as u32;
            }
            bit_pos += nb;
        }
        rem_out = tail_out;
    }

    if !rem_out.is_empty() {
        let byte_idx = bit_pos >> 3;
        let mut tail_buf = [0u8; 8];
        if let Some(rest) = raw.get(byte_idx..) {
            let copy_len = rest.len().min(8);
            if let (Some(dst), Some(src)) = (tail_buf.get_mut(..copy_len), rest.get(..copy_len)) {
                dst.copy_from_slice(src);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((bit_pos & 7usize) < 8usize) by (bit_vector);
        }
        let mut acc = u64::from_le_bytes(tail_buf) >> (bit_pos & 7);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1usize <= nb && nb < 32usize,
        ))]
        for dst in rem_out.iter_mut() {
            *dst = (acc & mask) as u32;
            acc >>= nb;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        raw@.len() <= usize::MAX / 8,
    ensures
        final(out)@.len() == old(out)@.len(),
))]
fn unstuff_lsb(raw: &[u8], num_bits: usize, out: &mut [u32]) {
    if num_bits == 0 || num_bits >= 32 || out.is_empty() {
        return;
    }
    match num_bits {
        1 => unstuff_lsb_fixed::<1>(raw, out),
        2 => unstuff_lsb_fixed::<2>(raw, out),
        3 => unstuff_lsb_fixed::<3>(raw, out),
        4 => unstuff_lsb_fixed::<4>(raw, out),
        5 => unstuff_lsb_fixed::<5>(raw, out),
        6 => unstuff_lsb_fixed::<6>(raw, out),
        7 => unstuff_lsb_fixed::<7>(raw, out),
        8 => unstuff_lsb_fixed::<8>(raw, out),
        9 => unstuff_lsb_fixed::<9>(raw, out),
        10 => unstuff_lsb_fixed::<10>(raw, out),
        11 => unstuff_lsb_fixed::<11>(raw, out),
        12 => unstuff_lsb_fixed::<12>(raw, out),
        13 => unstuff_lsb_fixed::<13>(raw, out),
        14 => unstuff_lsb_fixed::<14>(raw, out),
        15 => unstuff_lsb_fixed::<15>(raw, out),
        16 => unstuff_lsb_fixed::<16>(raw, out),
        17 => unstuff_lsb_fixed::<17>(raw, out),
        18 => unstuff_lsb_fixed::<18>(raw, out),
        19 => unstuff_lsb_fixed::<19>(raw, out),
        20 => unstuff_lsb_fixed::<20>(raw, out),
        21 => unstuff_lsb_fixed::<21>(raw, out),
        22 => unstuff_lsb_fixed::<22>(raw, out),
        23 => unstuff_lsb_fixed::<23>(raw, out),
        24 => unstuff_lsb_fixed::<24>(raw, out),
        25 => unstuff_lsb_fixed::<25>(raw, out),
        26 => unstuff_lsb_fixed::<26>(raw, out),
        27 => unstuff_lsb_fixed::<27>(raw, out),
        28 => unstuff_lsb_fixed::<28>(raw, out),
        29 => unstuff_lsb_fixed::<29>(raw, out),
        30 => unstuff_lsb_fixed::<30>(raw, out),
        31 => unstuff_lsb_fixed::<31>(raw, out),
        _ => {}
    }
}

#[cfg(test)]
#[path = "bitstuffer2_tests.rs"]
mod tests;
