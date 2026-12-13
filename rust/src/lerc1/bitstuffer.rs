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

//! Legacy LERC1 unsigned-integer bit-stuffer decoder (`Lerc1Decode/BitStuffer.cpp`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::error::{ErrCode, LercResult};
use crate::limits::{try_resize_zeroed, ByteReader};

/// Decodes a LERC1 `BitStuffer` payload into `data_vec`, clearing any stale contents.
///
/// Matches `BitStuffer::read` (`BitStuffer.cpp:33-141`), including masking the header byte with
/// `& 63` (rejecting `>= 32`) and unpacking MSB-first words with big-endian tail padding.
pub fn read_into(
    reader: &mut ByteReader<'_>,
    data_vec: &mut Vec<u32>,
    max_element_count: usize,
) -> LercResult<()> {
    let num_bits_byte = reader.read_u8()?;
    let bits67 = num_bits_byte >> 6;
    let n_bytes_count = if bits67 == 0 { 4 } else { 3 - usize::from(bits67) };

    let num_bits = usize::from(num_bits_byte & 63);
    if num_bits >= 32 {
        return Err(ErrCode::Failed);
    }

    let num_elements = read_uint(reader, n_bytes_count)?;
    let num_elements_usize = usize::try_from(num_elements).map_err(|_| ErrCode::Failed)?;
    if num_elements_usize > max_element_count {
        return Err(ErrCode::Failed);
    }

    let total_bits = u64::from(num_elements) * (num_bits as u64);
    let num_bytes = usize::try_from(total_bits.div_ceil(8)).map_err(|_| ErrCode::Failed)?;
    if total_bits > 0 && reader.remaining() < num_bytes {
        return Err(ErrCode::Failed);
    }

    try_resize_zeroed(data_vec, num_elements_usize)?;
    if total_bits == 0 {
        return Ok(());
    }

    let raw = reader.read_bytes(num_bytes)?;
    let (chunks, tail) = raw.as_chunks::<4>();
    let last_word = if !tail.is_empty() {
        let mut last_bytes = [0u8; 4];
        last_bytes.get_mut(4 - tail.len()..).ok_or(ErrCode::Failed)?.copy_from_slice(tail);
        u32::from_le_bytes(last_bytes)
    } else {
        0
    };

    let word_at =
        |idx: usize| -> u32 { chunks.get(idx).copied().map_or(last_word, u32::from_le_bytes) };

    let mut word_idx: usize = 0;
    let mut bit_pos: usize = 0;
    let rshift = 32 - num_bits;

    for dst in data_vec.iter_mut() {
        let rem_bits = 32 - bit_pos;
        if rem_bits >= num_bits {
            *dst = (word_at(word_idx) << bit_pos) >> rshift;
            bit_pos += num_bits;
            if bit_pos == 32 {
                bit_pos = 0;
                word_idx += 1;
            }
        } else {
            let hi = (word_at(word_idx) << bit_pos) >> rshift;
            word_idx += 1;
            bit_pos -= rshift;
            *dst = hi | (word_at(word_idx) >> (32 - bit_pos));
        }
    }

    Ok(())
}

/// Convenience wrapper allocating a fresh decoded `Vec<u32>`.
#[cfg(test)]
pub fn read(reader: &mut ByteReader<'_>, max_element_count: usize) -> LercResult<Vec<u32>> {
    let mut data_vec = Vec::new();
    read_into(reader, &mut data_vec, max_element_count)?;
    Ok(data_vec)
}

fn read_uint(reader: &mut ByteReader<'_>, num_bytes: usize) -> LercResult<u32> {
    match num_bytes {
        1 => Ok(u32::from(reader.read_u8()?)),
        2 => Ok(u32::from(reader.read_u16_le()?)),
        4 => reader.read_u32_le(),
        _ => Err(ErrCode::Failed),
    }
}

#[cfg(test)]
#[path = "bitstuffer_tests.rs"]
mod tests;
