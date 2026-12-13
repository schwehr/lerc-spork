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

//! RLE bitmask codec matching `RLE.{h,cpp}`.

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::error::{ErrCode, LercResult};
use crate::limits::{try_extend_from_slice, try_push, try_vec_zeroed, ByteReader};

/// Minimum run length of identical bytes required to switch into repeat mode (`RLE::m_minNumEven`).
const MIN_NUM_EVEN: usize = 5;
const MAX_RUN_LEN: usize = 32_767;
const EOF_MARKER: i16 = -32_768;

/// Computes exact RLE output byte count for `arr` (`RLE::computeNumBytesRLE`, `RLE.cpp:33-120`).
pub fn compute_num_bytes_rle(arr: &[u8]) -> LercResult<usize> {
    if arr.is_empty() {
        return Err(ErrCode::Failed);
    }

    let mut sum: usize = 0;
    let mut cnt_odd: usize = 0;
    let mut cnt_even: usize = 0;
    let mut cnt_total: usize = 0;
    let mut b_odd = true;

    while cnt_total + 1 < arr.len() {
        let cur = *arr.get(cnt_total).ok_or(ErrCode::Failed)?;
        let next = *arr.get(cnt_total + 1).ok_or(ErrCode::Failed)?;
        if cur != next {
            if b_odd {
                cnt_odd += 1;
            } else {
                sum = sum.checked_add(3).ok_or(ErrCode::Failed)?;
                b_odd = true;
                cnt_odd = 0;
                cnt_even = 0;
            }
        } else if !b_odd {
            cnt_even += 1;
        } else if has_even_run(arr, cnt_total) {
            if cnt_odd > 0 {
                sum = sum.checked_add(2 + cnt_odd).ok_or(ErrCode::Failed)?;
            }
            b_odd = false;
            cnt_odd = 0;
            cnt_even = 1;
        } else {
            cnt_odd += 1;
        }

        cnt_total += 1;
        if cnt_odd == MAX_RUN_LEN {
            sum = sum.checked_add(2 + MAX_RUN_LEN).ok_or(ErrCode::Failed)?;
            cnt_odd = 0;
        }
        if cnt_even == MAX_RUN_LEN {
            sum = sum.checked_add(3).ok_or(ErrCode::Failed)?;
            cnt_even = 0;
        }
    }

    if b_odd {
        cnt_odd += 1;
        sum = sum.checked_add(2 + cnt_odd).ok_or(ErrCode::Failed)?;
    } else {
        sum = sum.checked_add(3).ok_or(ErrCode::Failed)?;
    }

    sum.checked_add(2).ok_or(ErrCode::Failed)
}

/// RLE-compresses `arr` into reusable `out` in a single pass, returning total encoded bytes.
pub fn compress_into(arr: &[u8], out: &mut Vec<u8>) -> LercResult<usize> {
    if arr.is_empty() {
        return Err(ErrCode::Failed);
    }
    out.clear();
    let reserve_hint = arr.len().min(65_536).saturating_add(4);
    out.try_reserve(reserve_hint).map_err(|_| ErrCode::Failed)?;
    try_extend_from_slice(out, &[0u8; 2])?;

    let mut cnt_pos: usize = 0;
    let mut cnt_odd: usize = 0;
    let mut cnt_even: usize = 0;
    let mut cnt_total: usize = 0;
    let mut b_odd = true;

    while cnt_total + 1 < arr.len() {
        let cur = *arr.get(cnt_total).ok_or(ErrCode::Failed)?;
        let next = *arr.get(cnt_total + 1).ok_or(ErrCode::Failed)?;
        if cur != next {
            try_push(out, cur)?;
            if b_odd {
                cnt_odd += 1;
            } else {
                cnt_even += 1;
                write_count_push(out, -(cnt_even as i16), &mut cnt_pos, true)?;
                b_odd = true;
                cnt_odd = 0;
                cnt_even = 0;
            }
        } else if !b_odd {
            cnt_even += 1;
        } else if has_even_run(arr, cnt_total) {
            if cnt_odd > 0 {
                write_count_push(out, cnt_odd as i16, &mut cnt_pos, true)?;
            }
            b_odd = false;
            cnt_odd = 0;
            cnt_even = 1;
        } else {
            try_push(out, cur)?;
            cnt_odd += 1;
        }

        if cnt_odd == MAX_RUN_LEN {
            write_count_push(out, cnt_odd as i16, &mut cnt_pos, true)?;
            cnt_odd = 0;
        }
        if cnt_even == MAX_RUN_LEN {
            try_push(out, cur)?;
            write_count_push(out, -(cnt_even as i16), &mut cnt_pos, true)?;
            cnt_even = 0;
        }

        cnt_total += 1;
    }

    let last = *arr.get(cnt_total).ok_or(ErrCode::Failed)?;
    try_push(out, last)?;
    if b_odd {
        cnt_odd += 1;
        write_count_push(out, cnt_odd as i16, &mut cnt_pos, true)?;
    } else {
        cnt_even += 1;
        write_count_push(out, -(cnt_even as i16), &mut cnt_pos, true)?;
    }

    write_count_push(out, EOF_MARKER, &mut cnt_pos, false)?;
    Ok(out.len())
}

/// RLE-compresses `arr` bit-for-bit equivalently to `RLE::compress` (`RLE.cpp:124-255`).
pub fn compress(arr: &[u8]) -> LercResult<Vec<u8>> {
    let mut out = Vec::new();
    let _ = compress_into(arr, &mut out)?;
    Ok(out)
}

/// Decompresses RLE bytes from `src` into `dst`, returning the number of decompressed bytes
/// written (`RLE::decompress(..., Byte* arr, size_t arrSize)`, `RLE.cpp:303-336`).
pub fn decompress_into(src: &[u8], dst: &mut [u8]) -> LercResult<usize> {
    let mut reader = ByteReader::new(src);
    let mut arr_idx: usize = 0;
    let mut cnt = reader.read_i16_le()?;

    while cnt != EOF_MARKER {
        let count = usize::from(cnt.unsigned_abs());
        let payload_len = if cnt <= 0 { 1 } else { count };
        // Must hold payload_len bytes plus the following 2-byte count / EOF header.
        if reader.remaining() < payload_len + 2 {
            return Err(ErrCode::Failed);
        }
        let next_idx = arr_idx.checked_add(count).ok_or(ErrCode::Failed)?;
        let out_slice = dst.get_mut(arr_idx..next_idx).ok_or(ErrCode::Failed)?;

        if cnt > 0 {
            out_slice.copy_from_slice(reader.read_bytes(payload_len)?);
        } else {
            out_slice.fill(reader.read_u8()?);
        }

        arr_idx = next_idx;
        cnt = reader.read_i16_le()?;
    }

    Ok(arr_idx)
}

/// Counts and allocates exact storage before decompressing (`RLE::decompress(..., Byte** arr)`,
/// `RLE.cpp:259-299`). Rejects empty decoded streams (`sum == 0`) matching C++.
pub fn decompress_alloc(src: &[u8], max_out: usize) -> LercResult<Vec<u8>> {
    let mut reader = ByteReader::new(src);
    let mut sum: usize = 0;
    let mut cnt = reader.read_i16_le()?;

    while cnt != EOF_MARKER {
        let count = usize::from(cnt.unsigned_abs());
        let payload_len = if cnt <= 0 { 1 } else { count };
        if reader.remaining() < payload_len + 2 {
            return Err(ErrCode::Failed);
        }
        sum = sum.checked_add(count).ok_or(ErrCode::Failed)?;
        if sum > max_out {
            return Err(ErrCode::Failed);
        }
        reader.skip(payload_len)?;
        cnt = reader.read_i16_le()?;
    }

    if sum == 0 {
        return Err(ErrCode::Failed);
    }

    let mut dst = try_vec_zeroed(sum)?;
    let _ = decompress_into(src, &mut dst)?;
    Ok(dst)
}

fn has_even_run(arr: &[u8], cnt_total: usize) -> bool {
    if cnt_total + MIN_NUM_EVEN >= arr.len() {
        return false;
    }
    arr.get(cnt_total..cnt_total + MIN_NUM_EVEN).is_some_and(|window| {
        window.first().is_some_and(|&first| window.iter().all(|&b| b == first))
    })
}

fn write_count_push(
    out: &mut Vec<u8>,
    cnt: i16,
    cnt_pos: &mut usize,
    reserve_next: bool,
) -> LercResult<()> {
    let slot = out.get_mut(*cnt_pos..*cnt_pos + 2).ok_or(ErrCode::Failed)?;
    slot.copy_from_slice(&cnt.to_le_bytes());
    if reserve_next {
        *cnt_pos = out.len();
        try_extend_from_slice(out, &[0u8; 2])?;
    }
    Ok(())
}

#[cfg(test)]
#[path = "rle_tests.rs"]
mod tests;
