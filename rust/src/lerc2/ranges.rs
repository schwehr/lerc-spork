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

//! LERC2 per-depth min/max range parsing and multi-band blob inspection (`Lerc2.cpp`, `Lerc.cpp`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::bitmask::BitMask;
use crate::error::{DataType, ErrCode, LercResult};
use crate::lerc1::BandRanges;
use crate::lerc2::header::{
    peek_header_info, read_header, read_mask, read_variable_data_type, Lerc2HeaderInfo,
};
use crate::limits::{try_resize_zeroed, ByteReader, WriteSlot, MAX_BLOB_BYTES};

/// Aggregated LERC2 blob metadata matching `Lerc::GetLercInfo` (`Lerc.cpp:101-182`).
///
/// Note: `z_min` and `z_max` contain the aggregated band header bounds directly; `T4.6`
/// `lerc_getBlobInfo` overrides `dataRangeArray[0..2]` to `-1.0` when `n_depth > 1` and
/// `n_uses_no_data_value > 0` (`Lerc_c_api_impl.cpp:147-153`).
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Lerc2BlobInfo {
    pub version: i32,
    pub dt: DataType,
    pub n_depth: i32,
    pub n_cols: i32,
    pub n_rows: i32,
    pub n_bands: i32,
    pub num_valid_pixel: i32,
    pub blob_size: usize,
    pub n_masks: i32,
    pub n_uses_no_data_value: i32,
    pub max_z_error: f64,
    pub z_min: f64,
    pub z_max: f64,
}

fn read_min_max_into<S: WriteSlot<f64>>(
    reader: &mut ByteReader<'_>,
    dt: DataType,
    min_out: &mut [S],
    max_out: &mut [S],
) -> LercResult<()> {
    let count = min_out.len();
    let need_bytes =
        count.checked_mul(2).and_then(|c| c.checked_mul(dt.size_bytes())).ok_or(ErrCode::Failed)?;
    if reader.remaining() < need_bytes {
        return Err(ErrCode::Failed);
    }
    for slot in min_out.iter_mut() {
        slot.write_slot(read_variable_data_type(reader, dt)?);
    }
    for slot in max_out.iter_mut() {
        slot.write_slot(read_variable_data_type(reader, dt)?);
    }
    Ok(())
}

/// Reads per-depth `[zMin; nDepth]` then `[zMax; nDepth]` arrays into `z_min_vec`/`z_max_vec`
/// (`Lerc2::ReadMinMaxRanges`, `Lerc2.cpp:2651-2685`).
pub fn read_min_max_ranges(
    reader: &mut ByteReader<'_>,
    dt: DataType,
    n_depth: usize,
    z_min_vec: &mut Vec<f64>,
    z_max_vec: &mut Vec<f64>,
) -> LercResult<()> {
    let need_bytes = n_depth
        .checked_mul(2)
        .and_then(|c| c.checked_mul(dt.size_bytes()))
        .ok_or(ErrCode::Failed)?;
    if reader.remaining() < need_bytes {
        return Err(ErrCode::Failed);
    }
    try_resize_zeroed(z_min_vec, n_depth)?;
    try_resize_zeroed(z_max_vec, n_depth)?;
    read_min_max_into(reader, dt, z_min_vec, z_max_vec)
}

/// Compares `z_min_vec` and `z_max_vec` bit-for-bit (`memcmp` at `Lerc2.h:736`).
#[must_use]
pub fn check_min_max_equal(z_min_vec: &[f64], z_max_vec: &[f64]) -> bool {
    z_min_vec.len() == z_max_vec.len()
        && z_min_vec.iter().zip(z_max_vec.iter()).all(|(a, b)| a.to_bits() == b.to_bits())
}

fn fill_write_slots<S: WriteSlot<f64>>(slots: &mut [S], val: f64) {
    for slot in slots.iter_mut() {
        slot.write_slot(val);
    }
}

/// Computes per-depth min/max bounds for a single LERC2 band without decoding pixel payloads
/// (`Lerc::GetRanges` + `Lerc2::GetRanges`, `Lerc.cpp:1017-1045`, `Lerc2.cpp:514-573`).
///
/// Intentionally skips Fletcher-32 verification to match C++ `Lerc2::GetRanges`.
pub fn get_band_ranges(
    blob: &[u8],
    bit_mask: &mut BitMask,
    mins: &mut [f64],
    maxs: &mut [f64],
) -> LercResult<Lerc2HeaderInfo> {
    get_band_ranges_slots(blob, bit_mask, mins, maxs)
}

fn get_band_ranges_slots<S: WriteSlot<f64>>(
    blob: &[u8],
    bit_mask: &mut BitMask,
    mins: &mut [S],
    maxs: &mut [S],
) -> LercResult<Lerc2HeaderInfo> {
    let mut reader = ByteReader::new(blob);
    let header = read_header(&mut reader)?;
    let n_depth = header.n_depth as usize;

    let (Some(min_out), Some(max_out)) = (mins.get_mut(..n_depth), maxs.get_mut(..n_depth)) else {
        return Err(ErrCode::BufferTooSmall);
    };

    if n_depth == 1 {
        fill_write_slots(min_out, header.z_min);
        fill_write_slots(max_out, header.z_max);
        return Ok(header);
    }

    if header.pass_no_data_values != 0 {
        return Err(ErrCode::HasNoData);
    }

    read_mask(&mut reader, &header, bit_mask)?;

    if header.num_valid_pixel == 0 {
        fill_write_slots(min_out, 0.0);
        fill_write_slots(max_out, 0.0);
        return Ok(header);
    }

    if header.z_min == header.z_max {
        fill_write_slots(min_out, header.z_min);
        fill_write_slots(max_out, header.z_min);
        return Ok(header);
    }

    read_min_max_into(&mut reader, header.dt, min_out, max_out)?;
    Ok(header)
}

/// Inspects a single- or multi-band LERC2 blob (`Lerc::GetLercInfo`, `Lerc.cpp:101-182`).
pub fn get_blob_info(
    blob: &[u8],
    band_ranges: Option<BandRanges<'_, f64>>,
) -> LercResult<Lerc2BlobInfo> {
    get_blob_info_with_ranges(blob, band_ranges)
}

/// Inspects a single- or multi-band LERC2 blob, optionally populating write-only range slots.
pub fn get_blob_info_with_ranges<S: WriteSlot<f64>>(
    blob: &[u8],
    mut band_ranges: Option<BandRanges<'_, S>>,
) -> LercResult<Lerc2BlobInfo> {
    let (hdr0, b_has_mask0) = peek_header_info(blob)?;
    let mut n_masks = i32::from(b_has_mask0 || hdr0.num_valid_pixel == 0);
    let mut has_no_data = hdr0.pass_no_data_values != 0;
    let mut bit_mask = BitMask::empty();

    if let Some(ref mut ranges) = band_ranges {
        let _ = get_band_ranges_slots(blob, &mut bit_mask, ranges.mins, ranges.maxs)?;
    }

    let mut total_blob_size = hdr0.blob_size as usize;
    if total_blob_size > blob.len() {
        return Err(ErrCode::Failed);
    }

    let mut n_bands: i32 = 1;
    let mut z_min_all = hdr0.z_min;
    let mut z_max_all = hdr0.z_max;
    let mut max_z_error_all = hdr0.max_z_error;
    let mut try_next = hdr0.version <= 5 || hdr0.n_blobs_more > 0;
    let band_depth = hdr0.n_depth as usize;

    while try_next {
        let rest = blob.get(total_blob_size..).ok_or(ErrCode::Failed)?;
        let Ok((hd, b_has_mask)) = peek_header_info(rest) else {
            break;
        };

        if hd.n_depth != hdr0.n_depth
            || hd.n_cols != hdr0.n_cols
            || hd.n_rows != hdr0.n_rows
            || hd.dt != hdr0.dt
        {
            return Err(ErrCode::Failed);
        }

        try_next = hd.version <= 5 || hd.n_blobs_more > 0;
        if hd.pass_no_data_values != 0 {
            has_no_data = true;
        }
        if b_has_mask || hd.num_valid_pixel != hdr0.num_valid_pixel {
            n_masks = 2;
        }

        let next_size =
            (total_blob_size as u64).checked_add(hd.blob_size as u64).ok_or(ErrCode::Failed)?;
        if next_size > MAX_BLOB_BYTES || (next_size as usize) > blob.len() {
            return Err(ErrCode::Failed);
        }

        z_min_all = c_min_f64(z_min_all, hd.z_min);
        z_max_all = c_max_f64(z_max_all, hd.z_max);
        max_z_error_all = c_max_f64(max_z_error_all, hd.max_z_error);

        if let Some(ref mut ranges) = band_ranges {
            let start = (n_bands as usize).checked_mul(band_depth).ok_or(ErrCode::Failed)?;
            let end = start.checked_add(band_depth).ok_or(ErrCode::Failed)?;
            let (Some(min_slice), Some(max_slice)) =
                (ranges.mins.get_mut(start..end), ranges.maxs.get_mut(start..end))
            else {
                return Err(ErrCode::BufferTooSmall);
            };
            let _ = get_band_ranges_slots(rest, &mut bit_mask, min_slice, max_slice)?;
        }

        total_blob_size = next_size as usize;
        n_bands = n_bands.checked_add(1).ok_or(ErrCode::Failed)?;
    }

    let final_masks = if n_masks > 1 { n_bands } else { n_masks };
    let final_nodata = if has_no_data { n_bands } else { 0 };

    Ok(Lerc2BlobInfo {
        version: hdr0.version,
        dt: hdr0.dt,
        n_depth: hdr0.n_depth,
        n_cols: hdr0.n_cols,
        n_rows: hdr0.n_rows,
        n_bands,
        num_valid_pixel: hdr0.num_valid_pixel,
        blob_size: total_blob_size,
        n_masks: final_masks,
        n_uses_no_data_value: final_nodata,
        max_z_error: max_z_error_all,
        z_min: z_min_all,
        z_max: z_max_all,
    })
}

#[inline]
pub(crate) fn c_min_f64(a: f64, b: f64) -> f64 {
    if b < a {
        b
    } else {
        a
    }
}

#[inline]
pub(crate) fn c_max_f64(a: f64, b: f64) -> f64 {
    if b > a {
        b
    } else {
        a
    }
}

#[cfg(test)]
#[path = "ranges_tests.rs"]
mod tests;
