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
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bitmask::BitMask;
use crate::error::{DataType, ErrCode, LercResult};
use crate::lerc1::BandRanges;
use crate::lerc2::header::{
    peek_header_info, read_header, read_mask, read_variable_data_type, Lerc2HeaderInfo,
};
#[cfg(verus_keep_ghost)]
use crate::lerc2::header::spec_valid_header;
use crate::limits::{try_resize_zeroed, ByteReader, WriteSlot, MAX_BLOB_BYTES};

/// Aggregated LERC2 blob metadata matching `Lerc::GetLercInfo` (`Lerc.cpp:101-182`).
///
/// Note: `z_min` and `z_max` contain the aggregated band header bounds directly; `T4.6`
/// `lerc_getBlobInfo` overrides `dataRangeArray[0..2]` to `-1.0` when `n_depth > 1` and
/// `n_uses_no_data_value > 0` (`Lerc_c_api_impl.cpp:147-153`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(min_out)@.len() == old(max_out)@.len(),
    ensures
        final(min_out)@.len() == old(min_out)@.len(),
        final(max_out)@.len() == old(max_out)@.len(),
))]
fn read_min_max_into<S: WriteSlot<f64>>(
    reader: &mut ByteReader<'_>,
    dt: DataType,
    min_out: &mut [S],
    max_out: &mut [S],
) -> LercResult<()> {
    let count = min_out.len();
    let Some(two_count) = count.checked_mul(2) else {
        return Err(ErrCode::Failed);
    };
    let Some(need_bytes) = two_count.checked_mul(dt.size_bytes()) else {
        return Err(ErrCode::Failed);
    };
    if reader.remaining() < need_bytes {
        return Err(ErrCode::Failed);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            it.seq().len() == count,
            max_out@.len() == old(max_out)@.len(),
    ))]
    for slot in min_out.iter_mut() {
        slot.write_slot(read_variable_data_type(reader, dt)?);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            it.seq().len() == count,
            min_out@.len() == old(min_out)@.len(),
    ))]
    for slot in max_out.iter_mut() {
        slot.write_slot(read_variable_data_type(reader, dt)?);
    }
    Ok(())
}

/// Reads per-depth `[zMin; nDepth]` then `[zMax; nDepth]` arrays into `z_min_vec`/`z_max_vec`
/// (`Lerc2::ReadMinMaxRanges`, `Lerc2.cpp:2651-2685`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok ==> final(z_min_vec)@.len() == n_depth && final(z_max_vec)@.len() == n_depth,
))]
pub fn read_min_max_ranges(
    reader: &mut ByteReader<'_>,
    dt: DataType,
    n_depth: usize,
    z_min_vec: &mut Vec<f64>,
    z_max_vec: &mut Vec<f64>,
) -> LercResult<()> {
    let Some(two_depth) = n_depth.checked_mul(2) else {
        return Err(ErrCode::Failed);
    };
    let Some(need_bytes) = two_depth.checked_mul(dt.size_bytes()) else {
        return Err(ErrCode::Failed);
    };
    if reader.remaining() < need_bytes {
        return Err(ErrCode::Failed);
    }
    try_resize_zeroed(z_min_vec, n_depth)?;
    try_resize_zeroed(z_max_vec, n_depth)?;
    read_min_max_into(reader, dt, z_min_vec, z_max_vec)
}

/// Compares `z_min_vec` and `z_max_vec` bit-for-bit (`memcmp` at `Lerc2.h:736`).
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret <==> (
            z_min_vec@.len() == z_max_vec@.len()
            && forall|i: int| 0 <= i < z_min_vec@.len()
                ==> #[trigger] z_min_vec@[i].to_bits_spec() == z_max_vec@[i].to_bits_spec()
        ),
))]
pub fn check_min_max_equal(z_min_vec: &[f64], z_max_vec: &[f64]) -> bool {
    if z_min_vec.len() != z_max_vec.len() {
        return false;
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            z_min_vec@.len() == z_max_vec@.len(),
            i <= z_min_vec@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] z_min_vec@[k].to_bits_spec() == z_max_vec@[k].to_bits_spec(),
        decreases z_min_vec@.len() - i,
    ))]
    while i < z_min_vec.len() {
        let (Some(&a), Some(&b)) = (z_min_vec.get(i), z_max_vec.get(i)) else {
            return false;
        };
        if a.to_bits() != b.to_bits() {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(slots)@.len() == old(slots)@.len(),
))]
fn fill_write_slots<S: WriteSlot<f64>>(slots: &mut [S], val: f64) {
    for slot in slots.iter_mut() {
        slot.write_slot(val);
    }
}

/// Computes per-depth min/max bounds for a single LERC2 band without decoding pixel payloads
/// (`Lerc::GetRanges` + `Lerc2::GetRanges`, `Lerc.cpp:1017-1045`, `Lerc2.cpp:514-573`).
///
/// Intentionally skips Fletcher-32 verification to match C++ `Lerc2::GetRanges`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(bit_mask).inv(),
    ensures
        final(bit_mask).inv(),
        ret matches Ok(h) ==> spec_valid_header(h),
))]
pub fn get_band_ranges(
    blob: &[u8],
    bit_mask: &mut BitMask,
    mins: &mut [f64],
    maxs: &mut [f64],
) -> LercResult<Lerc2HeaderInfo> {
    get_band_ranges_slots(blob, bit_mask, mins, maxs)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(bit_mask).inv(),
    ensures
        final(bit_mask).inv(),
        final(mins)@.len() == old(mins)@.len(),
        final(maxs)@.len() == old(maxs)@.len(),
        ret matches Ok(h) ==> spec_valid_header(h),
))]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret matches Ok(info) ==> (
            info.n_depth > 0 && info.n_cols > 0 && info.n_rows > 0
            && info.n_bands >= 1
            && info.blob_size <= blob@.len()
        ),
))]
pub fn get_blob_info(
    blob: &[u8],
    band_ranges: Option<BandRanges<'_, f64>>,
) -> LercResult<Lerc2BlobInfo> {
    get_blob_info_with_ranges(blob, band_ranges)
}

/// Inspects a single- or multi-band LERC2 blob, optionally populating write-only range slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret matches Ok(info) ==> (
            info.n_depth > 0 && info.n_cols > 0 && info.n_rows > 0
            && info.n_bands >= 1
            && info.blob_size <= blob@.len()
        ),
))]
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
    let mut num_valid_pixel_max = hdr0.num_valid_pixel;
    let mut z_min_all = hdr0.z_min;
    let mut z_max_all = hdr0.z_max;
    let mut max_z_error_all = hdr0.max_z_error;
    let mut try_next = hdr0.version <= 5 || hdr0.n_blobs_more > 0;
    let band_depth = hdr0.n_depth as usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_valid_header(hdr0),
            bit_mask.inv(),
            band_depth == hdr0.n_depth as usize,
            total_blob_size <= blob@.len(),
            n_bands >= 1,
            num_valid_pixel_max >= hdr0.num_valid_pixel,
        decreases blob@.len() - total_blob_size,
    ))]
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
        if b_has_mask || hd.num_valid_pixel != num_valid_pixel_max {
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
        if hd.num_valid_pixel > num_valid_pixel_max {
            num_valid_pixel_max = hd.num_valid_pixel;
        }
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
        num_valid_pixel: num_valid_pixel_max,
        blob_size: total_blob_size,
        n_masks: final_masks,
        n_uses_no_data_value: final_nodata,
        max_z_error: max_z_error_all,
        z_min: z_min_all,
        z_max: z_max_all,
    })
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn c_min_f64(a: f64, b: f64) -> f64 {
    if b < a {
        b
    } else {
        a
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
