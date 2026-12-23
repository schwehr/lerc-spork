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

//! Legacy LERC1 (`CntZImage` v11) multi-band decoder and header inspection (`Lerc.cpp`).

#![forbid(unsafe_code)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::error::{DataType, ErrCode, LercResult};
use crate::lerc1::cntz_image::{
    BandPart, CntZImage, LERC1_HEADER_SIZE_BAND0, LERC1_HEADER_SIZE_BAND1, LERC1_MAX_Z_ERROR_LIMIT,
};
use crate::limits::{floor_f64, ByteReader, WriteByte, WriteSlot};

/// Mutable output slices for per-band min/max ranges populated by [`get_blob_info`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BandRanges<'a, S = f64> {
    pub mins: &'a mut [S],
    pub maxs: &'a mut [S],
}

/// Controls whether invalid pixels (`cnt <= 0.0`) fail conversion when no mask slice is supplied.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum MaskPolicy {
    /// Band `> 0` with `nMasks <= 1`: skips invalid pixels without failing.
    Optional,
    /// Band 0 with `nMasks == 0`: rejects any invalid pixel (`Lerc.cpp:836`).
    Required,
}

/// Aggregated LERC1 blob metadata matching `Lerc::GetLercInfo` (`Lerc.cpp:187-270`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Lerc1BlobInfo {
    pub width: i32,
    pub height: i32,
    pub n_bands: i32,
    pub num_valid_pixel: i32,
    pub blob_size: usize,
    pub n_masks: i32,
    pub max_z_error: f64,
    pub z_min: f64,
    pub z_max: f64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone)]
struct InfoAccumulator {
    z_min_all: f64,
    z_max_all: f64,
    last_num_valid_pixel: i32,
    last_n_masks: i32,
    n_bands: i32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl InfoAccumulator {
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret.n_bands == 0,
    ))]
    fn new() -> Self {
        Self {
            z_min_all: f64::from(f32::MAX),
            z_max_all: f64::from(f32::MIN),
            last_num_valid_pixel: 0,
            last_n_masks: 0,
            n_bands: 0,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            img.inv(),
            old(self).n_bands >= 0,
        ensures
            ret is Ok ==> final(self).n_bands == old(self).n_bands + 1,
            final(self).n_bands >= old(self).n_bands,
    ))]
    fn record_band<S: WriteSlot<f64>>(
        &mut self,
        img: &CntZImage,
        band_ranges: &mut Option<BandRanges<'_, S>>,
    ) -> LercResult<()> {
        #[cfg(verus_keep_ghost)]
        proof! {
            img.lemma_inv_bounds();
        }
        let mut valid_count: i32 = 0;
        let mut band_z_min = f32::MAX;
        let mut band_z_max = f32::MIN;
        let pixels = img.pixels();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            it =>
            invariant
                img.inv(),
                pixels@ == img.spec_data(),
                pixels@.len() <= i32::MAX as usize,
                it.seq().len() == pixels@.len(),
                0 <= valid_count && valid_count <= it.index(),
        ))]
        for px in pixels {
            if px.cnt > 0.0 {
                valid_count += 1;
                if px.z < band_z_min {
                    band_z_min = px.z;
                }
                if px.z > band_z_max {
                    band_z_max = px.z;
                }
            }
        }

        let min_f64 = f64::from(band_z_min);
        let max_f64 = f64::from(band_z_max);
        if min_f64 < self.z_min_all {
            self.z_min_all = min_f64;
        }
        if max_f64 > self.z_max_all {
            self.z_max_all = max_f64;
        }
        self.last_num_valid_pixel = valid_count;
        self.last_n_masks = if valid_count < (img.num_pixels() as i32) { 1 } else { 0 };

        if let Some(ranges) = band_ranges.as_mut() {
            let band_idx = self.n_bands as usize;
            let (Some(min_slot), Some(max_slot)) =
                (ranges.mins.get_mut(band_idx), ranges.maxs.get_mut(band_idx))
            else {
                return Err(ErrCode::BufferTooSmall);
            };
            min_slot.write_slot(min_f64);
            max_slot.write_slot(max_f64);
        }

        self.n_bands = self.n_bands.checked_add(1).ok_or(ErrCode::Failed)?;
        Ok(())
    }
}

/// Inspects a LERC1 blob (`Lerc.cpp:187-270`), optionally populating per-band min/max ranges.
///
/// Matches C++ fixed info semantics (`version = 0, dt = Float, nDepth = 1, nUsesNoData = 0`) and
/// stops the multi-band scan cleanly via strict `<` on `blob_size + LERC1_HEADER_SIZE_BAND1`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret matches Ok(info) ==> info.n_bands >= 1 && info.blob_size <= blob@.len(),
))]
pub fn get_blob_info(
    blob: &[u8],
    band_ranges: Option<BandRanges<'_, f64>>,
) -> LercResult<Lerc1BlobInfo> {
    get_blob_info_with_ranges(blob, band_ranges)
}

/// Inspects a LERC1 blob (`Lerc.cpp:187-270`), optionally populating write-only per-band ranges.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret matches Ok(info) ==> info.n_bands >= 1 && info.blob_size <= blob@.len(),
))]
pub fn get_blob_info_with_ranges<S: WriteSlot<f64>>(
    blob: &[u8],
    mut band_ranges: Option<BandRanges<'_, S>>,
) -> LercResult<Lerc1BlobInfo> {
    if blob.len() < LERC1_HEADER_SIZE_BAND0 {
        return Err(ErrCode::Failed);
    }

    let mut img = CntZImage::new();
    let mut reader = ByteReader::new(blob);
    let mut acc = InfoAccumulator::new();

    let hdr0 = img.read(&mut reader, LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ)?;
    let mut blob_size = blob.len() - reader.remaining();
    acc.record_band(&img, &mut band_ranges)?;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            img.inv(),
            acc.n_bands >= 1,
            blob_size <= blob@.len(),
        invariant_except_break
            reader.spec_buf().len() <= blob@.len(),
            blob_size == blob@.len() - reader.spec_buf().len(),
        decreases reader.spec_buf().len(),
    ))]
    while blob_size < blob.len() && blob.len() - blob_size > LERC1_HEADER_SIZE_BAND1 {
        let Ok(_) = img.read(&mut reader, LERC1_MAX_Z_ERROR_LIMIT, BandPart::ZOnly) else {
            break;
        };
        blob_size = blob.len() - reader.remaining();
        acc.record_band(&img, &mut band_ranges)?;
    }

    Ok(Lerc1BlobInfo {
        width: hdr0.width,
        height: hdr0.height,
        n_bands: acc.n_bands,
        num_valid_pixel: acc.last_num_valid_pixel,
        blob_size,
        n_masks: acc.last_n_masks,
        max_z_error: hdr0.max_z_error,
        z_min: acc.z_min_all,
        z_max: acc.z_max_all,
    })
}

/// Decodes `n_bands` of LERC1 data into caller-sized little-endian destination bytes and
/// optional valid-byte masks (`Lerc::DecodeTempl`, `Lerc.cpp:493-517`).
///
/// Note for `T4.6` `codec.rs`/`ffi.rs`: C-API parameter validation (`ErrCode::WrongParam` and
/// `ErrCode::DimensionsTooLarge`) must run upfront before calling this internal decoder (matching
/// `Lerc.cpp:405-412`), and C++ ignores `nDepth > 1` on LERC1 fallback (`Lerc.cpp:511-512`).
#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(dst)@.len() == old(dst)@.len(),
))]
pub fn decode_bands<B: WriteByte>(
    blob: &[u8],
    n_cols: i32,
    n_rows: i32,
    n_bands: i32,
    n_masks: i32,
    data_type: DataType,
    dst: &mut [B],
    mut valid_bytes: Option<&mut [B]>,
) -> LercResult<()> {
    if n_cols <= 0
        || n_rows <= 0
        || n_bands <= 0
        || !(n_masks == 0 || n_masks == 1 || n_masks == n_bands)
    {
        return Err(ErrCode::Failed);
    }

    let n_pix = (n_cols as usize).checked_mul(n_rows as usize).ok_or(ErrCode::Failed)?;
    let elem_bytes = data_type.size_bytes();
    let band_bytes = n_pix.checked_mul(elem_bytes).ok_or(ErrCode::Failed)?;
    let total_dst_bytes = band_bytes.checked_mul(n_bands as usize).ok_or(ErrCode::Failed)?;
    if dst.len() < total_dst_bytes {
        return Err(ErrCode::Failed);
    }

    if n_masks > 0 {
        let total_mask_bytes = n_pix.checked_mul(n_masks as usize).ok_or(ErrCode::Failed)?;
        let mask_ok = match &valid_bytes {
            Some(mask) => mask.len() >= total_mask_bytes,
            None => false,
        };
        if !mask_ok {
            return Err(ErrCode::Failed);
        }
    }

    let mut reader = ByteReader::new(blob);
    let mut img = CntZImage::new();
    let n_bands_usize = n_bands as usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            img.inv(),
            dst@.len() == old(dst)@.len(),
            total_dst_bytes == (band_bytes as int) * (n_bands_usize as int),
            dst@.len() >= total_dst_bytes,
            n_masks <= 0 || n_masks == 1 || n_masks == n_bands,
            n_masks > 0 ==> (n_pix as int) * (n_masks as int) <= usize::MAX as int,
    ))]
    for i_band in 0..n_bands_usize {
        let min_header =
            if i_band == 0 { LERC1_HEADER_SIZE_BAND0 } else { LERC1_HEADER_SIZE_BAND1 };
        if reader.remaining() < min_header {
            return Err(ErrCode::Failed);
        }

        let part = if i_band == 0 { BandPart::CntAndZ } else { BandPart::ZOnly };
        let _ = img.read(&mut reader, LERC1_MAX_Z_ERROR_LIMIT, part)?;
        if img.width() != (n_cols as usize) || img.height() != (n_rows as usize) {
            return Err(ErrCode::Failed);
        }

        #[cfg(verus_keep_ghost)]
        proof! {
            assert((i_band as int) * (band_bytes as int) + (band_bytes as int) <= total_dst_bytes as int) by (nonlinear_arith)
                requires
                    i_band < n_bands_usize,
                    total_dst_bytes as int == (band_bytes as int) * (n_bands_usize as int);
        }
        let dst_start = i_band * band_bytes;
        let dst_band = dst.get_mut(dst_start..dst_start + band_bytes).ok_or(ErrCode::Failed)?;

        let mask_band = if i_band < (n_masks as usize) {
            let mask_all = match &mut valid_bytes {
                Some(m) => &mut **m,
                None => return Err(ErrCode::Failed),
            };
            let mask_start = i_band.checked_mul(n_pix).ok_or(ErrCode::Failed)?;
            let mask_end = mask_start.checked_add(n_pix).ok_or(ErrCode::Failed)?;
            Some(mask_all.get_mut(mask_start..mask_end).ok_or(ErrCode::Failed)?)
        } else {
            None
        };

        let mask_policy = if i_band == 0 { MaskPolicy::Required } else { MaskPolicy::Optional };
        convert_band(&img, data_type, dst_band, mask_band, mask_policy)?;
    }

    Ok(())
}

/// Converts one decoded `CntZImage` band into little-endian pixel bytes and optional mask bytes
/// (`Lerc::Convert`, `Lerc.cpp:798-845`), never reading invalid destination slots.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(dst)@.len() == old(dst)@.len(),
))]
pub fn convert_band<B: WriteByte>(
    img: &CntZImage,
    data_type: DataType,
    dst: &mut [B],
    valid_bytes: Option<&mut [B]>,
    mask_policy: MaskPolicy,
) -> LercResult<()> {
    let pixels = img.pixels();
    let num_pixels = pixels.len();
    let elem_bytes = data_type.size_bytes();
    let total_bytes = num_pixels.checked_mul(elem_bytes).ok_or(ErrCode::Failed)?;
    if num_pixels == 0 || dst.len() != total_bytes {
        return Err(ErrCode::Failed);
    }

    if let Some(mask) = valid_bytes {
        if mask.len() != num_pixels {
            return Err(ErrCode::Failed);
        }
        let mut k = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_pixels == pixels@.len(),
                elem_bytes == data_type.spec_size_bytes(),
                total_bytes == (num_pixels as int) * (elem_bytes as int),
                dst@.len() == total_bytes,
                mask@.len() == num_pixels,
                k <= num_pixels,
            decreases num_pixels - k,
        ))]
        while k < num_pixels {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((k as int) * (elem_bytes as int) + (elem_bytes as int) <= (num_pixels as int) * (elem_bytes as int)) by (nonlinear_arith)
                    requires k < num_pixels, elem_bytes >= 1;
            }
            let px = *pixels.get(k).ok_or(ErrCode::Failed)?;
            let off = k * elem_bytes;
            let dst_slot = dst.get_mut(off..off + elem_bytes).ok_or(ErrCode::Failed)?;
            let mask_slot = mask.get_mut(k).ok_or(ErrCode::Failed)?;
            let valid = px.cnt > 0.0;
            if valid {
                write_pixel(dst_slot, data_type, px.z);
            }
            mask_slot.write_byte(u8::from(valid));
            k += 1;
        }
    } else {
        let mut k = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                num_pixels == pixels@.len(),
                elem_bytes == data_type.spec_size_bytes(),
                total_bytes == (num_pixels as int) * (elem_bytes as int),
                dst@.len() == old(dst)@.len(),
                dst@.len() == total_bytes,
                k <= num_pixels,
            decreases num_pixels - k,
        ))]
        while k < num_pixels {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((k as int) * (elem_bytes as int) + (elem_bytes as int) <= (num_pixels as int) * (elem_bytes as int)) by (nonlinear_arith)
                    requires k < num_pixels, elem_bytes >= 1;
            }
            let px = *pixels.get(k).ok_or(ErrCode::Failed)?;
            let off = k * elem_bytes;
            let dst_slot = dst.get_mut(off..off + elem_bytes).ok_or(ErrCode::Failed)?;
            if px.cnt > 0.0 {
                write_pixel(dst_slot, data_type, px.z);
            } else if mask_policy == MaskPolicy::Required {
                return Err(ErrCode::Failed);
            }
            k += 1;
        }
    }

    Ok(())
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn round_lerc1_f32(z: f32) -> f64 {
    floor_f64(f64::from(z) + 0.5)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(dst)@.len() == old(dst)@.len(),
))]
fn write_pixel<B: WriteByte>(dst: &mut [B], data_type: DataType, z: f32) {
    match data_type {
        DataType::Char => write_le_bytes(dst, (round_lerc1_f32(z) as i8).to_le_bytes()),
        DataType::UChar => write_le_bytes(dst, (round_lerc1_f32(z) as u8).to_le_bytes()),
        DataType::Short => write_le_bytes(dst, (round_lerc1_f32(z) as i16).to_le_bytes()),
        DataType::UShort => write_le_bytes(dst, (round_lerc1_f32(z) as u16).to_le_bytes()),
        DataType::Int => write_le_bytes(dst, (round_lerc1_f32(z) as i32).to_le_bytes()),
        DataType::UInt => write_le_bytes(dst, (round_lerc1_f32(z) as u32).to_le_bytes()),
        DataType::Float => write_le_bytes(dst, z.to_le_bytes()),
        DataType::Double => write_le_bytes(dst, f64::from(z).to_le_bytes()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(dst)@.len() == old(dst)@.len(),
))]
fn write_le_bytes<const N: usize, B: WriteByte>(dst: &mut [B], bytes: [u8; N]) {
    for (slot, &b) in dst.iter_mut().zip(bytes.iter()) {
        slot.write_byte(b);
    }
}

#[cfg(test)]
#[path = "decode_tests.rs"]
mod tests;
