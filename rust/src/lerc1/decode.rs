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

use crate::error::{DataType, ErrCode, LercResult};
use crate::lerc1::cntz_image::{
    BandPart, CntZImage, LERC1_HEADER_SIZE_BAND0, LERC1_HEADER_SIZE_BAND1, LERC1_MAX_Z_ERROR_LIMIT,
};
use crate::limits::{floor_f64, ByteReader, WriteByte, WriteSlot};

/// Mutable output slices for per-band min/max ranges populated by [`get_blob_info`].
pub struct BandRanges<'a, S = f64> {
    pub mins: &'a mut [S],
    pub maxs: &'a mut [S],
}

/// Controls whether invalid pixels (`cnt <= 0.0`) fail conversion when no mask slice is supplied.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum MaskPolicy {
    /// Band `> 0` with `nMasks <= 1`: skips invalid pixels without failing.
    Optional,
    /// Band 0 with `nMasks == 0`: rejects any invalid pixel (`Lerc.cpp:836`).
    Required,
}

/// Aggregated LERC1 blob metadata matching `Lerc::GetLercInfo` (`Lerc.cpp:187-270`).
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

#[derive(Copy, Clone)]
struct InfoAccumulator {
    z_min_all: f64,
    z_max_all: f64,
    last_num_valid_pixel: i32,
    last_n_masks: i32,
    n_bands: i32,
}

impl InfoAccumulator {
    fn new() -> Self {
        Self {
            z_min_all: f64::from(f32::MAX),
            z_max_all: f64::from(-f32::MAX),
            last_num_valid_pixel: 0,
            last_n_masks: 0,
            n_bands: 0,
        }
    }

    fn record_band<S: WriteSlot<f64>>(
        &mut self,
        img: &CntZImage,
        band_ranges: &mut Option<BandRanges<'_, S>>,
    ) -> LercResult<()> {
        let mut valid_count: i32 = 0;
        let mut band_z_min = f32::MAX;
        let mut band_z_max = -f32::MAX;
        for px in img.pixels() {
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
pub fn get_blob_info(
    blob: &[u8],
    band_ranges: Option<BandRanges<'_, f64>>,
) -> LercResult<Lerc1BlobInfo> {
    get_blob_info_with_ranges(blob, band_ranges)
}

/// Inspects a LERC1 blob (`Lerc.cpp:187-270`), optionally populating write-only per-band ranges.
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

    while blob_size + LERC1_HEADER_SIZE_BAND1 < blob.len() {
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
        if valid_bytes.as_deref().is_none_or(|mask| mask.len() < total_mask_bytes) {
            return Err(ErrCode::Failed);
        }
    }

    let mut reader = ByteReader::new(blob);
    let mut img = CntZImage::new();

    for i_band in 0..(n_bands as usize) {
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

        let dst_start = i_band * band_bytes;
        let dst_band = dst.get_mut(dst_start..dst_start + band_bytes).ok_or(ErrCode::Failed)?;

        let mask_band = if i_band < (n_masks as usize) {
            let mask_all = valid_bytes.as_deref_mut().ok_or(ErrCode::Failed)?;
            let mask_start = i_band * n_pix;
            Some(mask_all.get_mut(mask_start..mask_start + n_pix).ok_or(ErrCode::Failed)?)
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
    if num_pixels == 0 || dst.len() != num_pixels.checked_mul(elem_bytes).ok_or(ErrCode::Failed)? {
        return Err(ErrCode::Failed);
    }

    if let Some(mask) = valid_bytes {
        if mask.len() != num_pixels {
            return Err(ErrCode::Failed);
        }
        for ((px, dst_slot), mask_slot) in
            pixels.iter().zip(dst.chunks_exact_mut(elem_bytes)).zip(mask.iter_mut())
        {
            let valid = px.cnt > 0.0;
            if valid {
                write_pixel(dst_slot, data_type, px.z);
            }
            mask_slot.write_byte(u8::from(valid));
        }
    } else {
        for (px, dst_slot) in pixels.iter().zip(dst.chunks_exact_mut(elem_bytes)) {
            if px.cnt > 0.0 {
                write_pixel(dst_slot, data_type, px.z);
            } else if mask_policy == MaskPolicy::Required {
                return Err(ErrCode::Failed);
            }
        }
    }

    Ok(())
}

fn write_pixel<B: WriteByte>(dst: &mut [B], data_type: DataType, z: f32) {
    let rounded = || floor_f64(f64::from(z) + 0.5);
    match data_type {
        DataType::Char => write_le_bytes(dst, (rounded() as i8).to_le_bytes()),
        DataType::UChar => write_le_bytes(dst, (rounded() as u8).to_le_bytes()),
        DataType::Short => write_le_bytes(dst, (rounded() as i16).to_le_bytes()),
        DataType::UShort => write_le_bytes(dst, (rounded() as u16).to_le_bytes()),
        DataType::Int => write_le_bytes(dst, (rounded() as i32).to_le_bytes()),
        DataType::UInt => write_le_bytes(dst, (rounded() as u32).to_le_bytes()),
        DataType::Float => write_le_bytes(dst, z.to_le_bytes()),
        DataType::Double => write_le_bytes(dst, f64::from(z).to_le_bytes()),
    }
}

fn write_le_bytes<const N: usize, B: WriteByte>(dst: &mut [B], bytes: [u8; N]) {
    for (slot, b) in dst.iter_mut().zip(bytes) {
        slot.write_byte(b);
    }
}

#[cfg(test)]
#[path = "decode_tests.rs"]
mod tests;
