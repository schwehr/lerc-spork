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

//! Safe multi-band / 4D LERC orchestration (`Lerc.{h,cpp}`, `Lerc_c_api_impl.cpp`).
//!
//! Coordinates LERC2 v2–v6 encoding, LERC2 v1–v6 and LERC1 decoding, `NaN` and mixed-noData mask
//! rewriting, and in-place `decodeToDouble` widening without `unsafe` code.

#![forbid(unsafe_code)]

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bitmask::{masks_differ, BitMask};
use crate::error::{DataType, ErrCode, LercResult};
use crate::lerc1;
use crate::lerc2;
use crate::lerc2::decode::{remap_no_data_bytes, Lerc2Decoder};
use crate::lerc2::encode::Lerc2Encoder;
use crate::lerc2::header::{peek_header_info, LERC2_CURRENT_VERSION};
use crate::lerc2::ranges::c_max_f64;
use crate::limits::{
    check_dimensions, floor_f64, try_resize_zeroed, ByteReader, ByteSink, WriteByte, WriteSlot,
    MAX_BLOB_BYTES,
};

/// Normalized blob metadata across LERC2 (`v0..=v6`) and LERC1 (`CntZImage`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct BlobInfo {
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
impl BlobInfo {
    /// Zero-fills `out` and writes up to 11 `InfoArrOrder` fields (`Lerc_c_api_impl.cpp:108-135`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(out)@.len() == old(out)@.len(),
    ))]
    pub fn write_info_array<S: WriteSlot<u32>>(&self, out: &mut [S]) {
        for slot in out.iter_mut() {
            slot.write_slot(0);
        }
        let fields = [
            self.version as u32,
            self.dt.as_u32(),
            self.n_depth as u32,
            self.n_cols as u32,
            self.n_rows as u32,
            self.n_bands as u32,
            self.num_valid_pixel as u32,
            self.blob_size as u32,
            self.n_masks as u32,
            self.n_depth as u32,
            self.n_uses_no_data_value as u32,
        ];
        for (dst, &val) in out.iter_mut().zip(fields.iter()) {
            dst.write_slot(val);
        }
    }

    /// Zero-fills `out` and writes up to 3 `DataRangeArrOrder` fields
    /// (`Lerc_c_api_impl.cpp:139-155`), resetting `zMin`/`zMax` to `-1.0` for mixed 4D noData.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(out)@.len() == old(out)@.len(),
    ))]
    pub fn write_data_range_array<S: WriteSlot<f64>>(&self, out: &mut [S]) {
        for slot in out.iter_mut() {
            slot.write_slot(0.0);
        }
        let uses_nodata = self.n_depth > 1 && self.n_uses_no_data_value > 0;
        let fields = [
            if uses_nodata { -1.0 } else { self.z_min },
            if uses_nodata { -1.0 } else { self.z_max },
            self.max_z_error,
        ];
        for (dst, &val) in out.iter_mut().zip(fields.iter()) {
            dst.write_slot(val);
        }
    }
}

/// Scalar raster configuration passed to [`compute_compressed_size`] and [`encode`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct EncodeParams {
    pub version: i32,
    pub dt: DataType,
    pub n_depth: i32,
    pub n_cols: i32,
    pub n_rows: i32,
    pub n_bands: i32,
    pub n_masks: i32,
    pub max_z_err: f64,
}

/// Optional per-band noData configuration for 4D encode APIs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, Default)]
pub struct NoDataIn<'a> {
    pub uses_no_data: Option<&'a [u8]>,
    pub no_data_values: Option<&'a [f64]>,
}

/// Optional per-band noData output buffers for 4D decode APIs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct NoDataOut<'a, U = u8, F = f64> {
    pub uses_no_data: Option<&'a mut [U]>,
    pub no_data_values: Option<&'a mut [F]>,
}

impl<U, F> Default for NoDataOut<'_, U, F> {
    fn default() -> Self {
        Self { uses_no_data: None, no_data_values: None }
    }
}

/// Inspects a LERC2 (`v0..=v6`) or LERC1 blob without decoding pixel payloads (`Lerc::GetLercInfo`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret matches Ok(info) ==> info.n_bands >= 1 && info.blob_size <= blob@.len(),
))]
pub fn get_blob_info(blob: &[u8]) -> LercResult<BlobInfo> {
    if blob.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    if peek_header_info(blob).is_ok() {
        let info = lerc2::ranges::get_blob_info(blob, None)?;
        return Ok(BlobInfo {
            version: info.version,
            dt: info.dt,
            n_depth: info.n_depth,
            n_cols: info.n_cols,
            n_rows: info.n_rows,
            n_bands: info.n_bands,
            num_valid_pixel: info.num_valid_pixel,
            blob_size: info.blob_size,
            n_masks: info.n_masks,
            n_uses_no_data_value: info.n_uses_no_data_value,
            max_z_error: info.max_z_error,
            z_min: info.z_min,
            z_max: info.z_max,
        });
    }
    let info = lerc1::decode::get_blob_info(blob, None)?;
    Ok(BlobInfo {
        version: 0,
        dt: DataType::Float,
        n_depth: 1,
        n_cols: info.width,
        n_rows: info.height,
        n_bands: info.n_bands,
        num_valid_pixel: info.num_valid_pixel,
        blob_size: info.blob_size,
        n_masks: info.n_masks,
        n_uses_no_data_value: 0,
        max_z_error: info.max_z_error,
        z_min: info.z_min,
        z_max: info.z_max,
    })
}

/// Reads per-depth/per-band minimum and maximum bounds (`lerc_getDataRanges`), writing only
/// populated slots without reading prior output contents.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(mins)@.len() == old(mins)@.len(),
        final(maxs)@.len() == old(maxs)@.len(),
))]
pub fn get_data_ranges<S: WriteSlot<f64>>(
    blob: &[u8],
    n_depth: i32,
    n_bands: i32,
    mins: &mut [S],
    maxs: &mut [S],
) -> LercResult<()> {
    if blob.is_empty() || n_depth <= 0 || n_bands <= 0 {
        return Err(ErrCode::WrongParam);
    }
    let n_elem =
        (n_depth as usize).checked_mul(n_bands as usize).ok_or(ErrCode::DimensionsTooLarge)?;
    let (Some(min_out), Some(max_out)) = (mins.get_mut(..n_elem), maxs.get_mut(..n_elem)) else {
        return Err(ErrCode::WrongParam);
    };
    let ranges = Some(lerc1::BandRanges { mins: min_out, maxs: max_out });
    if peek_header_info(blob).is_ok() {
        let _ = lerc2::ranges::get_blob_info_with_ranges(blob, ranges)?;
    } else {
        let _ = lerc1::decode::get_blob_info_with_ranges(blob, ranges)?;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret matches Ok((n_pix, band_bytes, n_bands_u)) ==> (
            n_depth > 0 && n_cols > 0 && n_rows > 0 && n_bands > 0
            && (n_masks == 0 || n_masks == 1 || n_masks == n_bands)
            && (n_masks > 0 ==> has_mask_buf)
            && n_pix as int == (n_cols as int) * (n_rows as int)
            && band_bytes as int == (n_depth as int) * (n_rows as int) * (n_cols as int) * (elem_size as int)
            && n_bands_u == n_bands as usize
            && band_bytes as int <= crate::limits::MAX_BAND_BYTES as int
            && band_bytes as int <= isize::MAX as int
        ),
))]
fn validate_common_params(
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    n_bands: i32,
    n_masks: i32,
    has_mask_buf: bool,
    elem_size: usize,
) -> LercResult<(usize, usize, usize)> {
    if n_depth <= 0 || n_cols <= 0 || n_rows <= 0 || n_bands <= 0 {
        return Err(ErrCode::WrongParam);
    }
    if !(n_masks == 0 || n_masks == 1 || n_masks == n_bands) || (n_masks > 0 && !has_mask_buf) {
        return Err(ErrCode::WrongParam);
    }
    let Ok(num_elem_per_band) = check_dimensions(n_depth, n_cols, n_rows, elem_size) else {
        return Err(ErrCode::DimensionsTooLarge);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((n_cols as int) * (n_rows as int) == (n_rows as int) * (n_cols as int)) by (nonlinear_arith);
        assert((num_elem_per_band as int) * (elem_size as int)
            == (n_depth as int) * (n_rows as int) * (n_cols as int) * (elem_size as int)) by (nonlinear_arith)
            requires num_elem_per_band as int == (n_depth as int) * (n_rows as int) * (n_cols as int);
    }
    let n_pix = (n_cols as usize) * (n_rows as usize);
    let band_bytes = num_elem_per_band * elem_size;
    Ok((n_pix, band_bytes, n_bands as usize))
}

/// Computes exact encoded LERC2 byte size across all bands (`lerc_computeCompressedSize*`).
pub fn compute_compressed_size(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
) -> LercResult<u32> {
    encode_or_size::<[u8]>(data, params, valid_bytes, no_data, None)
}

/// Compresses raster data into LERC2 `out` (`lerc_encode*`), zero-filling unused tail bytes.
pub fn encode<O: ByteSink + ?Sized>(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
    out: &mut O,
) -> LercResult<u32> {
    if out.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    let out_len = out.len();
    encode_or_size(data, params, valid_bytes, no_data, Some((out, out_len)))
}

fn encode_or_size<O: ByteSink + ?Sized>(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
    out: Option<(&mut O, usize)>,
) -> LercResult<u32> {
    if !params.max_z_err.is_finite() || params.max_z_err < 0.0 {
        return Err(ErrCode::WrongParam);
    }
    let (n_pix, band_bytes, n_bands) = validate_common_params(
        params.n_depth,
        params.n_cols,
        params.n_rows,
        params.n_bands,
        params.n_masks,
        valid_bytes.is_some(),
        params.dt.size_bytes(),
    )?;

    let total_data_bytes = band_bytes.checked_mul(n_bands).ok_or(ErrCode::DimensionsTooLarge)?;
    if data.len() != total_data_bytes {
        return Err(ErrCode::WrongParam);
    }
    if params.n_masks > 0 {
        let need_mask_bytes =
            n_pix.checked_mul(params.n_masks as usize).ok_or(ErrCode::WrongParam)?;
        if valid_bytes.is_none_or(|m| m.len() < need_mask_bytes) {
            return Err(ErrCode::WrongParam);
        }
    }

    match out {
        Some((sink, out_len)) => {
            let written = dispatch_encode_version(
                data,
                params,
                valid_bytes,
                no_data,
                n_pix,
                band_bytes,
                Some((sink, out_len)),
            )?;
            let tail_start = written as usize;
            if tail_start < out_len {
                sink.zero_range(tail_start..out_len)?;
            }
            Ok(written)
        }
        None => dispatch_encode_version::<O>(
            data,
            params,
            valid_bytes,
            no_data,
            n_pix,
            band_bytes,
            None,
        ),
    }
}

fn dispatch_encode_version<O: ByteSink + ?Sized>(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
    n_pix: usize,
    band_bytes: usize,
    out: Option<(&mut O, usize)>,
) -> LercResult<u32> {
    let n_bands = params.n_bands as usize;
    if (0..=5).contains(&params.version) {
        if let Some(uses) = no_data.uses_no_data {
            let band_uses = uses.get(..n_bands).ok_or(ErrCode::WrongParam)?;
            if band_uses.iter().any(|&v| v != 0) {
                return Err(ErrCode::WrongParam);
            }
        }
        encode_internal_v5(data, params, valid_bytes, n_pix, band_bytes, out)
    } else {
        encode_internal_v6(data, params, valid_bytes, no_data, n_pix, band_bytes, out)
    }
}

fn encode_internal_v5<O: ByteSink + ?Sized>(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    n_pix: usize,
    band_bytes: usize,
    mut out: Option<(&mut O, usize)>,
) -> LercResult<u32> {
    let mut lerc2 = Lerc2Encoder::new();
    if params.version >= 0 {
        lerc2.set_encoder_to_old_version(params.version)?;
    }

    let n_bands = params.n_bands as usize;
    let n_depth = params.n_depth as usize;
    let mut num_bytes_needed: u64 = 0;
    let mut written: usize = 0;

    let mut data_buf: Vec<u8> = Vec::new();
    let mut mask_buf: Vec<u8> = Vec::new();
    let mut prev_mask_buf: Vec<u8> = Vec::new();
    let mut band_out: Vec<u8> = Vec::new();
    let mut prev_mask = PrevMaskRef::None;

    for i_band in 0..n_bands {
        let mut b_enc_msk = i_band == 0;
        let band_start = i_band * band_bytes;
        let arr = data.get(band_start..band_start + band_bytes).ok_or(ErrCode::Failed)?;
        let caller_mask = band_mask_slice(valid_bytes, params.n_masks, n_pix, i_band);

        let has_nan = check_for_nan(arr, params.dt, n_depth, n_pix, caller_mask)?;
        let (arr_ref, cur_mask_is_buf) = if has_nan {
            try_resize_zeroed(&mut data_buf, band_bytes)?;
            data_buf.copy_from_slice(arr);
            try_resize_zeroed(&mut mask_buf, n_pix)?;
            match caller_mask {
                Some(m) => mask_buf.copy_from_slice(m),
                None => mask_buf.fill(1),
            }
            replace_nan_values(&mut data_buf, &mut mask_buf, params.dt, n_depth, n_pix)?;
            let prev_slice = prev_mask.resolve(valid_bytes, &prev_mask_buf);
            if i_band > 0 && masks_differ(Some(mask_buf.as_slice()), prev_slice) {
                b_enc_msk = true;
            }
            (&data_buf[..], true)
        } else {
            let prev_slice = prev_mask.resolve(valid_bytes, &prev_mask_buf);
            if i_band > 0 && masks_differ(caller_mask, prev_slice) {
                b_enc_msk = true;
            }
            (arr, false)
        };

        let cur_mask = if cur_mask_is_buf { Some(mask_buf.as_slice()) } else { caller_mask };

        if b_enc_msk {
            if let Some(m) = cur_mask {
                let bit_mask =
                    BitMask::from_valid_bytes(m, params.n_cols as usize, params.n_rows as usize)?;
                lerc2.set(params.n_depth, params.n_cols, params.n_rows, Some(&bit_mask))?;
            } else {
                lerc2.set(params.n_depth, params.n_cols, params.n_rows, None)?;
            }
        }

        let n_bytes = if out.is_some() {
            lerc2.compute_num_bytes_needed_to_write_for_encode(
                arr_ref,
                params.dt,
                params.max_z_err,
                b_enc_msk,
            )?
        } else {
            lerc2.compute_num_bytes_needed_to_write(
                arr_ref,
                params.dt,
                params.max_z_err,
                b_enc_msk,
            )?
        };
        num_bytes_needed += n_bytes as u64;
        if num_bytes_needed > MAX_BLOB_BYTES {
            return Err(ErrCode::DimensionsTooLarge);
        }

        if let Some((ref mut sink, out_cap)) = out {
            let end = written.checked_add(n_bytes).ok_or(ErrCode::BufferTooSmall)?;
            if end > out_cap {
                return Err(ErrCode::BufferTooSmall);
            }
            band_out.clear();
            let encoded = lerc2.encode(arr_ref, params.dt, &mut band_out)?;
            let src_bytes =
                band_out.get(..encoded).filter(|s| s.len() == n_bytes).ok_or(ErrCode::Failed)?;
            sink.copy_from_slice_at(written, src_bytes)?;
            written = end;
        }

        if i_band + 1 < n_bands {
            if cur_mask_is_buf {
                core::mem::swap(&mut prev_mask_buf, &mut mask_buf);
                prev_mask = PrevMaskRef::Owned;
            } else {
                prev_mask = caller_mask_ref(params.n_masks, n_pix, i_band);
            }
        }
    }

    Ok(if out.is_some() { written as u32 } else { num_bytes_needed as u32 })
}

fn encode_internal_v6<O: ByteSink + ?Sized>(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
    n_pix: usize,
    band_bytes: usize,
    mut out: Option<(&mut O, usize)>,
) -> LercResult<u32> {
    let mut lerc2 = Lerc2Encoder::new();
    if params.version >= 0 && params.version != LERC2_CURRENT_VERSION {
        lerc2.set_encoder_to_old_version(params.version)?;
    }

    let n_bands = params.n_bands as usize;
    if let Some(uses) = no_data.uses_no_data {
        let band_uses = uses.get(..n_bands).ok_or(ErrCode::WrongParam)?;
        if let Some(vals) = no_data.no_data_values {
            if vals.len() < n_bands && band_uses.iter().any(|&v| v != 0) {
                return Err(ErrCode::WrongParam);
            }
        } else if band_uses.iter().any(|&v| v != 0) {
            return Err(ErrCode::WrongParam);
        }
    }

    let mut data_buf: Vec<u8> = Vec::new();
    let mut mask_buf: Vec<u8> = Vec::new();
    let mut prev_mask_buf: Vec<u8> = Vec::new();
    let mut band_out: Vec<u8> = Vec::new();
    let mut prev_mask = PrevMaskRef::None;

    let is_flt_or_dbl = matches!(params.dt, DataType::Float | DataType::Double);
    let mut b_any_mask_modified = false;
    let mut num_bytes_needed: u64 = 0;
    let mut written: usize = 0;

    for i_band in 0..n_bands {
        let mut b_enc_msk = i_band == 0;
        let band_start = i_band * band_bytes;
        let arr_orig = data.get(band_start..band_start + band_bytes).ok_or(ErrCode::Failed)?;
        let caller_mask = band_mask_slice(valid_bytes, params.n_masks, n_pix, i_band);

        let mut max_z_err_l = params.max_z_err;
        let b_pass_no_data =
            no_data.uses_no_data.and_then(|s| s.get(i_band)).is_some_and(|&v| v > 0);
        let no_data_orig = if b_pass_no_data {
            *no_data.no_data_values.and_then(|s| s.get(i_band)).ok_or(ErrCode::WrongParam)?
        } else {
            0.0
        };
        let mut no_data_l = no_data_orig;
        let mut b_is_flt_dbl_all_int = false;
        let mut b_modified_mask = false;
        let mut b_need_no_data = false;
        let mut min_val = 1.0_f64;
        let mut max_val = -1.0_f64;
        lerc2.clear_min_max();

        let (arr_ref, cur_mask_is_buf) = if is_flt_or_dbl && !b_pass_no_data {
            if let Some(res) = scan_float_no_nan(
                arr_orig,
                caller_mask,
                params.dt,
                params.n_depth as usize,
                n_pix,
                &mut max_z_err_l,
            )? {
                b_is_flt_dbl_all_int = res.is_all_int;
                min_val = res.min_val;
                max_val = res.max_val;
                (arr_orig, false)
            } else {
                data_buf.clear();
                data_buf.try_reserve(band_bytes).map_err(|_| ErrCode::Failed)?;
                data_buf.extend_from_slice(arr_orig);
                mask_buf.clear();
                mask_buf.try_reserve(n_pix).map_err(|_| ErrCode::Failed)?;
                match caller_mask {
                    Some(m) => mask_buf.extend_from_slice(m),
                    None => mask_buf.resize(n_pix, 1),
                }
                let res = filter_no_data_and_nan(
                    &mut data_buf,
                    &mut mask_buf,
                    params.dt,
                    params.n_depth as usize,
                    params.n_cols as usize,
                    params.n_rows as usize,
                    &mut max_z_err_l,
                    false,
                    &mut no_data_l,
                )?;
                b_modified_mask = res.modified_mask;
                b_need_no_data = res.need_no_data;
                b_is_flt_dbl_all_int = res.is_all_int;
                min_val = res.min_val;
                max_val = res.max_val;
                (&data_buf[..], true)
            }
        } else if is_flt_or_dbl || b_pass_no_data {
            data_buf.clear();
            data_buf.try_reserve(band_bytes).map_err(|_| ErrCode::Failed)?;
            data_buf.extend_from_slice(arr_orig);
            mask_buf.clear();
            mask_buf.try_reserve(n_pix).map_err(|_| ErrCode::Failed)?;
            match caller_mask {
                Some(m) => mask_buf.extend_from_slice(m),
                None => mask_buf.resize(n_pix, 1),
            }
            if is_flt_or_dbl {
                let res = filter_no_data_and_nan(
                    &mut data_buf,
                    &mut mask_buf,
                    params.dt,
                    params.n_depth as usize,
                    params.n_cols as usize,
                    params.n_rows as usize,
                    &mut max_z_err_l,
                    b_pass_no_data,
                    &mut no_data_l,
                )?;
                b_modified_mask = res.modified_mask;
                b_need_no_data = res.need_no_data;
                b_is_flt_dbl_all_int = res.is_all_int;
                min_val = res.min_val;
                max_val = res.max_val;
            } else {
                let res = filter_no_data_int(
                    &mut data_buf,
                    &mut mask_buf,
                    params.dt,
                    params.n_depth as usize,
                    &mut max_z_err_l,
                    &mut no_data_l,
                )?;
                b_modified_mask = res.modified_mask;
                b_need_no_data = res.need_no_data;
                min_val = res.min_val;
                max_val = res.max_val;
            }
            (&data_buf[..], true)
        } else {
            (arr_orig, false)
        };

        let cur_mask = if cur_mask_is_buf { Some(mask_buf.as_slice()) } else { caller_mask };

        if b_modified_mask {
            b_any_mask_modified = true;
        }

        let b_compare_masks = params.n_masks > 1 || b_any_mask_modified;
        if b_compare_masks && i_band > 0 {
            let prev_slice = prev_mask.resolve(valid_bytes, &prev_mask_buf);
            if masks_differ(cur_mask, prev_slice) {
                b_enc_msk = true;
            }
        }

        if b_enc_msk {
            if let Some(m) = cur_mask
                && m.contains(&0)
            {
                let bit_mask =
                    BitMask::from_valid_bytes(m, params.n_cols as usize, params.n_rows as usize)?;
                lerc2.set(params.n_depth, params.n_cols, params.n_rows, Some(&bit_mask))?;
            } else {
                lerc2.set(params.n_depth, params.n_cols, params.n_rows, None)?;
            }
        }

        lerc2.set_no_data_values(b_need_no_data, no_data_l, no_data_orig)?;
        lerc2.set_num_blobs_more_to_come((n_bands - 1 - i_band) as i32)?;
        lerc2.set_is_all_int(b_is_flt_dbl_all_int)?;

        if params.n_depth == 1 && max_val >= min_val {
            lerc2.set_min_max(1, min_val, max_val)?;
        }

        let n_bytes = if out.is_some() {
            lerc2.compute_num_bytes_needed_to_write_for_encode(
                arr_ref,
                params.dt,
                max_z_err_l,
                b_enc_msk,
            )?
        } else {
            lerc2.compute_num_bytes_needed_to_write(arr_ref, params.dt, max_z_err_l, b_enc_msk)?
        };
        num_bytes_needed += n_bytes as u64;
        if num_bytes_needed > MAX_BLOB_BYTES {
            return Err(ErrCode::DimensionsTooLarge);
        }

        if let Some((ref mut sink, out_cap)) = out {
            let end = written.checked_add(n_bytes).ok_or(ErrCode::BufferTooSmall)?;
            if end > out_cap {
                return Err(ErrCode::BufferTooSmall);
            }
            band_out.clear();
            let encoded = lerc2.encode(arr_ref, params.dt, &mut band_out)?;
            let src_bytes =
                band_out.get(..encoded).filter(|s| s.len() == n_bytes).ok_or(ErrCode::Failed)?;
            sink.copy_from_slice_at(written, src_bytes)?;
            written = end;
        }

        if n_bands > 1 && i_band + 1 < n_bands {
            if cur_mask_is_buf {
                core::mem::swap(&mut prev_mask_buf, &mut mask_buf);
                prev_mask = PrevMaskRef::Owned;
            } else {
                prev_mask = caller_mask_ref(params.n_masks, n_pix, i_band);
            }
        }
    }

    Ok(if out.is_some() { written as u32 } else { num_bytes_needed as u32 })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone)]
enum PrevMaskRef {
    None,
    CallerRange(usize, usize),
    Owned,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PrevMaskRef {
    fn resolve<'a>(&self, valid_bytes: Option<&'a [u8]>, owned: &'a [u8]) -> Option<&'a [u8]> {
        match *self {
            Self::None => None,
            Self::CallerRange(start, end) => match valid_bytes {
                Some(s) => s.get(start..end),
                None => None,
            },
            Self::Owned => Some(owned),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        n_masks <= 1 || (i_band as int) * (n_pix as int) + (n_pix as int) <= usize::MAX as int,
))]
fn caller_mask_ref(n_masks: i32, n_pix: usize, i_band: usize) -> PrevMaskRef {
    if n_masks <= 0 {
        PrevMaskRef::None
    } else {
        let start = if n_masks > 1 { i_band * n_pix } else { 0 };
        PrevMaskRef::CallerRange(start, start + n_pix)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn band_mask_slice(
    valid_bytes: Option<&[u8]>,
    n_masks: i32,
    n_pix: usize,
    i_band: usize,
) -> Option<&[u8]> {
    let masks = match valid_bytes {
        Some(m) if n_masks > 0 => m,
        _ => return None,
    };
    let start = if n_masks > 1 { i_band.checked_mul(n_pix)? } else { 0 };
    let end = start.checked_add(n_pix)?;
    masks.get(start..end)
}

fn check_for_nan(
    arr: &[u8],
    dt: DataType,
    n_depth: usize,
    n_pix: usize,
    mask: Option<&[u8]>,
) -> LercResult<bool> {
    match dt {
        DataType::Float => {
            check_for_nan_chunks::<4>(arr, n_depth, n_pix, mask, |c| f32::from_le_bytes(c).is_nan())
        }
        DataType::Double => {
            check_for_nan_chunks::<8>(arr, n_depth, n_pix, mask, |c| f64::from_le_bytes(c).is_nan())
        }
        _ => Ok(false),
    }
}

fn check_for_nan_chunks<const N: usize>(
    arr: &[u8],
    n_depth: usize,
    n_pix: usize,
    mask: Option<&[u8]>,
    is_nan: impl Fn([u8; N]) -> bool,
) -> LercResult<bool> {
    let (chunks, _) = arr.as_chunks::<N>();
    if chunks.len() != n_depth * n_pix {
        return Err(ErrCode::Failed);
    }
    match mask {
        None => Ok(chunks.iter().any(|&c| is_nan(c))),
        Some(m) => {
            if m.len() != n_pix {
                return Err(ErrCode::Failed);
            }
            for (px, &valid) in chunks.chunks_exact(n_depth).zip(m.iter()) {
                if valid != 0 && px.iter().any(|&c| is_nan(c)) {
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }
}

fn replace_nan_values(
    arr: &mut [u8],
    mask: &mut [u8],
    dt: DataType,
    n_depth: usize,
    n_pix: usize,
) -> LercResult<()> {
    match dt {
        DataType::Float => replace_nan_chunks::<4>(
            arr,
            mask,
            n_depth,
            n_pix,
            |c| f32::from_le_bytes(c).is_nan(),
            (-f32::MAX).to_le_bytes(),
        ),
        DataType::Double => replace_nan_chunks::<8>(
            arr,
            mask,
            n_depth,
            n_pix,
            |c| f64::from_le_bytes(c).is_nan(),
            (-f64::MAX).to_le_bytes(),
        ),
        _ => Err(ErrCode::Failed),
    }
}

fn replace_nan_chunks<const N: usize>(
    arr: &mut [u8],
    mask: &mut [u8],
    n_depth: usize,
    n_pix: usize,
    is_nan: impl Fn([u8; N]) -> bool,
    fill_bytes: [u8; N],
) -> LercResult<()> {
    let (chunks, _) = arr.as_chunks_mut::<N>();
    if chunks.len() != n_depth * n_pix || mask.len() != n_pix {
        return Err(ErrCode::Failed);
    }
    for (px, valid) in chunks.chunks_exact_mut(n_depth).zip(mask.iter_mut()) {
        if *valid != 0 {
            let mut cnt_nan = 0usize;
            for slot in px.iter_mut() {
                if is_nan(*slot) {
                    cnt_nan += 1;
                    *slot = fill_bytes;
                }
            }
            if cnt_nan == n_depth {
                *valid = 0;
            }
        }
    }
    Ok(())
}

struct FilterResult {
    modified_mask: bool,
    need_no_data: bool,
    is_all_int: bool,
    min_val: f64,
    max_val: f64,
}

trait IntFilterScalar: Copy + PartialEq + PartialOrd + 'static {
    const MIN_F64: f64;
    const MAX_F64: f64;
    fn read_slice_elem(bytes: &[u8]) -> LercResult<Self>;
    fn write_slice_elem(self, bytes: &mut [u8]) -> LercResult<()>;
    fn to_f64(self) -> f64;
    fn from_f64_trunc(v: f64) -> Self;
}

macro_rules! impl_int_filter {
    ($ty:ty, $n:expr, $min:expr, $max:expr) => {
        impl IntFilterScalar for $ty {
            const MIN_F64: f64 = $min;
            const MAX_F64: f64 = $max;

            #[inline]
            fn read_slice_elem(bytes: &[u8]) -> LercResult<Self> {
                Ok(Self::from_le_bytes(*bytes.first_chunk::<$n>().ok_or(ErrCode::Failed)?))
            }

            #[inline]
            fn write_slice_elem(self, bytes: &mut [u8]) -> LercResult<()> {
                *bytes.first_chunk_mut::<$n>().ok_or(ErrCode::Failed)? = self.to_le_bytes();
                Ok(())
            }

            #[inline]
            fn to_f64(self) -> f64 {
                self as f64
            }

            #[inline]
            fn from_f64_trunc(v: f64) -> Self {
                v as Self
            }
        }
    };
}

// Signed `i8` fixes the C++ `-funsigned-char` (`0..=255`) bug on `DT_Char` (`spec/lerc_format_spec.md` §1.2).
impl_int_filter!(i8, 1, -128.0, 127.0);
impl_int_filter!(u8, 1, 0.0, 255.0);
impl_int_filter!(i16, 2, i16::MIN as f64, i16::MAX as f64);
impl_int_filter!(u16, 2, 0.0, u16::MAX as f64);
impl_int_filter!(i32, 4, i32::MIN as f64, i32::MAX as f64);
impl_int_filter!(u32, 4, 0.0, u32::MAX as f64);

fn filter_no_data_int(
    data_buf: &mut [u8],
    mask_buf: &mut [u8],
    dt: DataType,
    n_depth: usize,
    max_z_error: &mut f64,
    no_data_value: &mut f64,
) -> LercResult<FilterResult> {
    match dt {
        DataType::Char => {
            filter_no_data_int_typed::<i8>(data_buf, mask_buf, n_depth, max_z_error, no_data_value)
        }
        DataType::UChar => {
            filter_no_data_int_typed::<u8>(data_buf, mask_buf, n_depth, max_z_error, no_data_value)
        }
        DataType::Short => {
            filter_no_data_int_typed::<i16>(data_buf, mask_buf, n_depth, max_z_error, no_data_value)
        }
        DataType::UShort => {
            filter_no_data_int_typed::<u16>(data_buf, mask_buf, n_depth, max_z_error, no_data_value)
        }
        DataType::Int => {
            filter_no_data_int_typed::<i32>(data_buf, mask_buf, n_depth, max_z_error, no_data_value)
        }
        DataType::UInt => {
            filter_no_data_int_typed::<u32>(data_buf, mask_buf, n_depth, max_z_error, no_data_value)
        }
        _ => Err(ErrCode::Failed),
    }
}

fn filter_no_data_int_typed<T: IntFilterScalar>(
    data_buf: &mut [u8],
    mask_buf: &mut [u8],
    n_depth: usize,
    max_z_error: &mut f64,
    no_data_value: &mut f64,
) -> LercResult<FilterResult> {
    if !(*no_data_value >= T::MIN_F64 && *no_data_value <= T::MAX_F64) {
        return Err(ErrCode::WrongParam);
    }
    let elem_sz = core::mem::size_of::<T>();
    let orig_no_data = T::from_f64_trunc(*no_data_value);
    let orig_nd_f64 = orig_no_data.to_f64();

    let mut min_val = f64::MAX;
    let mut max_val = -f64::MAX;
    let mut modified_mask = false;
    let mut need_no_data = false;

    for k in 0..mask_buf.len() {
        if mask_buf.get(k).copied().unwrap_or(0) == 0 {
            continue;
        }
        let mut cnt_invalid = 0usize;
        for m in 0..n_depth {
            let idx = (k * n_depth + m) * elem_sz;
            let z = T::read_slice_elem(data_buf.get(idx..).ok_or(ErrCode::Failed)?)?;
            if z == orig_no_data {
                cnt_invalid += 1;
            } else {
                let zf = z.to_f64();
                if zf < min_val {
                    min_val = zf;
                }
                if zf > max_val {
                    max_val = zf;
                }
            }
        }
        if cnt_invalid == n_depth {
            *mask_buf.get_mut(k).ok_or(ErrCode::Failed)? = 0;
            modified_mask = true;
        } else if cnt_invalid > 0 {
            need_no_data = true;
        }
    }

    if min_val == f64::MAX && max_val == -f64::MAX {
        *max_z_error = 0.5;
        return Ok(FilterResult {
            modified_mask,
            need_no_data,
            is_all_int: false,
            min_val: 0.0,
            max_val: 0.0,
        });
    }

    let mut max_z_err_l = c_max_f64(0.5, floor_f64(*max_z_error));
    let dist = floor_f64(max_z_err_l);

    if orig_nd_f64 >= min_val - dist && orig_nd_f64 <= max_val + dist {
        *max_z_error = 0.5;
        return Ok(FilterResult {
            modified_mask,
            need_no_data,
            is_all_int: false,
            min_val,
            max_val,
        });
    }

    if need_no_data {
        let min_dist = floor_f64(max_z_err_l) + 1.0;
        let mut new_no_data = orig_no_data;
        let remap_val = min_val - min_dist;
        if remap_val >= T::MIN_F64 {
            new_no_data = T::from_f64_trunc(remap_val);
        } else {
            max_z_err_l = 0.5;
            let lossless_lo = min_val - 1.0;
            if lossless_lo >= T::MIN_F64 {
                new_no_data = T::from_f64_trunc(lossless_lo);
            } else {
                let lossless_hi = max_val + 1.0;
                if lossless_hi <= T::MAX_F64 && lossless_hi < orig_nd_f64 {
                    new_no_data = T::from_f64_trunc(lossless_hi);
                }
            }
        }

        if new_no_data != orig_no_data {
            for (k, &mask_b) in mask_buf.iter().enumerate() {
                if mask_b != 0 {
                    for m in 0..n_depth {
                        let idx = (k * n_depth + m) * elem_sz;
                        let slice = data_buf.get_mut(idx..).ok_or(ErrCode::Failed)?;
                        if T::read_slice_elem(slice)? == orig_no_data {
                            new_no_data.write_slice_elem(slice)?;
                        }
                    }
                }
            }
            *no_data_value = new_no_data.to_f64();
        }
    }

    if *max_z_error != max_z_err_l {
        *max_z_error = max_z_err_l;
    }

    Ok(FilterResult { modified_mask, need_no_data, is_all_int: false, min_val, max_val })
}

trait FloatFilterScalar<const N: usize>: Copy + PartialEq + PartialOrd + 'static {
    const CHECK_ND_BOUNDS: bool;
    const MAX_ABS_F64: f64;
    const LOW_INT_LIMIT: f64;
    const HIGH_INT_LIMIT: f64;
    fn read_chunk(bytes: &[u8; N]) -> Self;
    fn write_chunk(self, bytes: &mut [u8; N]);
    fn to_f64(self) -> f64;
    fn from_f64(v: f64) -> Self;
    fn is_int(self) -> bool;
    fn is_nan_scalar(self) -> bool;
}

impl FloatFilterScalar<4> for f32 {
    const CHECK_ND_BOUNDS: bool = true;
    const MAX_ABS_F64: f64 = f32::MAX as f64;
    const LOW_INT_LIMIT: f64 = -((1_i64 << 23) as f64);
    const HIGH_INT_LIMIT: f64 = (1_i64 << 23) as f64;

    #[inline]
    fn read_chunk(bytes: &[u8; 4]) -> Self {
        Self::from_le_bytes(*bytes)
    }

    #[inline]
    fn write_chunk(self, bytes: &mut [u8; 4]) {
        *bytes = self.to_le_bytes();
    }

    #[inline]
    fn to_f64(self) -> f64 {
        f64::from(self)
    }

    #[inline]
    fn from_f64(v: f64) -> Self {
        v as Self
    }

    #[inline]
    fn is_int(self) -> bool {
        self == (floor_f64(f64::from(self) + 0.5) as Self)
    }

    #[inline]
    fn is_nan_scalar(self) -> bool {
        self.is_nan()
    }
}

impl FloatFilterScalar<8> for f64 {
    const CHECK_ND_BOUNDS: bool = false;
    const MAX_ABS_F64: f64 = f64::MAX;
    const LOW_INT_LIMIT: f64 = -((1_i64 << 53) as f64);
    const HIGH_INT_LIMIT: f64 = (1_i64 << 53) as f64;

    #[inline]
    fn read_chunk(bytes: &[u8; 8]) -> Self {
        Self::from_le_bytes(*bytes)
    }

    #[inline]
    fn write_chunk(self, bytes: &mut [u8; 8]) {
        *bytes = self.to_le_bytes();
    }

    #[inline]
    fn to_f64(self) -> f64 {
        self
    }

    #[inline]
    fn from_f64(v: f64) -> Self {
        v
    }

    #[inline]
    fn is_int(self) -> bool {
        // Preserves C++ `Lerc.h:271` exact semantics (odd values in [2^52, 2^53) return false).
        self == floor_f64(self + 0.5)
    }

    #[inline]
    fn is_nan_scalar(self) -> bool {
        self.is_nan()
    }
}

fn scan_float_no_nan(
    arr: &[u8],
    mask: Option<&[u8]>,
    dt: DataType,
    n_depth: usize,
    n_pix: usize,
    max_z_error: &mut f64,
) -> LercResult<Option<FilterResult>> {
    match dt {
        DataType::Float => {
            scan_float_no_nan_typed::<f32, 4>(arr, mask, n_depth, n_pix, max_z_error)
        }
        DataType::Double => {
            scan_float_no_nan_typed::<f64, 8>(arr, mask, n_depth, n_pix, max_z_error)
        }
        _ => Err(ErrCode::Failed),
    }
}

fn scan_float_no_nan_typed<T: FloatFilterScalar<N>, const N: usize>(
    arr: &[u8],
    mask: Option<&[u8]>,
    n_depth: usize,
    n_pix: usize,
    max_z_error: &mut f64,
) -> LercResult<Option<FilterResult>> {
    let (chunks, rem) = arr.as_chunks::<N>();
    if !rem.is_empty() || chunks.len() != n_depth * n_pix {
        return Err(ErrCode::Failed);
    }
    let mut b_all_int = true;
    let mut min_val = f64::MAX;
    let mut max_val = -f64::MAX;

    match mask {
        None => {
            for c in chunks {
                let z_val = T::read_chunk(c);
                let zf = z_val.to_f64();
                if zf.is_nan() {
                    return Ok(None);
                }
                if zf < min_val {
                    min_val = zf;
                }
                if zf > max_val {
                    max_val = zf;
                }
                if b_all_int && !z_val.is_int() {
                    b_all_int = false;
                }
            }
        }
        Some(m) => {
            if m.len() != n_pix {
                return Err(ErrCode::Failed);
            }
            for (px, &valid) in chunks.chunks_exact(n_depth).zip(m.iter()) {
                if valid == 0 {
                    continue;
                }
                for c in px {
                    let z_val = T::read_chunk(c);
                    let zf = z_val.to_f64();
                    if zf.is_nan() {
                        return Ok(None);
                    }
                    if zf < min_val {
                        min_val = zf;
                    }
                    if zf > max_val {
                        max_val = zf;
                    }
                    if b_all_int && !z_val.is_int() {
                        b_all_int = false;
                    }
                }
            }
        }
    }

    if min_val == f64::MAX && max_val == -f64::MAX {
        *max_z_error = 0.0;
        return Ok(Some(FilterResult {
            modified_mask: false,
            need_no_data: false,
            is_all_int: false,
            min_val: 0.0,
            max_val: 0.0,
        }));
    }

    if b_all_int {
        b_all_int = min_val >= T::LOW_INT_LIMIT
            && min_val <= T::HIGH_INT_LIMIT
            && max_val >= T::LOW_INT_LIMIT
            && max_val <= T::HIGH_INT_LIMIT;
        if b_all_int {
            *max_z_error = c_max_f64(0.5, floor_f64(*max_z_error));
        }
    }

    Ok(Some(FilterResult {
        modified_mask: false,
        need_no_data: false,
        is_all_int: b_all_int,
        min_val,
        max_val,
    }))
}

#[allow(clippy::too_many_arguments)]
fn filter_no_data_and_nan(
    data_buf: &mut [u8],
    mask_buf: &mut [u8],
    dt: DataType,
    n_depth: usize,
    _n_cols: usize,
    _n_rows: usize,
    max_z_error: &mut f64,
    b_pass_no_data: bool,
    no_data_value: &mut f64,
) -> LercResult<FilterResult> {
    if dt == DataType::Float {
        filter_no_data_and_nan_typed::<f32, 4>(
            data_buf,
            mask_buf,
            n_depth,
            max_z_error,
            b_pass_no_data,
            no_data_value,
        )
    } else {
        filter_no_data_and_nan_typed::<f64, 8>(
            data_buf,
            mask_buf,
            n_depth,
            max_z_error,
            b_pass_no_data,
            no_data_value,
        )
    }
}

struct FilterPassState {
    modified_mask: bool,
    b_has_no_data_values_left: bool,
    b_all_int: bool,
    b_has_nan: bool,
    min_val: f64,
    max_val: f64,
}

#[inline(always)]
fn filter_one_pixel<T: FloatFilterScalar<N>, const N: usize>(
    px: &mut [[u8; N]],
    mask_slot: &mut u8,
    n_depth: usize,
    b_pass_no_data: bool,
    orig_no_data: T,
    state: &mut FilterPassState,
) {
    if *mask_slot == 0 {
        return;
    }
    let mut cnt_invalid = 0usize;
    for chunk in px.iter_mut() {
        let z_val = T::read_chunk(chunk);
        if z_val.is_nan_scalar() {
            state.b_has_nan = true;
            cnt_invalid += 1;
            if b_pass_no_data && n_depth > 1 {
                orig_no_data.write_chunk(chunk);
            } else if n_depth == 1 {
                T::from_f64(0.0).write_chunk(chunk);
            }
        } else if b_pass_no_data && z_val == orig_no_data {
            cnt_invalid += 1;
        } else {
            let zf = z_val.to_f64();
            if zf < state.min_val {
                state.min_val = zf;
            }
            if zf > state.max_val {
                state.max_val = zf;
            }
            if state.b_all_int && !z_val.is_int() {
                state.b_all_int = false;
            }
        }
    }
    if cnt_invalid == n_depth {
        *mask_slot = 0;
        state.modified_mask = true;
    } else if cnt_invalid > 0 {
        state.b_has_no_data_values_left = true;
    }
}

fn filter_no_data_and_nan_typed<T: FloatFilterScalar<N>, const N: usize>(
    data_buf: &mut [u8],
    mask_buf: &mut [u8],
    n_depth: usize,
    max_z_error: &mut f64,
    b_pass_no_data: bool,
    no_data_value: &mut f64,
) -> LercResult<FilterResult> {
    if b_pass_no_data
        && (no_data_value.is_nan()
            || (T::CHECK_ND_BOUNDS
                && (*no_data_value < -T::MAX_ABS_F64 || *no_data_value > T::MAX_ABS_F64)))
    {
        return Err(ErrCode::WrongParam);
    }
    let orig_no_data =
        if b_pass_no_data { T::from_f64(*no_data_value) } else { T::from_f64(-T::MAX_ABS_F64) };
    let orig_nd_f64 = orig_no_data.to_f64();

    let (chunks, rem) = data_buf.as_chunks_mut::<N>();
    if !rem.is_empty() || chunks.len() != mask_buf.len().saturating_mul(n_depth) {
        return Err(ErrCode::Failed);
    }

    let mut state = FilterPassState {
        modified_mask: false,
        b_has_no_data_values_left: false,
        b_all_int: true,
        b_has_nan: false,
        min_val: f64::MAX,
        max_val: -f64::MAX,
    };

    if n_depth == 1 {
        for (chunk, mask_slot) in chunks.iter_mut().zip(mask_buf.iter_mut()) {
            filter_one_pixel::<T, N>(
                core::slice::from_mut(chunk),
                mask_slot,
                1,
                b_pass_no_data,
                orig_no_data,
                &mut state,
            );
        }
    } else if n_depth == 4 {
        let (pix4, _) = chunks.as_chunks_mut::<4>();
        for (px, mask_slot) in pix4.iter_mut().zip(mask_buf.iter_mut()) {
            filter_one_pixel::<T, N>(px, mask_slot, 4, b_pass_no_data, orig_no_data, &mut state);
        }
    } else {
        for (px, mask_slot) in chunks.chunks_exact_mut(n_depth).zip(mask_buf.iter_mut()) {
            filter_one_pixel::<T, N>(
                px,
                mask_slot,
                n_depth,
                b_pass_no_data,
                orig_no_data,
                &mut state,
            );
        }
    }

    let modified_mask = state.modified_mask;
    let b_has_no_data_values_left = state.b_has_no_data_values_left;
    let mut b_all_int = state.b_all_int;
    let b_has_nan = state.b_has_nan;
    let min_val = state.min_val;
    let max_val = state.max_val;

    if min_val == f64::MAX && max_val == -f64::MAX {
        *max_z_error = 0.0;
        return Ok(FilterResult {
            modified_mask,
            need_no_data: b_has_no_data_values_left,
            is_all_int: false,
            min_val: 0.0,
            max_val: 0.0,
        });
    }

    if b_has_nan && n_depth > 1 && b_has_no_data_values_left && !b_pass_no_data {
        return Err(ErrCode::NaN);
    }

    let mut max_z_err_l = *max_z_error;
    if b_all_int {
        b_all_int &= min_val >= T::LOW_INT_LIMIT
            && min_val <= T::HIGH_INT_LIMIT
            && max_val >= T::LOW_INT_LIMIT
            && max_val <= T::HIGH_INT_LIMIT;
        if b_has_no_data_values_left {
            b_all_int &= orig_no_data.is_int()
                && orig_nd_f64 >= T::LOW_INT_LIMIT
                && orig_nd_f64 <= T::HIGH_INT_LIMIT;
        }
        if b_all_int {
            max_z_err_l = c_max_f64(0.5, floor_f64(*max_z_error));
        }
    }

    if max_z_err_l == 0.0 {
        return Ok(FilterResult {
            modified_mask,
            need_no_data: b_has_no_data_values_left,
            is_all_int: b_all_int,
            min_val,
            max_val,
        });
    }

    if b_pass_no_data {
        let dist = if b_all_int { floor_f64(max_z_err_l) } else { 2.0 * max_z_err_l };
        if orig_nd_f64 >= min_val - dist && orig_nd_f64 <= max_val + dist {
            *max_z_error = if b_all_int { 0.5 } else { 0.0 };
            return Ok(FilterResult {
                modified_mask,
                need_no_data: b_has_no_data_values_left,
                is_all_int: b_all_int,
                min_val,
                max_val,
            });
        }
    }

    if b_has_no_data_values_left {
        if let Some(remap_val) =
            find_new_no_data_below_valid_min::<T, N>(min_val, max_z_err_l, b_all_int)
        {
            if remap_val != orig_no_data {
                let (chunks, _) = data_buf.as_chunks_mut::<N>();
                for (px, &mask_b) in chunks.chunks_exact_mut(n_depth).zip(mask_buf.iter()) {
                    if mask_b != 0 {
                        for chunk in px.iter_mut() {
                            if T::read_chunk(chunk) == orig_no_data {
                                remap_val.write_chunk(chunk);
                            }
                        }
                    }
                }
                *no_data_value = remap_val.to_f64();
            }
        } else if orig_nd_f64 >= min_val {
            max_z_err_l = if b_all_int { 0.5 } else { 0.0 };
        }
    }

    if *max_z_error != max_z_err_l {
        *max_z_error = max_z_err_l;
    }

    Ok(FilterResult {
        modified_mask,
        need_no_data: b_has_no_data_values_left,
        is_all_int: b_all_int,
        min_val,
        max_val,
    })
}

fn find_new_no_data_below_valid_min<T: FloatFilterScalar<N>, const N: usize>(
    min_val: f64,
    max_z_err: f64,
    b_all_int: bool,
) -> Option<T> {
    let cutoff = T::from_f64(min_val - 2.0 * max_z_err);
    let mut cands: [T; 11] = [T::from_f64(0.0); 11];
    let n_cands = if b_all_int {
        let large = if min_val > 0.0 { floor_f64(min_val / 2.0) } else { min_val * 2.0 };
        let raw = [
            min_val - 4.0 * max_z_err,
            min_val - 1.0,
            min_val - 10.0,
            min_val - 100.0,
            min_val - 1000.0,
            min_val - 10000.0,
            large,
        ];
        for (slot, val) in cands.iter_mut().zip(raw) {
            *slot = T::from_f64(val);
        }
        7
    } else {
        let large = if min_val > 0.0 { min_val / 2.0 } else { min_val * 2.0 };
        let raw = [
            min_val - 4.0 * max_z_err,
            min_val - 0.0001,
            min_val - 0.001,
            min_val - 0.01,
            min_val - 0.1,
            min_val - 1.0,
            min_val - 10.0,
            min_val - 100.0,
            min_val - 1000.0,
            min_val - 10000.0,
            large,
        ];
        for (slot, val) in cands.iter_mut().zip(raw) {
            *slot = T::from_f64(val);
        }
        11
    };

    let active = cands.get_mut(..n_cands)?;
    active.sort_by(|a, b| b.to_f64().total_cmp(&a.to_f64()));

    if b_all_int {
        let low = T::from_f64(T::LOW_INT_LIMIT);
        active.iter().copied().find(|&c| c > low && c < cutoff && c.is_int())
    } else {
        let low = T::from_f64(-T::MAX_ABS_F64);
        active.iter().copied().find(|&c| c > low && c < cutoff)
    }
}

/// Decodes a LERC2 or LERC1 blob into `dst` and optional `valid_bytes` / 4D `no_data` outputs
/// (`lerc_decode`, `lerc_decode_4D`).
#[allow(clippy::too_many_arguments)]
pub fn decode<O: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    blob: &[u8],
    n_masks: i32,
    valid_bytes: Option<&mut O>,
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    n_bands: i32,
    dt: DataType,
    dst: &mut O,
    no_data: NoDataOut<'_, U, F>,
) -> LercResult<()> {
    if blob.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    let (n_pix, band_bytes, n_bands_usize) = validate_common_params(
        n_depth,
        n_cols,
        n_rows,
        n_bands,
        n_masks,
        valid_bytes.is_some(),
        dt.size_bytes(),
    )?;
    let total_dst_bytes =
        band_bytes.checked_mul(n_bands_usize).ok_or(ErrCode::DimensionsTooLarge)?;
    if dst.len() < total_dst_bytes {
        return Err(ErrCode::WrongParam);
    }
    if n_masks > 0 {
        let need_mask_bytes = n_pix.checked_mul(n_masks as usize).ok_or(ErrCode::WrongParam)?;
        if valid_bytes.as_deref().is_none_or(|m| m.len() < need_mask_bytes) {
            return Err(ErrCode::WrongParam);
        }
    }

    if let Ok((hd0, _)) = peek_header_info(blob)
        && hd0.version >= 1
    {
        let info = lerc2::ranges::get_blob_info(blob, None)?;
        decode_lerc2_with_info(
            blob,
            &info,
            n_masks,
            valid_bytes,
            n_depth,
            n_cols,
            n_rows,
            n_bands,
            n_pix,
            band_bytes,
            dt,
            dst,
            no_data,
        )
    } else {
        lerc1::decode::decode_bands(
            blob,
            n_cols,
            n_rows,
            n_bands,
            n_masks,
            dt,
            dst.as_write_bytes_mut(),
            valid_bytes.map(ByteSink::as_write_bytes_mut),
        )
    }
}

/// Decodes a validated LERC2 (`version >= 1`) blob using pre-scanned [`lerc2::ranges::Lerc2BlobInfo`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn decode_lerc2_with_info<O: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    blob: &[u8],
    info: &lerc2::ranges::Lerc2BlobInfo,
    n_masks: i32,
    mut valid_bytes: Option<&mut O>,
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    n_bands: i32,
    n_pix: usize,
    band_bytes: usize,
    dt: DataType,
    dst: &mut O,
    mut no_data: NoDataOut<'_, U, F>,
) -> LercResult<()> {
    if n_masks < info.n_masks || n_bands > info.n_bands {
        return Err(ErrCode::WrongParam);
    }

    let n_bands_usize = n_bands as usize;
    let has_4d_nodata = info.n_uses_no_data_value > 0 && n_depth > 1;
    if has_4d_nodata {
        let missing_uses =
            no_data.uses_no_data.as_deref().is_none_or(|uses| uses.len() < n_bands_usize);
        let missing_vals =
            no_data.no_data_values.as_deref().is_none_or(|vals| vals.len() < n_bands_usize);
        if missing_uses || missing_vals {
            return Err(ErrCode::HasNoData);
        }
    }
    if info.n_depth != n_depth || info.n_cols != n_cols || info.n_rows != n_rows {
        return Err(ErrCode::Failed);
    }
    if info.dt != dt {
        return Err(ErrCode::WrongParam);
    }
    if has_4d_nodata {
        prepare_4d_nodata_out(&mut no_data, n_bands_usize)?;
    }

    let mut reader = ByteReader::new(blob);
    let mut decoder = Lerc2Decoder::new();
    let n_masks_usize = n_masks as usize;

    for i_band in 0..n_bands_usize {
        // Validate each band header before `with_zeroed_range` zeroes caller `dst` bytes.
        check_next_lerc2_band_header(&reader, n_depth, n_cols, n_rows, dt)?;

        let band_start = i_band * band_bytes;
        let band_range = band_start..band_start + band_bytes;
        dst.with_zeroed_range(band_range, |band_dst| {
            decode_one_lerc2_band(
                &mut reader,
                &mut decoder,
                n_pix,
                n_masks_usize,
                i_band,
                dt,
                band_dst,
                valid_bytes.as_deref_mut(),
                has_4d_nodata,
                &mut no_data,
            )
        })?;
    }
    Ok(())
}

/// Decodes a LERC1 or LERC2 blob directly into caller `f64` bytes (`lerc_decodeToDouble*`).
#[allow(clippy::too_many_arguments)]
pub fn decode_to_double<O: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    blob: &[u8],
    n_masks: i32,
    valid_bytes: Option<&mut O>,
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    n_bands: i32,
    dst: &mut O,
    no_data: NoDataOut<'_, U, F>,
) -> LercResult<()> {
    if blob.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    let info = get_blob_info(blob)?;
    decode_to_double_with_info(
        blob,
        &info,
        n_masks,
        valid_bytes,
        n_depth,
        n_cols,
        n_rows,
        n_bands,
        dst,
        no_data,
    )
}

/// Same as [`decode_to_double`], accepting an already-parsed [`BlobInfo`] to avoid re-scanning
/// headers at the FFI boundary.
#[allow(clippy::too_many_arguments)]
pub fn decode_to_double_with_info<O: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    blob: &[u8],
    info: &BlobInfo,
    n_masks: i32,
    mut valid_bytes: Option<&mut O>,
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    n_bands: i32,
    dst: &mut O,
    mut no_data: NoDataOut<'_, U, F>,
) -> LercResult<()> {
    if blob.is_empty() || n_depth <= 0 || n_cols <= 0 || n_rows <= 0 || n_bands <= 0 {
        return Err(ErrCode::WrongParam);
    }
    if !(n_masks == 0 || n_masks == 1 || n_masks == n_bands)
        || (n_masks > 0 && valid_bytes.is_none())
    {
        return Err(ErrCode::WrongParam);
    }
    if info.n_depth != n_depth
        || info.n_cols != n_cols
        || info.n_rows != n_rows
        || info.n_bands != n_bands
    {
        return Err(ErrCode::Failed);
    }

    let n_pix =
        (n_cols as usize).checked_mul(n_rows as usize).ok_or(ErrCode::DimensionsTooLarge)?;
    let n_data_values = n_pix
        .checked_mul(n_depth as usize)
        .and_then(|v| v.checked_mul(n_bands as usize))
        .ok_or(ErrCode::DimensionsTooLarge)?;
    let total_f64_bytes = n_data_values.checked_mul(8).ok_or(ErrCode::DimensionsTooLarge)?;
    if dst.len() < total_f64_bytes {
        return Err(ErrCode::WrongParam);
    }
    if n_masks > 0 {
        let need_mask_bytes = n_pix.checked_mul(n_masks as usize).ok_or(ErrCode::WrongParam)?;
        if valid_bytes.as_deref().is_none_or(|m| m.len() < need_mask_bytes) {
            return Err(ErrCode::WrongParam);
        }
    }

    if info.version == 0 {
        if peek_header_info(blob).is_ok() {
            return Err(ErrCode::Failed);
        }
        let _ = check_dimensions(n_depth, n_cols, n_rows, DataType::Float.size_bytes())
            .map_err(|_| ErrCode::DimensionsTooLarge)?;
        return lerc1::decode::decode_bands(
            blob,
            n_cols,
            n_rows,
            n_bands,
            n_masks,
            DataType::Double,
            dst.as_write_bytes_mut(),
            valid_bytes.map(ByteSink::as_write_bytes_mut),
        );
    }

    if info.dt == DataType::Double {
        return decode(
            blob,
            n_masks,
            valid_bytes,
            n_depth,
            n_cols,
            n_rows,
            n_bands,
            DataType::Double,
            dst,
            no_data,
        );
    }

    let dt = info.dt;
    let elem_size = dt.size_bytes();
    let num_elem_per_band = check_dimensions(n_depth, n_cols, n_rows, elem_size)
        .map_err(|_| ErrCode::DimensionsTooLarge)?;
    if n_masks < info.n_masks {
        return Err(ErrCode::WrongParam);
    }
    let has_4d_nodata = info.n_uses_no_data_value > 0 && n_depth > 1;
    let n_bands_usize = n_bands as usize;
    if has_4d_nodata {
        prepare_4d_nodata_out(&mut no_data, n_bands_usize)?;
    }

    let band_src_bytes = num_elem_per_band * elem_size;
    let tail_offset = n_data_values * (8 - elem_size);
    let tail_len = n_data_values * elem_size;
    let n_masks_usize = n_masks as usize;

    dst.with_prefix_and_zeroed_tail(tail_offset, tail_len, |prefix, tail| {
        let mut reader = ByteReader::new(blob);
        let mut decoder = Lerc2Decoder::new();

        for i_band in 0..n_bands_usize {
            check_next_lerc2_band_header(&reader, n_depth, n_cols, n_rows, dt)?;
            let band_start = i_band * band_src_bytes;
            let band_dst =
                tail.get_mut(band_start..band_start + band_src_bytes).ok_or(ErrCode::Failed)?;
            decode_one_lerc2_band(
                &mut reader,
                &mut decoder,
                n_pix,
                n_masks_usize,
                i_band,
                dt,
                band_dst,
                valid_bytes.as_deref_mut(),
                has_4d_nodata,
                &mut no_data,
            )?;
        }

        // Invariant: for all idx < n_data_values, (idx + 1) * 8 <= tail_offset + (idx + 1) * elem_size,
        // so forward widening never overwrites unread tail elements.
        for idx in 0..n_data_values {
            let src_start = idx * elem_size;
            let widened = widen_elem_to_f64(
                tail.get(src_start..src_start + elem_size).ok_or(ErrCode::Failed)?,
                dt,
            )?
            .to_le_bytes();
            write_f64_bytes_across_split(prefix, tail, tail_offset, idx * 8, widened)?;
        }
        Ok(())
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn prepare_4d_nodata_out<U: WriteSlot<u8>, F: WriteSlot<f64>>(
    no_data: &mut NoDataOut<'_, U, F>,
    n_bands: usize,
) -> LercResult<()> {
    let (Some(uses), Some(vals)) = (&mut no_data.uses_no_data, &mut no_data.no_data_values) else {
        return Err(ErrCode::HasNoData);
    };
    let (Some(uses_band), Some(vals_band)) = (uses.get_mut(..n_bands), vals.get_mut(..n_bands))
    else {
        return Err(ErrCode::HasNoData);
    };
    for slot in uses_band.iter_mut() {
        slot.write_slot(0);
    }
    for slot in vals_band.iter_mut() {
        slot.write_slot(0.0);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_next_lerc2_band_header(
    reader: &ByteReader<'_>,
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    dt: DataType,
) -> LercResult<()> {
    let (hd, _) = peek_header_info(reader.as_slice())?;
    if hd.n_depth != n_depth
        || hd.n_cols != n_cols
        || hd.n_rows != n_rows
        || hd.blob_size < 0
        || (hd.blob_size as usize) > reader.remaining()
    {
        return Err(ErrCode::Failed);
    }
    if hd.dt != dt {
        return Err(ErrCode::WrongParam);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn decode_one_lerc2_band<M: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    reader: &mut ByteReader<'_>,
    decoder: &mut Lerc2Decoder,
    n_pix: usize,
    n_masks: usize,
    i_band: usize,
    dt: DataType,
    band_dst: &mut [u8],
    valid_bytes: Option<&mut M>,
    has_4d_nodata: bool,
    no_data: &mut NoDataOut<'_, U, F>,
) -> LercResult<()> {
    let hdr = if let Some(mask_sink) = valid_bytes.filter(|_| i_band < n_masks) {
        let mask_start = i_band * n_pix;
        let mask_dst = mask_sink
            .as_write_bytes_mut()
            .get_mut(mask_start..mask_start + n_pix)
            .ok_or(ErrCode::Failed)?;
        decoder.decode_band_bytes_prezeroed(reader, dt, band_dst, Some(mask_dst))?
    } else {
        decoder.decode_band_bytes_prezeroed::<u8>(reader, dt, band_dst, None)?
    };
    if has_4d_nodata && hdr.pass_no_data_values != 0 {
        remap_no_data_bytes(band_dst, decoder.bit_mask(), &hdr)?;
    }
    if has_4d_nodata
        && let (Some(uses), Some(vals)) =
            (no_data.uses_no_data.as_deref_mut(), no_data.no_data_values.as_deref_mut())
        && let (Some(u_slot), Some(v_slot)) = (uses.get_mut(i_band), vals.get_mut(i_band))
    {
        u_slot.write_slot(u8::from(hdr.pass_no_data_values != 0));
        v_slot.write_slot(hdr.no_data_val_orig);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Proves that in-place forward widening (`decodeToDouble`) of `n_data_values` elements of
    /// width `elem_size in 1..=8` placed at `tail_offset = n_data_values * (8 - elem_size)`
    /// never overwrites any unread tail element (`idx + 1 .. n_data_values`).
    pub proof fn lemma_widen_inplace_no_overwrite(
        n_data_values: nat,
        elem_size: nat,
        idx: nat,
    )
        requires
            1 <= elem_size <= 8,
            idx < n_data_values,
        ensures
            (idx + 1) * 8 <= n_data_values * (8 - elem_size) + (idx + 1) * elem_size,
    {
        assert((idx + 1) * 8 <= n_data_values * (8 - elem_size) + (idx + 1) * elem_size) by (nonlinear_arith)
            requires 1 <= elem_size <= 8, idx < n_data_values;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok <==> bytes@.len() >= dt.spec_size_bytes(),
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
))]
fn widen_elem_to_f64(bytes: &[u8], dt: DataType) -> LercResult<f64> {
    Ok(match dt {
        DataType::Char => (*bytes.first().ok_or(ErrCode::Failed)? as i8) as f64,
        DataType::UChar => f64::from(*bytes.first().ok_or(ErrCode::Failed)?),
        DataType::Short => {
            f64::from(i16::from_le_bytes(*bytes.first_chunk::<2>().ok_or(ErrCode::Failed)?))
        }
        DataType::UShort => {
            f64::from(u16::from_le_bytes(*bytes.first_chunk::<2>().ok_or(ErrCode::Failed)?))
        }
        DataType::Int => {
            f64::from(i32::from_le_bytes(*bytes.first_chunk::<4>().ok_or(ErrCode::Failed)?))
        }
        DataType::UInt => {
            f64::from(u32::from_le_bytes(*bytes.first_chunk::<4>().ok_or(ErrCode::Failed)?))
        }
        DataType::Float => {
            f64::from(f32::from_le_bytes(*bytes.first_chunk::<4>().ok_or(ErrCode::Failed)?))
        }
        DataType::Double => f64::from_le_bytes(*bytes.first_chunk::<8>().ok_or(ErrCode::Failed)?),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        tail_offset == old(prefix)@.len(),
        dst_start <= usize::MAX - 8,
    ensures
        final(prefix)@.len() == old(prefix)@.len(),
        final(tail)@.len() == old(tail)@.len(),
        ret is Ok <==> (dst_start + 8 <= old(prefix)@.len() + old(tail)@.len()),
))]
fn write_f64_bytes_across_split<B: WriteByte>(
    prefix: &mut [B],
    tail: &mut [u8],
    tail_offset: usize,
    dst_start: usize,
    bytes: [u8; 8],
) -> LercResult<()> {
    let dst_end = dst_start + 8;
    if dst_end <= tail_offset {
        let slice = prefix.get_mut(dst_start..dst_end).ok_or(ErrCode::Failed)?;
        for (slot, &b) in slice.iter_mut().zip(bytes.iter()) {
            slot.write_byte(b);
        }
    } else if dst_start >= tail_offset {
        let local =
            tail.get_mut(dst_start - tail_offset..dst_end - tail_offset).ok_or(ErrCode::Failed)?;
        local.copy_from_slice(&bytes);
    } else {
        let cut = tail_offset - dst_start;
        let (head_bytes, tail_bytes) = bytes.split_at_checked(cut).ok_or(ErrCode::Failed)?;
        let p_slice = prefix.get_mut(dst_start..tail_offset).ok_or(ErrCode::Failed)?;
        for (slot, &b) in p_slice.iter_mut().zip(head_bytes) {
            slot.write_byte(b);
        }
        let t_slice = tail.get_mut(..tail_bytes.len()).ok_or(ErrCode::Failed)?;
        t_slice.copy_from_slice(tail_bytes);
    }
    Ok(())
}

#[cfg(test)]
#[path = "codec_tests.rs"]
mod tests;
