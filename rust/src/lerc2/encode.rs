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

//! LERC2 v2–v6 band encoder (`Lerc2.{h,cpp}`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;
use core::mem::size_of;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bitmask::BitMask;
use crate::bitstuffer2;
use crate::checksum::compute_checksum_fletcher32;
use crate::error::{DataType, ErrCode, LercResult};
use crate::huffman::{Huffman, HuffmanBitWriter};
use crate::lerc2::header::{
    reduce_data_type, write_header, write_variable_data_type, ImageEncodeMode, Lerc2HeaderInfo,
    LERC2_CHECKSUM_OFFSET, LERC2_CURRENT_VERSION,
};
use crate::lerc2::ranges::{c_max_f64, c_min_f64, check_min_max_equal};
use crate::limits::{
    abs_f64, check_dimensions, check_little_endian, floor_f64, try_extend_from_slice, try_push,
    try_vec_zeroed,
};
use crate::rle;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const DEFAULT_MICRO_BLOCK_SIZE: i32 = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const BIT_PLANE_MIN_CNT: u64 = 5000;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_CACHED_TILES_BYTES: usize = 64 * 1024 * 1024;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum BlockEncodeMode {
    RawBinary = 0,
    BitStuffSimple = 1,
    BitStuffLut = 2,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
trait Lerc2EncScalar: Copy + Default + PartialOrd + 'static {
    const ZERO: Self;
    const IS_INT: bool;
    fn read_first(src: &[u8]) -> LercResult<Self>;
    fn read_exact(src: &[u8]) -> Self;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(out)@.len() >= old(out)@.len(),
    ))]
    fn append_le(self, out: &mut Vec<u8>);
    fn to_f64(self) -> f64;
    fn to_i64(self) -> i64;
}

macro_rules! impl_enc_scalar_int {
    ($ty:ty, $n:expr) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl Lerc2EncScalar for $ty {
            const ZERO: Self = 0;
            const IS_INT: bool = true;

            #[inline]
            fn read_first(src: &[u8]) -> LercResult<Self> {
                let chunk = src.first_chunk::<$n>().ok_or(ErrCode::Failed)?;
                Ok(Self::from_le_bytes(*chunk))
            }

            #[inline]
            fn read_exact(src: &[u8]) -> Self {
                if let Some(chunk) = src.first_chunk::<$n>() {
                    Self::from_le_bytes(*chunk)
                } else {
                    0
                }
            }

            #[inline]
            fn append_le(self, out: &mut Vec<u8>) {
                out.extend_from_slice(&self.to_le_bytes());
            }

            #[inline]
            fn to_f64(self) -> f64 {
                self as f64
            }

            #[inline]
            fn to_i64(self) -> i64 {
                self as i64
            }
        }
    };
}

macro_rules! impl_enc_scalar_float {
    ($ty:ty, $n:expr) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl Lerc2EncScalar for $ty {
            const ZERO: Self = 0.0;
            const IS_INT: bool = false;

            #[inline]
            fn read_first(src: &[u8]) -> LercResult<Self> {
                let chunk = src.first_chunk::<$n>().ok_or(ErrCode::Failed)?;
                Ok(Self::from_le_bytes(*chunk))
            }

            #[inline]
            fn read_exact(src: &[u8]) -> Self {
                if let Some(chunk) = src.first_chunk::<$n>() {
                    Self::from_le_bytes(*chunk)
                } else {
                    0.0
                }
            }

            #[inline]
            fn append_le(self, out: &mut Vec<u8>) {
                out.extend_from_slice(&self.to_le_bytes());
            }

            #[inline]
            fn to_f64(self) -> f64 {
                self as f64
            }

            #[inline]
            fn to_i64(self) -> i64 {
                self as i64
            }
        }
    };
}

impl_enc_scalar_int!(i8, 1);
impl_enc_scalar_int!(u8, 1);
impl_enc_scalar_int!(i16, 2);
impl_enc_scalar_int!(u16, 2);
impl_enc_scalar_int!(i32, 4);
impl_enc_scalar_int!(u32, 4);
impl_enc_scalar_float!(f32, 4);
impl_enc_scalar_float!(f64, 8);

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn read_elem<T: Lerc2EncScalar>(buf: &[u8], elem_idx: usize) -> LercResult<T> {
    let off = elem_idx.checked_mul(size_of::<T>()).ok_or(ErrCode::Failed)?;
    T::read_first(buf.get(off..).ok_or(ErrCode::Failed)?)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn scan_tile_stats<T: Lerc2EncScalar>(vals: &[T]) -> (T, T, usize) {
    let Some((&first, rest)) = vals.split_first() else {
        return (T::ZERO, T::ZERO, 0);
    };
    let mut z_min = first;
    let mut z_max = first;
    let mut prev_val = first;
    let mut cnt_same_val = usize::from(first == T::ZERO);
    for &val in rest {
        if val < z_min {
            z_min = val;
        } else if val > z_max {
            z_max = val;
        }
        if val == prev_val {
            cnt_same_val = cnt_same_val.wrapping_add(1);
        }
        prev_val = val;
    }
    (z_min, z_max, cnt_same_val)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn read_int_bits_at(data: &[u8], elem_idx: usize, dt: DataType) -> LercResult<u32> {
    let sz = dt.size_bytes();
    let off = elem_idx.checked_mul(sz).ok_or(ErrCode::Failed)?;
    let s = data.get(off..).ok_or(ErrCode::Failed)?;
    Ok(match dt {
        DataType::Char => (*s.first().ok_or(ErrCode::Failed)? as i8 as i32) as u32,
        DataType::UChar => u32::from(*s.first().ok_or(ErrCode::Failed)?),
        DataType::Short => {
            i32::from(i16::from_le_bytes(*s.first_chunk::<2>().ok_or(ErrCode::Failed)?)) as u32
        }
        DataType::UShort => {
            u32::from(u16::from_le_bytes(*s.first_chunk::<2>().ok_or(ErrCode::Failed)?))
        }
        DataType::Int => i32::from_le_bytes(*s.first_chunk::<4>().ok_or(ErrCode::Failed)?) as u32,
        DataType::UInt => u32::from_le_bytes(*s.first_chunk::<4>().ok_or(ErrCode::Failed)?),
        _ => return Err(ErrCode::Failed),
    })
}

/// Stateful single-band LERC2 v2–v6 encoder matching `Lerc2` (`Lerc2.{h,cpp}`).
///
/// Precondition (`spec/lerc_format_spec.md` §1.2): callers encoding float/double arrays must mask
/// out any `NaN` pixels via the validity `BitMask` prior to invoking [`Lerc2Encoder`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct Lerc2Encoder {
    micro_block_size: i32,
    max_val_to_quantize: u32,
    bit_mask: BitMask,
    header: Lerc2HeaderInfo,
    encode_mask: bool,
    write_data_one_sweep: bool,
    min_max_set: bool,
    image_encode_mode: ImageEncodeMode,
    z_min_vec: Vec<f64>,
    z_max_vec: Vec<f64>,
    huffman: Huffman,
    fpl: crate::fpl::LosslessFpCompression,
    cached_mask_rle: Vec<u8>,
    cached_tiles: Vec<u8>,
    cached_tiles_alt: Vec<u8>,
    has_cached_tiles: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Lerc2Encoder {
        pub closed spec fn inv(&self) -> bool {
            self.bit_mask.inv()
        }

        pub closed spec fn spec_header(&self) -> Lerc2HeaderInfo {
            self.header
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for Lerc2Encoder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lerc2Encoder {
    /// Creates a v6 `Lerc2Encoder` with `micro_block_size = 8`.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret.inv(),
            ret.spec_header().version == LERC2_CURRENT_VERSION,
            ret.spec_header().micro_block_size == 8i32,
    ))]
    pub const fn new() -> Self {
        let mut header = Lerc2HeaderInfo::raw_init();
        header.version = LERC2_CURRENT_VERSION;
        header.micro_block_size = DEFAULT_MICRO_BLOCK_SIZE;
        Self {
            micro_block_size: DEFAULT_MICRO_BLOCK_SIZE,
            max_val_to_quantize: 0,
            bit_mask: BitMask::empty(),
            header,
            encode_mask: true,
            write_data_one_sweep: false,
            min_max_set: false,
            image_encode_mode: ImageEncodeMode::Tiling,
            z_min_vec: Vec::new(),
            z_max_vec: Vec::new(),
            huffman: Huffman::new(),
            fpl: crate::fpl::LosslessFpCompression::new(),
            cached_mask_rle: Vec::new(),
            cached_tiles: Vec::new(),
            cached_tiles_alt: Vec::new(),
            has_cached_tiles: false,
        }
    }

    /// Returns the encoder's current band header metadata.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            *ret == self.spec_header(),
    ))]
    pub const fn header(&self) -> &Lerc2HeaderInfo {
        &self.header
    }

    /// Targets an older LERC2 wire version (`2..=6`) (`Lerc2::SetEncoderToOldVersion`).
    #[allow(clippy::manual_range_contains)] // Verus vstd lacks RangeInclusive::contains
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            ret is Ok ==> (
                2 <= version && version <= LERC2_CURRENT_VERSION
                && final(self).spec_header().version == version
            ),
    ))]
    pub fn set_encoder_to_old_version(&mut self, version: i32) -> LercResult<()> {
        if version < 2 || version > LERC2_CURRENT_VERSION {
            return Err(ErrCode::WrongParam);
        }
        if version < 4 && self.header.n_depth > 1 {
            return Err(ErrCode::WrongParam);
        }
        self.header.version = version;
        self.header.blob_size = 0;
        self.has_cached_tiles = false;
        self.cached_tiles = Vec::new();
        Ok(())
    }

    /// Configures dimensions and validity bitmask for the band (`Lerc2::Set`, `Lerc2.cpp:83-112`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
            mask matches Some(m) ==> m.inv(),
        ensures
            final(self).inv(),
            ret is Ok ==> (
                n_depth > 0 && n_cols > 0 && n_rows > 0
                && final(self).spec_header().n_depth == n_depth
                && final(self).spec_header().n_cols == n_cols
                && final(self).spec_header().n_rows == n_rows
            ),
    ))]
    pub fn set(
        &mut self,
        n_depth: i32,
        n_cols: i32,
        n_rows: i32,
        mask: Option<&BitMask>,
    ) -> LercResult<()> {
        self.header.blob_size = 0;
        self.image_encode_mode = ImageEncodeMode::Tiling;
        self.huffman.clear();
        self.fpl.clear();
        self.write_data_one_sweep = false;
        self.has_cached_tiles = false;
        self.cached_tiles.clear();
        self.cached_tiles_alt = Vec::new();

        if n_depth > 1 && self.header.version < 4 {
            return Err(ErrCode::Failed);
        }
        if check_dimensions(n_depth, n_cols, n_rows, 1).is_err() {
            return Err(ErrCode::Failed);
        }
        let w = n_cols as usize;
        let h = n_rows as usize;

        if let Some(m) = mask {
            if m.width() != w || m.height() != h {
                return Err(ErrCode::Failed);
            }
            let valid = m.count_valid_bits();
            let Ok(valid_i32) = i32::try_from(valid) else {
                return Err(ErrCode::Failed);
            };
            self.bit_mask = m.try_clone()?;
            self.header.num_valid_pixel = valid_i32;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((w as int) * (h as int) == (n_rows as int) * (n_cols as int)) by (nonlinear_arith)
                    requires
                        n_cols > 0,
                        n_rows > 0,
                        w == n_cols as usize,
                        h == n_rows as usize;
            }
            let Ok(valid_i32) = i32::try_from(w * h) else {
                return Err(ErrCode::Failed);
            };
            self.bit_mask = BitMask::try_new_all_valid(w, h)?;
            self.header.num_valid_pixel = valid_i32;
        }

        self.header.n_depth = n_depth;
        self.header.n_cols = n_cols;
        self.header.n_rows = n_rows;
        Ok(())
    }

    /// Configures v6 temporary/original 4D noData values (`Lerc2::SetNoDataValues`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            ret is Ok <==> old(self).spec_header().version >= 6,
    ))]
    pub fn set_no_data_values(
        &mut self,
        needs_no_data: bool,
        no_data_val: f64,
        no_data_val_orig: f64,
    ) -> LercResult<()> {
        if self.header.version < 6 {
            return Err(ErrCode::Failed);
        }
        self.header.pass_no_data_values = u8::from(needs_no_data);
        self.header.no_data_val = if needs_no_data { no_data_val } else { 0.0 };
        self.header.no_data_val_orig = if needs_no_data { no_data_val_orig } else { 0.0 };
        Ok(())
    }

    /// Sets v6 `nBlobsMore` header field (`Lerc2::SetNumBlobsMoreToCome`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            ret is Ok <==> old(self).spec_header().version >= 6,
    ))]
    pub fn set_num_blobs_more_to_come(&mut self, n_blobs_more: i32) -> LercResult<()> {
        if self.header.version < 6 {
            return Err(ErrCode::Failed);
        }
        self.header.n_blobs_more = n_blobs_more;
        Ok(())
    }

    /// Sets v6 `bIsInt` header flag (`Lerc2::SetIsAllInt`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            ret is Ok <==> old(self).spec_header().version >= 6,
    ))]
    pub fn set_is_all_int(&mut self, is_all_int: bool) -> LercResult<()> {
        if self.header.version < 6 {
            return Err(ErrCode::Failed);
        }
        self.header.is_int = u8::from(is_all_int);
        Ok(())
    }

    /// Overrides depth-1 min/max range bounds (`Lerc2::SetMinMax`, `Lerc2.cpp:154-166`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    ))]
    pub fn set_min_max(&mut self, n_depth: i32, min_val: f64, max_val: f64) -> LercResult<()> {
        self.clear_min_max();
        if n_depth != 1 || min_val > max_val || min_val.is_nan() || max_val.is_nan() {
            return Err(ErrCode::Failed);
        }
        resize_vec_reuse(&mut self.z_min_vec, 1, 0.0)?;
        resize_vec_reuse(&mut self.z_max_vec, 1, 0.0)?;
        *self.z_min_vec.get_mut(0).ok_or(ErrCode::Failed)? = min_val;
        *self.z_max_vec.get_mut(0).ok_or(ErrCode::Failed)? = max_val;
        self.min_max_set = true;
        Ok(())
    }

    /// Clears cached per-depth min/max bounds (`Lerc2::ClearMinMax`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    ))]
    pub fn clear_min_max(&mut self) {
        self.z_min_vec.clear();
        self.z_max_vec.clear();
        self.min_max_set = false;
    }

    /// Computes exact encoded band size and caches compression decisions
    /// (`Lerc2::ComputeNumBytesNeededToWrite`, `Lerc2.cpp:180-381`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    ))]
    pub fn compute_num_bytes_needed_to_write(
        &mut self,
        data_bytes: &[u8],
        dt: DataType,
        max_z_error: f64,
        encode_mask: bool,
    ) -> LercResult<usize> {
        self.compute_num_bytes_needed_to_write_impl(data_bytes, dt, max_z_error, encode_mask, false)
    }

    /// Computes exact encoded band size and retains serialized tiled bytes for an immediate [`Self::encode`].
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    ))]
    pub(crate) fn compute_num_bytes_needed_to_write_for_encode(
        &mut self,
        data_bytes: &[u8],
        dt: DataType,
        max_z_error: f64,
        encode_mask: bool,
    ) -> LercResult<usize> {
        self.compute_num_bytes_needed_to_write_impl(data_bytes, dt, max_z_error, encode_mask, true)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    ))]
    fn compute_num_bytes_needed_to_write_impl(
        &mut self,
        data_bytes: &[u8],
        dt: DataType,
        max_z_error: f64,
        encode_mask: bool,
        cache_tiles: bool,
    ) -> LercResult<usize> {
        self.header.blob_size = 0;
        self.image_encode_mode = ImageEncodeMode::Tiling;
        self.huffman.clear();
        self.fpl.clear();
        self.write_data_one_sweep = false;
        self.has_cached_tiles = false;

        check_little_endian()?;
        if !max_z_error.is_finite() {
            return Err(ErrCode::WrongParam);
        }

        let elem_size = dt.size_bytes();
        let Ok(num_elems) = check_dimensions(
            self.header.n_depth,
            self.header.n_cols,
            self.header.n_rows,
            elem_size,
        ) else {
            return Err(ErrCode::DimensionsTooLarge);
        };
        if data_bytes.len() != num_elems * elem_size {
            return Err(ErrCode::WrongParam);
        }

        match dt {
            DataType::Char => self.compute_num_bytes_typed::<i8>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::UChar => self.compute_num_bytes_typed::<u8>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::Short => self.compute_num_bytes_typed::<i16>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::UShort => self.compute_num_bytes_typed::<u16>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::Int => self.compute_num_bytes_typed::<i32>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::UInt => self.compute_num_bytes_typed::<u32>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::Float => self.compute_num_bytes_typed::<f32>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
            DataType::Double => self.compute_num_bytes_typed::<f64>(
                data_bytes,
                dt,
                max_z_error,
                encode_mask,
                cache_tiles,
            ),
        }
    }

    /// Encodes `data_bytes` into `out` using parameters computed by
    /// [`Lerc2Encoder::compute_num_bytes_needed_to_write`] (`Lerc2::Encode`, `Lerc2.cpp:397-480`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
        ensures
            ret matches Ok(n) ==> final(out)@.len() == old(out)@.len() + n,
    ))]
    pub fn encode(&self, data_bytes: &[u8], dt: DataType, out: &mut Vec<u8>) -> LercResult<usize> {
        check_little_endian()?;
        if dt != self.header.dt || self.header.blob_size <= 0 {
            return Err(ErrCode::Failed);
        }
        let elem_size = dt.size_bytes();
        let Ok(num_elems) = check_dimensions(
            self.header.n_depth,
            self.header.n_cols,
            self.header.n_rows,
            elem_size,
        ) else {
            return Err(ErrCode::Failed);
        };
        if data_bytes.len() != num_elems * elem_size {
            return Err(ErrCode::Failed);
        }

        match dt {
            DataType::Char => self.encode_typed::<i8>(data_bytes, out),
            DataType::UChar => self.encode_typed::<u8>(data_bytes, out),
            DataType::Short => self.encode_typed::<i16>(data_bytes, out),
            DataType::UShort => self.encode_typed::<u16>(data_bytes, out),
            DataType::Int => self.encode_typed::<i32>(data_bytes, out),
            DataType::UInt => self.encode_typed::<u32>(data_bytes, out),
            DataType::Float => self.encode_typed::<f32>(data_bytes, out),
            DataType::Double => self.encode_typed::<f64>(data_bytes, out),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    ))]
    fn compute_num_bytes_typed<T: Lerc2EncScalar>(
        &mut self,
        data_bytes: &[u8],
        dt: DataType,
        mut max_z_error: f64,
        encode_mask: bool,
        cache_tiles: bool,
    ) -> LercResult<usize> {
        let mut n_bytes_header_mask = Lerc2HeaderInfo::header_size(self.header.version) + 4;
        let num_valid = self.header.num_valid_pixel;
        let num_total = self.header.n_cols * self.header.n_rows;
        let need_mask = num_valid > 0 && num_valid < num_total;
        self.encode_mask = encode_mask;

        if need_mask && encode_mask {
            let rle_len = rle::compress_into(self.bit_mask.as_bytes(), &mut self.cached_mask_rle)?;
            n_bytes_header_mask =
                n_bytes_header_mask.checked_add(rle_len).ok_or(ErrCode::Failed)?;
        } else {
            self.cached_mask_rle.clear();
        }
        if n_bytes_header_mask > i32::MAX as usize {
            return Err(ErrCode::Failed);
        }

        self.header.dt = dt;
        if max_z_error == 777.0 {
            max_z_error = -0.01;
        }

        if dt.is_int() {
            if max_z_error < 0.0 {
                max_z_error =
                    self.try_bit_plane_compression(data_bytes, -max_z_error)?.unwrap_or(0.0);
            }
            max_z_error = c_max_f64(0.5, floor_f64(max_z_error));
        } else {
            if max_z_error < 0.0 {
                return Err(ErrCode::Failed);
            }
            if max_z_error > 0.0
                && let Some(raised) = self.try_raise_max_z_error::<T>(data_bytes, max_z_error)?
            {
                max_z_error = raised;
            }
        }

        self.header.max_z_error = max_z_error;
        self.header.z_min = 0.0;
        self.header.z_max = 0.0;
        self.header.micro_block_size = self.micro_block_size;
        let mut base_blob_size = n_bytes_header_mask;

        if num_valid == 0 {
            self.header.blob_size = base_blob_size as i32;
            return Ok(base_blob_size);
        }

        self.max_val_to_quantize =
            if size_of::<T>() <= 2 { (1u32 << 15) - 1 } else { (1u32 << 30) - 1 };

        if !self.min_max_set || self.header.n_depth > 1 {
            self.compute_min_max_ranges::<T>(data_bytes)?;
        }

        let mut z_min = *self.z_min_vec.first().ok_or(ErrCode::Failed)?;
        let mut z_max = *self.z_max_vec.first().ok_or(ErrCode::Failed)?;
        for &v in &self.z_min_vec {
            z_min = c_min_f64(z_min, v);
        }
        for &v in &self.z_max_vec {
            z_max = c_max_f64(z_max, v);
        }
        self.header.z_min = z_min;
        self.header.z_max = z_max;

        if self.header.z_min == self.header.z_max {
            self.header.blob_size = base_blob_size as i32;
            return Ok(base_blob_size);
        }

        let n_depth = self.header.n_depth as usize;
        if self.header.version >= 4 {
            let mm_bytes = n_depth
                .checked_mul(2)
                .and_then(|v| v.checked_mul(size_of::<T>()))
                .ok_or(ErrCode::Failed)?;
            let curr_blob_size = base_blob_size.checked_add(mm_bytes).ok_or(ErrCode::Failed)?;
            if curr_blob_size > i32::MAX as usize {
                return Err(ErrCode::Failed);
            }
            base_blob_size = curr_blob_size;
            if self.z_min_vec.len() != n_depth || self.z_max_vec.len() != n_depth {
                return Err(ErrCode::Failed);
            }
            if check_min_max_equal(&self.z_min_vec, &self.z_max_vec) {
                self.header.blob_size = base_blob_size as i32;
                return Ok(base_blob_size);
            }
        }

        let n_bytes_data_one_sweep = size_of::<T>()
            .checked_mul(n_depth)
            .and_then(|v| v.checked_mul(num_valid as usize))
            .ok_or(ErrCode::Failed)?;
        let mb = self.micro_block_size as usize;
        let num_tiles_min_bytes = (self.header.n_rows as usize)
            .div_ceil(mb)
            .saturating_mul((self.header.n_cols as usize).div_ceil(mb))
            .saturating_mul(n_depth);
        let tile_cache_cap = n_bytes_data_one_sweep.min(MAX_CACHED_TILES_BYTES);
        let do_cache_tiles = cache_tiles
            && !self.header.try_huffman_int()
            && !self.header.try_huffman_flt()
            && n_bytes_data_one_sweep <= MAX_CACHED_TILES_BYTES
            && num_tiles_min_bytes <= tile_cache_cap;

        let n_bytes_tiling = if do_cache_tiles {
            let mut tiles = core::mem::take(&mut self.cached_tiles);
            tiles.clear();
            let res = if tiles.try_reserve(tile_cache_cap.min(65536)).is_ok() {
                self.write_tiles::<T>(data_bytes, Some(&mut tiles), Some(tile_cache_cap))
            } else {
                self.write_tiles::<T>(data_bytes, None, None)
            };
            self.cached_tiles = tiles;
            res?
        } else {
            self.write_tiles::<T>(data_bytes, None, None)?
        };
        if n_bytes_tiling > i32::MAX as usize {
            self.cached_tiles = Vec::new();
            return Err(ErrCode::Failed);
        }
        self.image_encode_mode = ImageEncodeMode::Tiling;
        let mut n_bytes_data = n_bytes_tiling;
        let mut n_bytes_huffman: usize = 0;

        if self.header.try_huffman_int() {
            let (huff_size, huff_mode, huffman) = self.compute_huffman_codes(data_bytes)?;
            n_bytes_huffman = huff_size;
            if !huffman.codes().is_empty() && n_bytes_huffman < n_bytes_tiling {
                self.image_encode_mode = huff_mode;
                self.huffman = huffman;
                n_bytes_data = n_bytes_huffman;
            } else {
                self.huffman.clear();
            }
        } else if self.header.try_huffman_flt() {
            self.huffman.clear();
            let is_double = self.header.dt == DataType::Double;
            self.fpl.compute_huffman_codes_flt(
                data_bytes,
                is_double,
                self.header.n_cols as usize,
                self.header.n_rows as usize,
                self.header.n_depth as usize,
            )?;
            let huff_size = self.fpl.compressed_length()?;
            n_bytes_huffman = huff_size.min(i32::MAX as usize);
            if (n_bytes_huffman as f64) < (n_bytes_tiling as f64) * 0.9 {
                n_bytes_data = n_bytes_huffman;
                self.image_encode_mode = ImageEncodeMode::DeltaDeltaHuffman;
            } else {
                self.fpl.clear();
            }
        }

        self.write_data_one_sweep = false;

        if ((n_bytes_tiling as u64 * 8) as f64) < ((num_total as u64 * n_depth as u64) as f64) * 1.5
            && (n_bytes_tiling as u64) < 4 * (n_bytes_data_one_sweep as u64)
            && (n_bytes_huffman == 0 || n_bytes_tiling < 2 * n_bytes_huffman)
            && (self.header.n_rows > self.micro_block_size
                || self.header.n_cols > self.micro_block_size)
        {
            self.header.micro_block_size = self.micro_block_size * 2;
            let n_bytes2 = if do_cache_tiles {
                let mut tiles2 = core::mem::take(&mut self.cached_tiles_alt);
                tiles2.clear();
                let res2 = if tiles2.try_reserve(tile_cache_cap.min(65536)).is_ok() {
                    self.write_tiles::<T>(data_bytes, Some(&mut tiles2), Some(tile_cache_cap))
                } else {
                    self.write_tiles::<T>(data_bytes, None, None)
                };
                self.cached_tiles_alt = tiles2;
                match res2 {
                    Ok(v) => v,
                    Err(e) => {
                        self.header.micro_block_size = self.micro_block_size;
                        self.cached_tiles_alt = Vec::new();
                        return Err(e);
                    }
                }
            } else {
                match self.write_tiles::<T>(data_bytes, None, None) {
                    Ok(v) => v,
                    Err(e) => {
                        self.header.micro_block_size = self.micro_block_size;
                        return Err(e);
                    }
                }
            };
            if n_bytes2 <= n_bytes_data {
                n_bytes_data = n_bytes2;
                self.image_encode_mode = ImageEncodeMode::Tiling;
                self.huffman.clear();
                self.fpl.clear();
                if do_cache_tiles {
                    core::mem::swap(&mut self.cached_tiles, &mut self.cached_tiles_alt);
                }
            } else {
                self.header.micro_block_size = self.micro_block_size;
            }
            self.cached_tiles_alt = Vec::new();
        }

        if self.header.try_huffman_int() || self.header.try_huffman_flt() {
            n_bytes_data = n_bytes_data.checked_add(1).ok_or(ErrCode::Failed)?;
        }

        let total_blob_size = base_blob_size
            .checked_add(1)
            .and_then(|v| {
                if n_bytes_data_one_sweep <= n_bytes_data {
                    self.write_data_one_sweep = true;
                    self.huffman.clear();
                    self.fpl.clear();
                    v.checked_add(n_bytes_data_one_sweep)
                } else {
                    self.write_data_one_sweep = false;
                    v.checked_add(n_bytes_data)
                }
            })
            .ok_or(ErrCode::Failed)?;

        if total_blob_size > i32::MAX as usize {
            self.cached_tiles = Vec::new();
            return Err(ErrCode::Failed);
        }
        self.has_cached_tiles = do_cache_tiles
            && !self.write_data_one_sweep
            && self.image_encode_mode == ImageEncodeMode::Tiling
            && self.cached_tiles.len() == n_bytes_data;
        if !self.has_cached_tiles {
            self.cached_tiles = Vec::new();
        }
        self.header.blob_size = total_blob_size as i32;
        Ok(total_blob_size)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            self.header.blob_size > 0,
            self.header.n_rows > 0 && self.header.n_cols > 0 && self.header.n_depth > 0,
        ensures
            ret matches Ok(n) ==> final(out)@.len() == old(out)@.len() + n,
    ))]
    fn encode_typed<T: Lerc2EncScalar>(
        &self,
        data_bytes: &[u8],
        out: &mut Vec<u8>,
    ) -> LercResult<usize> {
        let blob_size = self.header.blob_size as usize;
        if out.try_reserve(blob_size).is_err() {
            return Err(ErrCode::Failed);
        }
        let start = out.len();
        let res = self.encode_typed_inner::<T>(data_bytes, out, start);
        if res.is_err() {
            out.truncate(start);
        }
        res
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            self.header.blob_size > 0,
            self.header.n_rows > 0 && self.header.n_cols > 0 && self.header.n_depth > 0,
            start == old(out)@.len(),
        ensures
            ret matches Ok(n) ==> final(out)@.len() == start + n,
    ))]
    fn encode_typed_inner<T: Lerc2EncScalar>(
        &self,
        data_bytes: &[u8],
        out: &mut Vec<u8>,
        start: usize,
    ) -> LercResult<usize> {
        write_header(out, &self.header)?;
        self.write_mask(out)?;

        if self.header.num_valid_pixel == 0 || self.header.z_min == self.header.z_max {
            return self.do_checks_on_encode(out, start);
        }

        if self.header.version >= 4 {
            let n_depth = self.header.n_depth as usize;
            if self.z_min_vec.len() != n_depth || self.z_max_vec.len() != n_depth {
                return Err(ErrCode::Failed);
            }
            for &z in &self.z_min_vec {
                write_variable_data_type(out, z, self.header.dt)?;
            }
            for &z in &self.z_max_vec {
                write_variable_data_type(out, z, self.header.dt)?;
            }
            if check_min_max_equal(&self.z_min_vec, &self.z_max_vec) {
                return self.do_checks_on_encode(out, start);
            }
        }

        try_push(out, u8::from(self.write_data_one_sweep))?;
        if self.write_data_one_sweep {
            self.write_data_one_sweep::<T>(data_bytes, out)?;
            return self.do_checks_on_encode(out, start);
        }

        if self.header.try_huffman_int() || self.header.try_huffman_flt() {
            try_push(out, self.image_encode_mode as u8)?;
            match self.image_encode_mode {
                ImageEncodeMode::Tiling => {}
                ImageEncodeMode::Huffman | ImageEncodeMode::DeltaHuffman => {
                    if self.huffman.codes().is_empty() || !self.header.try_huffman_int() {
                        return Err(ErrCode::Failed);
                    }
                    self.encode_huffman(data_bytes, out)?;
                    return self.do_checks_on_encode(out, start);
                }
                ImageEncodeMode::DeltaDeltaHuffman => {
                    if !self.header.try_huffman_flt() {
                        return Err(ErrCode::Failed);
                    }
                    self.fpl.encode_huffman_flt(out)?;
                    return self.do_checks_on_encode(out, start);
                }
            }
        }

        if self.has_cached_tiles {
            try_extend_from_slice(out, &self.cached_tiles)?;
        } else {
            let _ = self.write_tiles::<T>(data_bytes, Some(out), None)?;
        }
        self.do_checks_on_encode(out, start)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.header.blob_size > 0,
        ensures
            final(out)@.len() == old(out)@.len(),
            ret matches Ok(n) ==> (
                n == self.header.blob_size as usize
                && start <= old(out)@.len()
                && old(out)@.len() == start + n
            ),
    ))]
    fn do_checks_on_encode(&self, out: &mut [u8], start: usize) -> LercResult<usize> {
        let blob_size = self.header.blob_size as usize;
        if out.len().checked_sub(start) != Some(blob_size) {
            return Err(ErrCode::Failed);
        }
        if self.header.version >= 3 {
            let blob_slice = out.get_mut(start..).ok_or(ErrCode::Failed)?;
            let payload = blob_slice.get(LERC2_CHECKSUM_OFFSET..).ok_or(ErrCode::Failed)?;
            let checksum = compute_checksum_fletcher32(payload);
            let dst = blob_slice.get_mut(10..LERC2_CHECKSUM_OFFSET).ok_or(ErrCode::Failed)?;
            dst.copy_from_slice(&checksum.to_le_bytes());
        }
        Ok(blob_size)
    }

    fn write_mask(&self, out: &mut Vec<u8>) -> LercResult<()> {
        let num_valid = self.header.num_valid_pixel;
        let num_total = self.header.n_cols.checked_mul(self.header.n_rows).ok_or(ErrCode::Failed)?;
        let need_mask = num_valid > 0 && num_valid < num_total;
        if need_mask && self.encode_mask {
            let Ok(mask_len) = i32::try_from(self.cached_mask_rle.len()) else {
                return Err(ErrCode::Failed);
            };
            try_extend_from_slice(out, &mask_len.to_le_bytes())?;
            try_extend_from_slice(out, &self.cached_mask_rle)
        } else {
            try_extend_from_slice(out, &0_i32.to_le_bytes())
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            self.header.n_rows > 0 && self.header.n_cols > 0 && self.header.n_depth > 0,
    ))]
    fn write_data_one_sweep<T: Lerc2EncScalar>(
        &self,
        data_bytes: &[u8],
        out: &mut Vec<u8>,
    ) -> LercResult<()> {
        let n_rows = self.header.n_rows as usize;
        let n_cols = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        let n_pix = n_rows.checked_mul(n_cols).ok_or(ErrCode::Failed)?;
        let pixel_bytes = n_depth.checked_mul(size_of::<T>()).ok_or(ErrCode::Failed)?;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
        ))]
        for k in 0..n_pix {
            if self.bit_mask.is_valid(k) {
                let start = k.checked_mul(pixel_bytes).ok_or(ErrCode::Failed)?;
                let end = start.checked_add(pixel_bytes).ok_or(ErrCode::Failed)?;
                let slice = data_bytes.get(start..end).ok_or(ErrCode::Failed)?;
                try_extend_from_slice(out, slice)?;
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn compute_min_max_ranges<T: Lerc2EncScalar>(&mut self, data_bytes: &[u8]) -> LercResult<()> {
        if self.header.num_valid_pixel == 0 {
            return Err(ErrCode::Failed);
        }
        self.min_max_set = false;
        let n_rows = self.header.n_rows as usize;
        let n_cols = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        resize_vec_reuse(&mut self.z_min_vec, n_depth, 0.0)?;
        resize_vec_reuse(&mut self.z_max_vec, n_depth, 0.0)?;

        let all_valid = self.header.num_valid_pixel == self.header.n_rows * self.header.n_cols;
        if all_valid && n_depth == 1 {
            let elem_bytes = size_of::<T>();
            let total_bytes = n_rows * n_cols * elem_bytes;
            let slice = data_bytes.get(..total_bytes).ok_or(ErrCode::Failed)?;
            let mut chunks = slice.chunks_exact(elem_bytes);
            let first_chunk = chunks.next().ok_or(ErrCode::Failed)?;
            let mut z_min = T::read_exact(first_chunk);
            let mut z_max = z_min;
            for chunk in chunks {
                let val = T::read_exact(chunk);
                if val < z_min {
                    z_min = val;
                } else if val > z_max {
                    z_max = val;
                }
            }
            *self.z_min_vec.get_mut(0).ok_or(ErrCode::Failed)? = z_min.to_f64();
            *self.z_max_vec.get_mut(0).ok_or(ErrCode::Failed)? = z_max.to_f64();
            return Ok(());
        }

        if n_depth == 1 {
            let elem_bytes = size_of::<T>();
            let n_pix = n_rows * n_cols;
            let total_bytes = n_pix * elem_bytes;
            let slice = data_bytes.get(..total_bytes).ok_or(ErrCode::Failed)?;
            let mut z_min = T::ZERO;
            let mut z_max = T::ZERO;
            let mut init = false;
            let mask_bytes = self.bit_mask.as_bytes();
            let full_groups = n_pix / 8;
            let group_bytes = 8 * elem_bytes;
            for (g_idx, &mask_b) in mask_bytes.iter().take(full_groups).enumerate() {
                if mask_b == 0 {
                    continue;
                }
                let g_start = g_idx * group_bytes;
                let group = slice.get(g_start..g_start + group_bytes).ok_or(ErrCode::Failed)?;
                if mask_b == 0xFF {
                    for chunk in group.chunks_exact(elem_bytes) {
                        let val = T::read_exact(chunk);
                        if !init {
                            z_min = val;
                            z_max = val;
                            init = true;
                        } else if val < z_min {
                            z_min = val;
                        } else if val > z_max {
                            z_max = val;
                        }
                    }
                } else {
                    let mut mb = mask_b;
                    for chunk in group.chunks_exact(elem_bytes) {
                        if (mb & 0x80) != 0 {
                            let val = T::read_exact(chunk);
                            if !init {
                                z_min = val;
                                z_max = val;
                                init = true;
                            } else if val < z_min {
                                z_min = val;
                            } else if val > z_max {
                                z_max = val;
                            }
                        }
                        mb <<= 1;
                    }
                }
            }
            for k in (full_groups * 8)..n_pix {
                if self.bit_mask.is_valid_in_bounds(k) {
                    let val = read_elem::<T>(slice, k)?;
                    if !init {
                        z_min = val;
                        z_max = val;
                        init = true;
                    } else if val < z_min {
                        z_min = val;
                    } else if val > z_max {
                        z_max = val;
                    }
                }
            }
            if !init {
                return Err(ErrCode::Failed);
            }
            *self.z_min_vec.get_mut(0).ok_or(ErrCode::Failed)? = z_min.to_f64();
            *self.z_max_vec.get_mut(0).ok_or(ErrCode::Failed)? = z_max.to_f64();
            return Ok(());
        }

        if all_valid && n_depth <= 4 {
            let elem_bytes = size_of::<T>();
            let pix_bytes = n_depth * elem_bytes;
            let total_bytes = n_rows * n_cols * pix_bytes;
            let slice = data_bytes.get(..total_bytes).ok_or(ErrCode::Failed)?;
            let mut z_mins = [T::ZERO; 4];
            let mut z_maxs = [T::ZERO; 4];
            let mut pix_iter = slice.chunks_exact(pix_bytes);
            let first_pix = pix_iter.next().ok_or(ErrCode::Failed)?;
            for (m, chunk) in first_pix.chunks_exact(elem_bytes).enumerate() {
                let val = T::read_exact(chunk);
                if let (Some(mn), Some(mx)) = (z_mins.get_mut(m), z_maxs.get_mut(m)) {
                    *mn = val;
                    *mx = val;
                }
            }
            for pix in pix_iter {
                for (m, chunk) in pix.chunks_exact(elem_bytes).enumerate() {
                    let val = T::read_exact(chunk);
                    if let (Some(mn), Some(mx)) = (z_mins.get_mut(m), z_maxs.get_mut(m)) {
                        if val < *mn {
                            *mn = val;
                        } else if val > *mx {
                            *mx = val;
                        }
                    }
                }
            }
            for m in 0..n_depth {
                if let (Some(&mn), Some(&mx)) = (z_mins.get(m), z_maxs.get(m)) {
                    *self.z_min_vec.get_mut(m).ok_or(ErrCode::Failed)? = mn.to_f64();
                    *self.z_max_vec.get_mut(m).ok_or(ErrCode::Failed)? = mx.to_f64();
                }
            }
            return Ok(());
        }

        let mut z_mins = try_vec_zeroed::<T>(n_depth)?;
        let mut z_maxs = try_vec_zeroed::<T>(n_depth)?;
        let mut init = false;

        for k in 0..(n_rows * n_cols) {
            if all_valid || self.bit_mask.is_valid_in_bounds(k) {
                let m0 = k * n_depth;
                if init {
                    for m in 0..n_depth {
                        let val = read_elem::<T>(data_bytes, m0 + m)?;
                        let min_slot = z_mins.get_mut(m).ok_or(ErrCode::Failed)?;
                        let max_slot = z_maxs.get_mut(m).ok_or(ErrCode::Failed)?;
                        if val < *min_slot {
                            *min_slot = val;
                        } else if val > *max_slot {
                            *max_slot = val;
                        }
                    }
                } else {
                    init = true;
                    for m in 0..n_depth {
                        let val = read_elem::<T>(data_bytes, m0 + m)?;
                        *z_mins.get_mut(m).ok_or(ErrCode::Failed)? = val;
                        *z_maxs.get_mut(m).ok_or(ErrCode::Failed)? = val;
                    }
                }
            }
        }

        if !init {
            return Err(ErrCode::Failed);
        }
        for m in 0..n_depth {
            let mn = z_mins.get(m).ok_or(ErrCode::Failed)?.to_f64();
            let mx = z_maxs.get(m).ok_or(ErrCode::Failed)?.to_f64();
            *self.z_min_vec.get_mut(m).ok_or(ErrCode::Failed)? = mn;
            *self.z_max_vec.get_mut(m).ok_or(ErrCode::Failed)? = mx;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn try_bit_plane_compression(&self, data_bytes: &[u8], eps: f64) -> LercResult<Option<f64>> {
        let dt = self.header.dt;
        let n_depth = self.header.n_depth as usize;
        let n_rows = self.header.n_rows as usize;
        let n_cols = self.header.n_cols as usize;
        let max_shift = 8 * dt.size_bytes();
        if (self.header.num_valid_pixel as u64) < BIT_PLANE_MIN_CNT {
            return Ok(None);
        }

        let mut cnt_diff_vec = try_vec_zeroed::<u64>(n_depth * max_shift)?;
        let mut cnt: u64 = 0;
        let all_valid = self.header.num_valid_pixel == self.header.n_rows * self.header.n_cols;

        if n_depth == 1 && all_valid {
            for i in 0..n_rows.saturating_sub(1) {
                for j in 0..n_cols.saturating_sub(1) {
                    let k = i * n_cols + j;
                    let center = read_int_bits_at(data_bytes, k, dt)?;
                    let right = read_int_bits_at(data_bytes, k + 1, dt)?;
                    let down = read_int_bits_at(data_bytes, k + n_cols, dt)?;
                    let cnt_slice = cnt_diff_vec.get_mut(..max_shift).ok_or(ErrCode::Failed)?;
                    add_bits_to_counts(cnt_slice, center ^ right)?;
                    add_bits_to_counts(cnt_slice, center ^ down)?;
                    cnt += 2;
                }
            }
        } else {
            for i in 0..n_rows {
                for j in 0..n_cols {
                    let k = i * n_cols + j;
                    if !self.bit_mask.is_valid(k) {
                        continue;
                    }
                    let m0 = k * n_depth;
                    if j + 1 < n_cols && self.bit_mask.is_valid(k + 1) {
                        for m in 0..n_depth {
                            let c = read_int_bits_at(data_bytes, m0 + m, dt)?
                                ^ read_int_bits_at(data_bytes, m0 + n_depth + m, dt)?;
                            let s0 = m * max_shift;
                            let slice =
                                cnt_diff_vec.get_mut(s0..s0 + max_shift).ok_or(ErrCode::Failed)?;
                            add_bits_to_counts(slice, c)?;
                        }
                        cnt += 1;
                    }
                    if i + 1 < n_rows && self.bit_mask.is_valid(k + n_cols) {
                        for m in 0..n_depth {
                            let c = read_int_bits_at(data_bytes, m0 + m, dt)?
                                ^ read_int_bits_at(data_bytes, m0 + n_depth * n_cols + m, dt)?;
                            let s0 = m * max_shift;
                            let slice =
                                cnt_diff_vec.get_mut(s0..s0 + max_shift).ok_or(ErrCode::Failed)?;
                            add_bits_to_counts(slice, c)?;
                        }
                        cnt += 1;
                    }
                }
            }
        }

        if cnt < BIT_PLANE_MIN_CNT {
            return Ok(None);
        }

        let mut n_cut_found = 0usize;
        let mut last_plane_kept = 0i32;
        for s in (0..max_shift).rev() {
            let mut b_crit = true;
            for i_depth in 0..n_depth {
                let x = *cnt_diff_vec.get(i_depth * max_shift + s).ok_or(ErrCode::Failed)? as f64;
                let m = x / (cnt as f64);
                if abs_f64(1.0 - 2.0 * m) >= eps {
                    b_crit = false;
                }
            }
            if b_crit && n_cut_found < 2 {
                if n_cut_found == 0 {
                    last_plane_kept = s as i32;
                }
                if n_cut_found == 1 && (s as i32) < last_plane_kept - 1 {
                    last_plane_kept = s as i32;
                    n_cut_found = 0;
                }
                n_cut_found += 1;
            }
        }

        let kept = last_plane_kept.max(0);
        let new_err = if kept >= 31 { 0.0 } else { f64::from((1_u32 << (kept as u32)) >> 1) };
        Ok(Some(new_err))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn try_raise_max_z_error<T: Lerc2EncScalar>(
        &self,
        data_bytes: &[u8],
        max_z_error: f64,
    ) -> LercResult<Option<f64>> {
        const Z_ERR_CAND: [f64; 9] = [1.0, 0.5, 0.1, 0.05, 0.01, 0.005, 0.001, 0.0005, 0.0001];
        const Z_FAC_CAND: [i32; 9] = [1, 2, 10, 20, 100, 200, 1000, 2000, 10000];

        if self.header.dt.is_int() || self.header.num_valid_pixel == 0 || max_z_error <= 0.0 {
            return Ok(None);
        }

        #[derive(Copy, Clone)]
        struct RaiseCand {
            z_err: f64,
            z_fac: i32,
            round_err: f64,
        }

        let mut cands = [RaiseCand { z_err: 0.0, z_fac: 0, round_err: 0.0 }; 9];
        let mut n_cand = 0usize;

        for (&ec, &fc) in Z_ERR_CAND.iter().zip(Z_FAC_CAND.iter()) {
            if ec / 2.0 > max_z_error
                && let Some(slot) = cands.get_mut(n_cand)
            {
                *slot = RaiseCand { z_err: ec / 2.0, z_fac: fc, round_err: 0.0 };
                n_cand += 1;
            }
        }
        if n_cand == 0 {
            return Ok(None);
        }

        let n_rows = self.header.n_rows as usize;
        let n_cols = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        let all_valid = self.header.num_valid_pixel == self.header.n_rows * self.header.n_cols;
        let elem_bytes = size_of::<T>();

        if all_valid {
            let row_bytes = n_cols * n_depth * elem_bytes;
            let total_bytes = n_rows * row_bytes;
            let data_slice = data_bytes.get(..total_bytes).ok_or(ErrCode::Failed)?;
            for row in data_slice.chunks_exact(row_bytes) {
                let active = cands.get_mut(..n_cand).ok_or(ErrCode::Failed)?;
                for chunk in row.chunks_exact(elem_bytes) {
                    let x = T::read_exact(chunk).to_f64();
                    for cand in active.iter_mut() {
                        let z = x * f64::from(cand.z_fac);
                        if z == f64::from(z as i32) {
                            break;
                        }
                        let zp = z + 0.5;
                        let fl = if abs_f64(zp) < 2_147_483_000.0 {
                            let trunc = (zp as i64) as f64;
                            if trunc > zp {
                                trunc - 1.0
                            } else {
                                trunc
                            }
                        } else {
                            floor_f64(zp)
                        };
                        let delta = abs_f64(fl - z);
                        cand.round_err = c_max_f64(cand.round_err, delta);
                    }
                }
                let mut kept = 0usize;
                for read_idx in 0..n_cand {
                    let Some(&cand) = active.get(read_idx) else {
                        return Err(ErrCode::Failed);
                    };
                    if cand.round_err / f64::from(cand.z_fac) <= max_z_error / 2.0
                        && let Some(dst) = active.get_mut(kept)
                    {
                        *dst = cand;
                        kept += 1;
                    }
                }
                n_cand = kept;
                if n_cand == 0 {
                    return Ok(None);
                }
            }
            return Ok(cands.get(..n_cand).and_then(|s| s.first()).map(|c| c.z_err));
        }

        for i in 0..n_rows {
            let active = cands.get_mut(..n_cand).ok_or(ErrCode::Failed)?;
            for j in 0..n_cols {
                let k = i * n_cols + j;
                if !self.bit_mask.is_valid_in_bounds(k) {
                    continue;
                }
                let m0 = k * n_depth;
                for m in 0..n_depth {
                    let x = read_elem::<T>(data_bytes, m0 + m)?.to_f64();
                    for cand in active.iter_mut() {
                        let z = x * f64::from(cand.z_fac);
                        if z == f64::from(z as i32) {
                            break;
                        }
                        let zp = z + 0.5;
                        let fl = if abs_f64(zp) < 2_147_483_000.0 {
                            let trunc = (zp as i64) as f64;
                            if trunc > zp {
                                trunc - 1.0
                            } else {
                                trunc
                            }
                        } else {
                            floor_f64(zp)
                        };
                        let delta = abs_f64(fl - z);
                        cand.round_err = c_max_f64(cand.round_err, delta);
                    }
                }
            }

            let mut kept = 0usize;
            for read_idx in 0..n_cand {
                let Some(&cand) = active.get(read_idx) else {
                    return Err(ErrCode::Failed);
                };
                if cand.round_err / f64::from(cand.z_fac) <= max_z_error / 2.0
                    && let Some(dst) = active.get_mut(kept)
                {
                    *dst = cand;
                    kept += 1;
                }
            }
            n_cand = kept;
            if n_cand == 0 {
                return Ok(None);
            }
        }

        Ok(cands.get(..n_cand).and_then(|s| s.first()).map(|c| c.z_err))
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn compute_huffman_codes(
        &self,
        data_bytes: &[u8],
    ) -> LercResult<(usize, ImageEncodeMode, Huffman)> {
        let mut histo = [0_i32; 256];
        let mut delta_histo = [0_i32; 256];

        let huff_xor: u8 = if self.header.dt == DataType::Char { 0x80 } else { 0 };
        let height = self.header.n_rows as usize;
        let width = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        let all_valid = self.header.num_valid_pixel == self.header.n_rows * self.header.n_cols;

        if all_valid {
            let row_stride = width * n_depth;
            for i_depth in 0..n_depth {
                let mut prev_val = 0_u8;
                for i in 0..height {
                    let row_start = i * row_stride + i_depth;
                    let first_val = *data_bytes.get(row_start).ok_or(ErrCode::Failed)?;
                    let first_ref = if i > 0 {
                        *data_bytes.get(row_start - row_stride).ok_or(ErrCode::Failed)?
                    } else {
                        prev_val
                    };
                    let first_delta = first_val.wrapping_sub(first_ref);
                    prev_val = first_val;
                    if let Some(c) = histo.get_mut(usize::from(first_val ^ huff_xor)) {
                        *c = c.wrapping_add(1);
                    }
                    if let Some(c) = delta_histo.get_mut(usize::from(first_delta ^ huff_xor)) {
                        *c = c.wrapping_add(1);
                    }
                    if width > 1 {
                        let tail = data_bytes
                            .get(row_start + n_depth..row_start + row_stride - n_depth + 1)
                            .ok_or(ErrCode::Failed)?;
                        for &val in tail.iter().step_by(n_depth) {
                            let delta = val.wrapping_sub(prev_val);
                            prev_val = val;
                            if let Some(c) = histo.get_mut(usize::from(val ^ huff_xor)) {
                                *c = c.wrapping_add(1);
                            }
                            if let Some(c) = delta_histo.get_mut(usize::from(delta ^ huff_xor)) {
                                *c = c.wrapping_add(1);
                            }
                        }
                    }
                }
            }
        } else {
            for i_depth in 0..n_depth {
                let mut prev_val = 0_u8;
                for i in 0..height {
                    for j in 0..width {
                        let k = i * width + j;
                        if !self.bit_mask.is_valid_in_bounds(k) {
                            continue;
                        }
                        let m = k * n_depth + i_depth;
                        let val = *data_bytes.get(m).ok_or(ErrCode::Failed)?;
                        let ref_val = if j > 0 && self.bit_mask.is_valid_in_bounds(k - 1) {
                            prev_val
                        } else if i > 0 && self.bit_mask.is_valid_in_bounds(k - width) {
                            *data_bytes.get(m - width * n_depth).ok_or(ErrCode::Failed)?
                        } else {
                            prev_val
                        };
                        let delta = val.wrapping_sub(ref_val);
                        prev_val = val;

                        *histo.get_mut(usize::from(val ^ huff_xor)).ok_or(ErrCode::Failed)? += 1;
                        *delta_histo
                            .get_mut(usize::from(delta ^ huff_xor))
                            .ok_or(ErrCode::Failed)? += 1;
                    }
                }
            }
        }

        let mut huffman0 = Huffman::new();
        let n_bytes0 = if self.header.version >= 4 {
            match huffman0
                .compute_codes(&histo)
                .and_then(|()| huffman0.compute_compressed_size(&histo))
            {
                Ok((nb, _)) => nb,
                Err(_) => 0,
            }
        } else {
            0
        };

        let mut huffman1 = Huffman::new();
        let n_bytes1 = match huffman1
            .compute_codes(&delta_histo)
            .and_then(|()| huffman1.compute_compressed_size(&delta_histo))
        {
            Ok((nb, _)) => nb,
            Err(_) => 0,
        };

        match (n_bytes0, n_bytes1) {
            (0, 0) => Ok((0, ImageEncodeMode::Tiling, Huffman::new())),
            (b0, b1) if b1 == 0 || (b0 > 0 && b0 <= b1) => {
                Ok((b0, ImageEncodeMode::Huffman, huffman0))
            }
            (_, b1) => Ok((b1, ImageEncodeMode::DeltaHuffman, huffman1)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            self.header.n_rows > 0 && self.header.n_cols > 0 && self.header.n_depth > 0,
    ))]
    fn encode_huffman(&self, data_bytes: &[u8], out: &mut Vec<u8>) -> LercResult<()> {
        self.huffman.write_code_table(out, self.header.version)?;
        let codes = self.huffman.codes();

        let huff_xor: u8 = if self.header.dt == DataType::Char { 0x80 } else { 0 };
        let height = self.header.n_rows as usize;
        let width = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        let n_pix = width.checked_mul(height).ok_or(ErrCode::Failed)?;
        let all_valid =
            self.header.num_valid_pixel >= 0 && self.header.num_valid_pixel as usize == n_pix;
        if !all_valid && (self.bit_mask.width() != width || self.bit_mask.height() != height) {
            return Err(ErrCode::Failed);
        }
        let mut writer = HuffmanBitWriter::new();

        match self.image_encode_mode {
            ImageEncodeMode::DeltaHuffman if all_valid => {
                let row_stride = width.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        writer.spec_bit_pos() < 32,
                ))]
                for i_depth in 0..n_depth {
                    let mut prev_val = 0_u8;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            writer.spec_bit_pos() < 32,
                    ))]
                    for i in 0..height {
                        let row_base = i.checked_mul(row_stride).ok_or(ErrCode::Failed)?;
                        let row_start = row_base.checked_add(i_depth).ok_or(ErrCode::Failed)?;
                        let first_val = *data_bytes.get(row_start).ok_or(ErrCode::Failed)?;
                        let first_ref = if i > 0 {
                            let prev_pos = row_start.checked_sub(row_stride).ok_or(ErrCode::Failed)?;
                            *data_bytes.get(prev_pos).ok_or(ErrCode::Failed)?
                        } else {
                            prev_val
                        };
                        let first_delta = first_val.wrapping_sub(first_ref);
                        prev_val = first_val;
                        let hc0 = *codes
                            .get(usize::from(first_delta ^ huff_xor))
                            .ok_or(ErrCode::Failed)?;
                        if hc0.len == 0 {
                            return Err(ErrCode::Failed);
                        }
                        writer.push(out, hc0.code, u32::from(hc0.len))?;

                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                writer.spec_bit_pos() < 32,
                        ))]
                        for j in 1..width {
                            let j_off = j.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                            let pos = row_start.checked_add(j_off).ok_or(ErrCode::Failed)?;
                            let val = *data_bytes.get(pos).ok_or(ErrCode::Failed)?;
                            let delta = val.wrapping_sub(prev_val);
                            prev_val = val;
                            let hc = *codes
                                .get(usize::from(delta ^ huff_xor))
                                .ok_or(ErrCode::Failed)?;
                            if hc.len == 0 {
                                return Err(ErrCode::Failed);
                            }
                            writer.push(out, hc.code, u32::from(hc.len))?;
                        }
                    }
                }
            }
            ImageEncodeMode::DeltaHuffman => {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        self.bit_mask.spec_width() == width,
                        self.bit_mask.spec_height() == height,
                        writer.spec_bit_pos() < 32,
                ))]
                for i_depth in 0..n_depth {
                    let mut prev_val = 0_u8;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            self.inv(),
                            self.bit_mask.spec_width() == width,
                            self.bit_mask.spec_height() == height,
                            writer.spec_bit_pos() < 32,
                    ))]
                    for i in 0..height {
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                self.inv(),
                                self.bit_mask.spec_width() == width,
                                self.bit_mask.spec_height() == height,
                                i < height,
                                writer.spec_bit_pos() < 32,
                        ))]
                        for j in 0..width {
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                assert(
                                    (i as int) * (width as int) <= (i as int) * (width as int) + (j as int)
                                    && (i as int) * (width as int) + (j as int) < (width as int) * (height as int)
                                    && (i > 0 ==> (i as int) * (width as int) >= width as int)
                                ) by (nonlinear_arith)
                                    requires i < height, j < width;
                            }
                            let k = i * width + j;
                            if !self.bit_mask.is_valid_in_bounds(k) {
                                continue;
                            }
                            let m_base = k.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                            let m = m_base.checked_add(i_depth).ok_or(ErrCode::Failed)?;
                            let val = *data_bytes.get(m).ok_or(ErrCode::Failed)?;
                            let ref_val = if j > 0 && self.bit_mask.is_valid_in_bounds(k - 1) {
                                prev_val
                            } else if i > 0 && self.bit_mask.is_valid_in_bounds(k - width) {
                                let stride = width.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                                let up = m.checked_sub(stride).ok_or(ErrCode::Failed)?;
                                *data_bytes.get(up).ok_or(ErrCode::Failed)?
                            } else {
                                prev_val
                            };
                            let delta = val.wrapping_sub(ref_val);
                            prev_val = val;

                            let bin = usize::from(delta ^ huff_xor);
                            let hc = *codes.get(bin).ok_or(ErrCode::Failed)?;
                            if hc.len == 0 {
                                return Err(ErrCode::Failed);
                            }
                            writer.push(out, hc.code, u32::from(hc.len))?;
                        }
                    }
                }
            }
            ImageEncodeMode::Huffman if all_valid => {
                let total = n_pix.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                let slice = data_bytes.get(..total).ok_or(ErrCode::Failed)?;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    it =>
                    invariant
                        writer.spec_bit_pos() < 32,
                ))]
                for &val in slice {
                    let hc = *codes.get(usize::from(val ^ huff_xor)).ok_or(ErrCode::Failed)?;
                    if hc.len == 0 {
                        return Err(ErrCode::Failed);
                    }
                    writer.push(out, hc.code, u32::from(hc.len))?;
                }
            }
            ImageEncodeMode::Huffman => {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        self.bit_mask.spec_width() == width,
                        self.bit_mask.spec_height() == height,
                        n_pix == (width as int) * (height as int),
                        writer.spec_bit_pos() < 32,
                ))]
                for k in 0..n_pix {
                    if !self.bit_mask.is_valid_in_bounds(k) {
                        continue;
                    }
                    let start = k.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                    let end = start.checked_add(n_depth).ok_or(ErrCode::Failed)?;
                    let slice = data_bytes.get(start..end).ok_or(ErrCode::Failed)?;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        it =>
                        invariant
                            writer.spec_bit_pos() < 32,
                    ))]
                    for &val in slice {
                        let bin = usize::from(val ^ huff_xor);
                        let hc = *codes.get(bin).ok_or(ErrCode::Failed)?;
                        if hc.len == 0 {
                            return Err(ErrCode::Failed);
                        }
                        writer.push(out, hc.code, u32::from(hc.len))?;
                    }
                }
            }
            _ => return Err(ErrCode::Failed),
        }

        // Appends any partial word + 4-byte guard word matching `Huffman::push_value`.
        writer.finish(out)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    fn write_tiles<T: Lerc2EncScalar>(
        &self,
        data_bytes: &[u8],
        mut out: Option<&mut Vec<u8>>,
        cache_limit: Option<usize>,
    ) -> LercResult<usize> {
        let mb_size = self.header.micro_block_size as usize;
        let n_rows = self.header.n_rows as usize;
        let n_cols = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        let mb_elems = mb_size * mb_size;

        let b_int_lossless = self.header.dt.is_int() && self.header.max_z_error == 0.5;
        let b_try_diff_enc = self.header.version >= 5 && n_depth > 1 && b_int_lossless;

        let mut data_stack = [T::ZERO; 64];
        let mut data_heap: Vec<T>;
        let data_buf: &mut [T] = if mb_elems <= 64 {
            data_stack.get_mut(..mb_elems).ok_or(ErrCode::Failed)?
        } else {
            data_heap = try_vec_zeroed::<T>(mb_elems)?;
            &mut data_heap
        };
        let mut prev_data_vec =
            if b_try_diff_enc { try_vec_zeroed::<T>(mb_elems)? } else { Vec::new() };
        let mut diff_data_vec =
            if b_try_diff_enc { try_vec_zeroed::<i32>(mb_elems)? } else { Vec::new() };

        let mut quant_vec = Vec::<u32>::new();
        let mut quant_vec_diff = Vec::<u32>::new();
        let mut sorted_quant_vec = Vec::<(u32, u32)>::new();
        let mut sorted_quant_vec_diff = Vec::<(u32, u32)>::new();

        let num_tiles_vert = n_rows.div_ceil(mb_size);
        let num_tiles_hori = n_cols.div_ceil(mb_size);
        let mut num_bytes_lerc: usize = 0;

        for i_tile in 0..num_tiles_vert {
            let i0 = i_tile * mb_size;
            let i1 = (i0 + mb_size).min(n_rows);
            for j_tile in 0..num_tiles_hori {
                let j0 = j_tile * mb_size;
                let j1 = (j0 + mb_size).min(n_cols);

                for i_depth in 0..n_depth {
                    let (z_min, z_max, num_valid, try_lut) = self
                        .get_valid_data_and_stats(data_bytes, i0, i1, j0, j1, i_depth, data_buf)?;

                    if num_valid == 0 && out.is_none() {
                        num_bytes_lerc =
                            num_bytes_lerc.checked_add(n_depth).ok_or(ErrCode::Failed)?;
                        break;
                    }

                    let data_valid = data_buf.get(..num_valid).ok_or(ErrCode::Failed)?;
                    let mut b_quantize_done = false;
                    if ((out.is_some() && i_depth == 0) || try_lut)
                        && self.need_to_quantize(num_valid, z_min.to_f64(), z_max.to_f64())
                    {
                        self.quantize_slice(data_valid, z_min.to_f64(), false, &mut quant_vec)?;
                        b_quantize_done = true;
                        if try_lut {
                            sort_quant_array(&quant_vec, &mut sorted_quant_vec)?;
                        }
                    }

                    let (num_bytes_needed, block_mode) = self.num_bytes_tile(
                        num_valid,
                        z_min.to_f64(),
                        z_max.to_f64(),
                        self.header.dt,
                        try_lut,
                        &sorted_quant_vec,
                    )?;

                    let mut num_bytes_needed_diff = num_bytes_needed + 1;
                    let mut block_mode_diff = BlockEncodeMode::RawBinary;
                    let mut z_min_diff = 0_i32;
                    let mut z_max_diff = 0_i32;
                    let mut b_quantize_done_diff = false;

                    if b_try_diff_enc && i_depth > 0 && num_valid > 0 {
                        let prev_valid = prev_data_vec.get(..num_valid).ok_or(ErrCode::Failed)?;
                        let diff_stats = compute_diff_slice_int(
                            data_valid,
                            prev_valid,
                            self.header.max_z_error,
                            &mut diff_data_vec,
                        )?;
                        if let Some((zm_d, zx_d, try_lut_diff)) = diff_stats {
                            z_min_diff = zm_d;
                            z_max_diff = zx_d;
                            if try_lut_diff
                                && self.need_to_quantize(
                                    num_valid,
                                    f64::from(z_min_diff),
                                    f64::from(z_max_diff),
                                )
                            {
                                let diff_valid =
                                    diff_data_vec.get(..num_valid).ok_or(ErrCode::Failed)?;
                                self.quantize_slice(
                                    diff_valid,
                                    f64::from(z_min_diff),
                                    true,
                                    &mut quant_vec_diff,
                                )?;
                                b_quantize_done_diff = true;
                                sort_quant_array(&quant_vec_diff, &mut sorted_quant_vec_diff)?;
                            }

                            let (nb, bm_diff) = self.num_bytes_tile(
                                num_valid,
                                f64::from(z_min_diff),
                                f64::from(z_max_diff),
                                DataType::Int,
                                try_lut_diff,
                                &sorted_quant_vec_diff,
                            )?;
                            block_mode_diff = bm_diff;
                            num_bytes_needed_diff = nb;
                        }
                    }

                    let chosen_len = num_bytes_needed.min(num_bytes_needed_diff);
                    num_bytes_lerc =
                        num_bytes_lerc.checked_add(chosen_len).ok_or(ErrCode::Failed)?;

                    if b_try_diff_enc && i_depth + 1 < n_depth && num_valid > 0 {
                        prev_data_vec
                            .get_mut(..num_valid)
                            .ok_or(ErrCode::Failed)?
                            .copy_from_slice(data_buf.get(..num_valid).ok_or(ErrCode::Failed)?);
                    }

                    if let (Some(dst), Some(limit)) = (out.as_deref_mut(), cache_limit)
                        && (dst.len().saturating_add(chosen_len) > limit
                            || dst.try_reserve(chosen_len).is_err())
                    {
                        dst.clear();
                        out = None;
                    }

                    if let Some(ref mut dst) = out {
                        let written = if i_depth == 0 || num_bytes_needed <= num_bytes_needed_diff {
                            if !b_quantize_done
                                && self.need_to_quantize(num_valid, z_min.to_f64(), z_max.to_f64())
                            {
                                self.quantize_slice(
                                    data_valid,
                                    z_min.to_f64(),
                                    false,
                                    &mut quant_vec,
                                )?;
                            }
                            self.write_tile(
                                data_valid,
                                dst,
                                j0,
                                z_min.to_f64(),
                                z_max.to_f64(),
                                self.header.dt,
                                false,
                                &quant_vec,
                                block_mode,
                                &sorted_quant_vec,
                            )?
                        } else {
                            let diff_valid =
                                diff_data_vec.get(..num_valid).ok_or(ErrCode::Failed)?;
                            if !b_quantize_done_diff
                                && self.need_to_quantize(
                                    num_valid,
                                    f64::from(z_min_diff),
                                    f64::from(z_max_diff),
                                )
                            {
                                self.quantize_slice(
                                    diff_valid,
                                    f64::from(z_min_diff),
                                    true,
                                    &mut quant_vec_diff,
                                )?;
                            }
                            self.write_tile(
                                diff_valid,
                                dst,
                                j0,
                                f64::from(z_min_diff),
                                f64::from(z_max_diff),
                                DataType::Int,
                                true,
                                &quant_vec_diff,
                                block_mode_diff,
                                &sorted_quant_vec_diff,
                            )?
                        };
                        if written != chosen_len {
                            return Err(ErrCode::Failed);
                        }
                    }
                }
            }
        }

        Ok(num_bytes_lerc)
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn get_valid_data_and_stats<T: Lerc2EncScalar>(
        &self,
        data_bytes: &[u8],
        i0: usize,
        i1: usize,
        j0: usize,
        j1: usize,
        i_depth: usize,
        data_buf: &mut [T],
    ) -> LercResult<(T, T, usize, bool)> {
        let n_cols = self.header.n_cols as usize;
        let n_depth = self.header.n_depth as usize;
        let all_valid = self.header.num_valid_pixel == self.header.n_rows * self.header.n_cols;
        let elem_bytes = size_of::<T>();
        let tile_w = j1 - j0;

        let mut z_min = T::ZERO;
        let mut z_max = T::ZERO;
        let mut prev_val = T::ZERO;
        let mut cnt = 0usize;
        let mut cnt_same_val = 0usize;

        if all_valid && n_depth == 1 {
            let row_bytes = tile_w * elem_bytes;
            for i in i0..i1 {
                let r_start = (i * n_cols + j0) * elem_bytes;
                let src_row =
                    data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                if tile_w == 8 && elem_bytes == 4 {
                    let (src_chunks, _) = src_row.as_chunks::<4>();
                    let src8 = src_chunks.first_chunk::<8>().ok_or(ErrCode::Failed)?;
                    let dst8 = dst_row.first_chunk_mut::<8>().ok_or(ErrCode::Failed)?;
                    for (c, d) in src8.iter().zip(dst8.iter_mut()) {
                        *d = T::read_exact(c);
                    }
                } else {
                    for (chunk, dst) in src_row.chunks_exact(elem_bytes).zip(dst_row) {
                        *dst = T::read_exact(chunk);
                    }
                }
                cnt = cnt.wrapping_add(tile_w);
            }
            let (zm, zx, cs) = scan_tile_stats(data_buf.get(..cnt).ok_or(ErrCode::Failed)?);
            z_min = zm;
            z_max = zx;
            cnt_same_val = cs;
        } else if all_valid && n_depth == 4 && elem_bytes == 4 {
            let row_bytes = tile_w * 16;
            match i_depth {
                0 => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 16;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<16>();
                        for (pix, dst) in pix_chunks.iter().zip(dst_row) {
                            let [b0, b1, b2, b3, ..] = *pix;
                            *dst = T::read_exact(&[b0, b1, b2, b3]);
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
                1 => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 16;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<16>();
                        for (pix, dst) in pix_chunks.iter().zip(dst_row) {
                            let [_, _, _, _, b0, b1, b2, b3, ..] = *pix;
                            *dst = T::read_exact(&[b0, b1, b2, b3]);
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
                2 => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 16;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<16>();
                        for (pix, dst) in pix_chunks.iter().zip(dst_row) {
                            let [.., b0, b1, b2, b3, _, _, _, _] = *pix;
                            *dst = T::read_exact(&[b0, b1, b2, b3]);
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
                _ => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 16;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<16>();
                        for (pix, dst) in pix_chunks.iter().zip(dst_row) {
                            let [.., b0, b1, b2, b3] = *pix;
                            *dst = T::read_exact(&[b0, b1, b2, b3]);
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
            }
            let (zm, zx, cs) = scan_tile_stats(data_buf.get(..cnt).ok_or(ErrCode::Failed)?);
            z_min = zm;
            z_max = zx;
            cnt_same_val = cs;
        } else if all_valid && n_depth == 3 && elem_bytes == 1 {
            let row_bytes = tile_w * 3;
            match i_depth {
                0 => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 3;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<3>();
                        for (&[b0, _, _], dst) in pix_chunks.iter().zip(dst_row) {
                            *dst = T::read_exact(core::slice::from_ref(&b0));
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
                1 => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 3;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<3>();
                        for (&[_, b1, _], dst) in pix_chunks.iter().zip(dst_row) {
                            *dst = T::read_exact(core::slice::from_ref(&b1));
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
                _ => {
                    for i in i0..i1 {
                        let r_start = (i * n_cols + j0) * 3;
                        let src_row =
                            data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                        let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                        let (pix_chunks, _) = src_row.as_chunks::<3>();
                        for (&[_, _, b2], dst) in pix_chunks.iter().zip(dst_row) {
                            *dst = T::read_exact(core::slice::from_ref(&b2));
                        }
                        cnt = cnt.wrapping_add(tile_w);
                    }
                }
            }
            let (zm, zx, cs) = scan_tile_stats(data_buf.get(..cnt).ok_or(ErrCode::Failed)?);
            z_min = zm;
            z_max = zx;
            cnt_same_val = cs;
        } else if all_valid {
            let pix_bytes = n_depth * elem_bytes;
            let row_bytes = tile_w * pix_bytes;
            let depth_off = i_depth * elem_bytes;
            for i in i0..i1 {
                let r_start = (i * n_cols + j0) * pix_bytes;
                let src_row =
                    data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                let dst_row = data_buf.get_mut(cnt..cnt + tile_w).ok_or(ErrCode::Failed)?;
                for (pix_chunk, dst) in src_row.chunks_exact(pix_bytes).zip(dst_row) {
                    let sub =
                        pix_chunk.get(depth_off..depth_off + elem_bytes).ok_or(ErrCode::Failed)?;
                    *dst = T::read_exact(sub);
                }
                cnt = cnt.wrapping_add(tile_w);
            }
            let (zm, zx, cs) = scan_tile_stats(data_buf.get(..cnt).ok_or(ErrCode::Failed)?);
            z_min = zm;
            z_max = zx;
            cnt_same_val = cs;
        } else if n_depth == 1 && tile_w == 8 && (j0 & 7) == 0 && (n_cols & 7) == 0 {
            let mask_bytes = self.bit_mask.as_bytes();
            let row_bytes = 8 * elem_bytes;
            for i in i0..i1 {
                let mask_b = *mask_bytes.get((i * n_cols + j0) >> 3).ok_or(ErrCode::Failed)?;
                if mask_b == 0 {
                    continue;
                }
                let r_start = (i * n_cols + j0) * elem_bytes;
                let src_row =
                    data_bytes.get(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                if mask_b == 0xFF {
                    let dst_row = data_buf.get_mut(cnt..cnt + 8).ok_or(ErrCode::Failed)?;
                    for (chunk, dst) in src_row.chunks_exact(elem_bytes).zip(dst_row) {
                        let val = T::read_exact(chunk);
                        *dst = val;
                        if cnt > 0 {
                            if val < z_min {
                                z_min = val;
                            } else if val > z_max {
                                z_max = val;
                            }
                            if val == prev_val {
                                cnt_same_val = cnt_same_val.wrapping_add(1);
                            }
                        } else {
                            z_min = val;
                            z_max = val;
                        }
                        prev_val = val;
                        cnt = cnt.wrapping_add(1);
                    }
                } else {
                    let mut mb = mask_b;
                    for chunk in src_row.chunks_exact(elem_bytes) {
                        if (mb & 0x80) != 0 {
                            let val = T::read_exact(chunk);
                            *data_buf.get_mut(cnt).ok_or(ErrCode::Failed)? = val;
                            if cnt > 0 {
                                if val < z_min {
                                    z_min = val;
                                } else if val > z_max {
                                    z_max = val;
                                }
                                if val == prev_val {
                                    cnt_same_val = cnt_same_val.wrapping_add(1);
                                }
                            } else {
                                z_min = val;
                                z_max = val;
                            }
                            prev_val = val;
                            cnt = cnt.wrapping_add(1);
                        }
                        mb <<= 1;
                    }
                }
            }
        } else {
            for i in i0..i1 {
                for k in (i * n_cols + j0)..(i * n_cols + j1) {
                    if self.bit_mask.is_valid_in_bounds(k) {
                        let m = k * n_depth + i_depth;
                        let val = read_elem::<T>(data_bytes, m)?;
                        *data_buf.get_mut(cnt).ok_or(ErrCode::Failed)? = val;
                        if cnt > 0 {
                            if val < z_min {
                                z_min = val;
                            } else if val > z_max {
                                z_max = val;
                            }
                            if val == prev_val {
                                cnt_same_val = cnt_same_val.wrapping_add(1);
                            }
                        } else {
                            z_min = val;
                            z_max = val;
                        }
                        prev_val = val;
                        cnt = cnt.wrapping_add(1);
                    }
                }
            }
        }

        let try_lut = cnt > 4
            && (z_max.to_f64() > z_min.to_f64() + 3.0 * self.header.max_z_error)
            && (2 * cnt_same_val > cnt);
        Ok((z_min, z_max, cnt, try_lut))
    }

    #[inline]
    fn compute_max_val(z_min: f64, z_max: f64, max_z_error: f64) -> f64 {
        let fac = 1.0 / (2.0 * max_z_error);
        (z_max - z_min) * fac
    }

    #[inline]
    fn need_to_quantize(&self, num_valid_pixel: usize, z_min: f64, z_max: f64) -> bool {
        if num_valid_pixel == 0 || self.header.max_z_error == 0.0 {
            return false;
        }
        let max_val = Self::compute_max_val(z_min, z_max, self.header.max_z_error);
        !(max_val > f64::from(self.max_val_to_quantize) || ((max_val + 0.5) as u32) == 0)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external))]
    fn quantize_slice<T: Lerc2EncScalar>(
        &self,
        data_buf: &[T],
        z_min: f64,
        force_int_lossless: bool,
        quant_vec: &mut Vec<u32>,
    ) -> LercResult<()> {
        resize_vec_reuse(quant_vec, data_buf.len(), 0)?;
        let step = 2.0 * self.header.max_z_error;
        if (force_int_lossless || T::IS_INT)
            && z_min.is_finite()
            && floor_f64(z_min) == z_min
            && (((i64::MIN / 2) as f64)..=((i64::MAX / 2) as f64)).contains(&z_min)
            && (1.0..=1_048_576.0).contains(&step)
            && floor_f64(step) == step
            && (step as u64).is_power_of_two()
        {
            let shift = (step as u64).trailing_zeros();
            let z_min_i64 = z_min as i64;
            if shift == 0 {
                for (&val, dst) in data_buf.iter().zip(quant_vec.iter_mut()) {
                    *dst = val.to_i64().wrapping_sub(z_min_i64) as u32;
                }
            } else {
                let half = 1_u64 << (shift - 1);
                for (&val, dst) in data_buf.iter().zip(quant_vec.iter_mut()) {
                    *dst = ((val.to_i64().wrapping_sub(z_min_i64) as u64).wrapping_add(half)
                        >> shift) as u32;
                }
            }
        } else {
            let scale = 1.0 / step;
            for (&val, dst) in data_buf.iter().zip(quant_vec.iter_mut()) {
                // Non-FMA oracle: keep subtraction, multiply, and addition separate.
                *dst = ((val.to_f64() - z_min) * scale + 0.5) as u32;
            }
        }
        Ok(())
    }

    fn num_bytes_tile(
        &self,
        num_valid_pixel: usize,
        z_min: f64,
        z_max: f64,
        dt_z: DataType,
        try_lut: bool,
        sorted_quant_vec: &[(u32, u32)],
    ) -> LercResult<(usize, BlockEncodeMode)> {
        if num_valid_pixel == 0 || (z_min == 0.0 && z_max == 0.0) {
            return Ok((1, BlockEncodeMode::RawBinary));
        }

        let max_z_error = self.header.max_z_error;
        let raw_payload = num_valid_pixel.checked_mul(dt_z.size_bytes()).ok_or(ErrCode::Failed)?;
        let n_bytes_raw = raw_payload.checked_add(1).ok_or(ErrCode::Failed)?;
        let mut max_val = 0.0;

        if (max_z_error == 0.0 && z_max > z_min)
            || (max_z_error > 0.0 && {
                max_val = Self::compute_max_val(z_min, z_max, max_z_error);
                max_val > f64::from(self.max_val_to_quantize)
            })
        {
            return Ok((n_bytes_raw, BlockEncodeMode::RawBinary));
        }

        let (_, dt_reduced) = reduce_data_type(z_min, dt_z);
        let mut n_bytes = 1 + dt_reduced.size_bytes();
        let max_elem = (max_val + 0.5) as u32;
        let mut effective_lut = try_lut;

        if max_elem > 0 {
            let Ok(num_elem_u32) = u32::try_from(num_valid_pixel) else {
                return Err(ErrCode::Failed);
            };
            let stuffed_bytes = if !effective_lut {
                bitstuffer2::compute_num_bytes_needed_simple(num_elem_u32, max_elem)?
            } else {
                let (nb, do_lut) = bitstuffer2::compute_num_bytes_needed_lut(sorted_quant_vec)?;
                effective_lut = do_lut;
                nb
            };
            n_bytes = n_bytes.checked_add(stuffed_bytes).ok_or(ErrCode::Failed)?;
        }

        if n_bytes < n_bytes_raw {
            let mode = if !effective_lut || max_elem == 0 {
                BlockEncodeMode::BitStuffSimple
            } else {
                BlockEncodeMode::BitStuffLut
            };
            Ok((n_bytes, mode))
        } else {
            Ok((n_bytes_raw, BlockEncodeMode::RawBinary))
        }
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret matches Ok(n) ==> final(out)@.len() == old(out)@.len() + n,
    ))]
    fn write_tile<T: Lerc2EncScalar>(
        &self,
        data_buf: &[T],
        out: &mut Vec<u8>,
        j0: usize,
        z_min: f64,
        z_max: f64,
        dt_z: DataType,
        b_diff_enc: bool,
        quant_vec: &[u32],
        block_encode_mode: BlockEncodeMode,
        sorted_quant_vec: &[(u32, u32)],
    ) -> LercResult<usize> {
        let start = out.len();
        let mut compr_flag = (((j0 >> 3) & 15) as u8) << 2;
        if self.header.version >= 5 {
            compr_flag = if b_diff_enc { compr_flag | 4 } else { compr_flag & (7 << 3) };
        }

        let num = data_buf.len();
        if num == 0 || (z_min == 0.0 && z_max == 0.0) {
            try_push(out, compr_flag | 2)?;
            return Ok(1);
        }

        if block_encode_mode == BlockEncodeMode::RawBinary {
            if b_diff_enc {
                return Err(ErrCode::Failed);
            }
            let payload_bytes = num.checked_mul(size_of::<T>()).ok_or(ErrCode::Failed)?;
            let raw_bytes = payload_bytes.checked_add(1).ok_or(ErrCode::Failed)?;
            if out.try_reserve(raw_bytes).is_err() {
                return Err(ErrCode::Failed);
            }
            out.push(compr_flag);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    out@.len() >= start,
            ))]
            for &val in data_buf {
                val.append_le(out);
            }
        } else {
            let max_val = if self.header.max_z_error > 0.0 {
                Self::compute_max_val(z_min, z_max, self.header.max_z_error)
            } else {
                0.0
            };
            let max_elem = (max_val + 0.5) as u32;
            compr_flag |= if max_elem == 0 { 3 } else { 1 };
            let (bits67, dt_reduced) = reduce_data_type(z_min, dt_z);
            compr_flag |= bits67 << 6;

            try_push(out, compr_flag)?;
            write_variable_data_type(out, z_min, dt_reduced)?;

            if max_elem > 0 {
                if quant_vec.len() != num {
                    return Err(ErrCode::Failed);
                }
                match block_encode_mode {
                    BlockEncodeMode::BitStuffSimple => {
                        bitstuffer2::encode_simple(out, quant_vec, self.header.version)?;
                    }
                    BlockEncodeMode::BitStuffLut => {
                        bitstuffer2::encode_lut(out, sorted_quant_vec, self.header.version)?;
                    }
                    BlockEncodeMode::RawBinary => return Err(ErrCode::Failed),
                }
            }
        }

        out.len().checked_sub(start).ok_or(ErrCode::Failed)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok ==> final(vec)@.len() == len,
))]
fn resize_vec_reuse<T: Copy>(vec: &mut Vec<T>, len: usize, fill: T) -> LercResult<()> {
    if vec.len() >= len {
        vec.truncate(len);
        return Ok(());
    }
    if size_of::<T>() > 0 {
        let Some(bytes) = len.checked_mul(size_of::<T>()) else {
            return Err(ErrCode::Failed);
        };
        if bytes > isize::MAX as usize {
            return Err(ErrCode::Failed);
        }
    }
    let extra = len - vec.len();
    if vec.try_reserve(extra).is_err() {
        return Err(ErrCode::Failed);
    }
    vec.resize(len, fill);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(counts)@.len() == old(counts)@.len(),
        ret is Ok <==> old(counts)@.len() > 0,
))]
fn add_bits_to_counts(counts: &mut [u64], mut val: u32) -> LercResult<()> {
    let Some((first, rest)) = counts.split_first_mut() else {
        return Err(ErrCode::Failed);
    };
    *first = first.wrapping_add(u64::from(val & 1));
    for slot in rest.iter_mut() {
        val >>= 1;
        *slot = slot.wrapping_add(u64::from(val & 1));
    }
    Ok(())
}

fn sort_quant_array(quant_vec: &[u32], sorted_out: &mut Vec<(u32, u32)>) -> LercResult<()> {
    let n = quant_vec.len();
    resize_vec_reuse(sorted_out, n, (0, 0))?;
    for (idx, (&q, dst)) in quant_vec.iter().zip(sorted_out.iter_mut()).enumerate() {
        *dst = (q, idx as u32);
    }
    sorted_out.sort_unstable_by_key(|p| p.0);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn compute_diff_slice_int<T: Lerc2EncScalar>(
    data_buf: &[T],
    prev_data: &[T],
    max_z_error: f64,
    diff_data_vec: &mut Vec<i32>,
) -> LercResult<Option<(i32, i32, bool)>> {
    let n = data_buf.len();
    if n == 0 || prev_data.len() != n {
        return Ok(None);
    }
    resize_vec_reuse(diff_data_vec, n, 0)?;

    let first_a = data_buf.first().ok_or(ErrCode::Failed)?.to_f64() as i64;
    let first_b = prev_data.first().ok_or(ErrCode::Failed)?.to_f64() as i64;
    let Some(first) = first_a.checked_sub(first_b) else {
        return Ok(None);
    };
    let Ok(mut z_min) = i32::try_from(first) else {
        return Ok(None);
    };
    let mut z_max = z_min;
    let mut prev_val = 0_i32;
    let mut cnt_same_val = 0usize;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            cnt_same_val <= it.index(),
    ))]
    for ((&cur, &prev), dst) in data_buf.iter().zip(prev_data.iter()).zip(diff_data_vec.iter_mut())
    {
        let Some(diff) = (cur.to_f64() as i64).checked_sub(prev.to_f64() as i64) else {
            return Ok(None);
        };
        let Ok(val) = i32::try_from(diff) else {
            return Ok(None);
        };
        *dst = val;
        if val < z_min {
            z_min = val;
        } else if val > z_max {
            z_max = val;
        }
        if val == prev_val {
            cnt_same_val += 1;
        }
        prev_val = val;
    }

    let try_lut = n > 4
        && (f64::from(z_max) > f64::from(z_min) + 3.0 * max_z_error)
        && (cnt_same_val.saturating_mul(2) > n);
    Ok(Some((z_min, z_max, try_lut)))
}

#[cfg(test)]
#[path = "encode_tests.rs"]
mod tests;

#[cfg(kani)]
mod kani_encode {
    use super::*;
    use crate::limits::abs_f64;

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_quantize_dequantize_error_bound_float() {
        let z0: f32 = kani::any();
        kani::assume(z0.is_finite());
        let z_min_f32: f32 = -10.5;
        kani::assume(z0 >= z_min_f32 && z0 <= 1000.0);
        let z_min = f64::from(z_min_f32);
        let max_z_err = 0.25_f64;

        let mut enc = Lerc2Encoder::new();
        enc.header.max_z_error = max_z_err;
        enc.header.dt = DataType::Float;

        let buf = [z0];
        let mut quant = Vec::with_capacity(2);
        enc.quantize_slice(&buf, z_min, false, &mut quant).unwrap();
        assert_eq!(quant.len(), 1);

        let dec0 = (z_min + f64::from(quant[0]) * (2.0 * max_z_err)) as f32;
        assert!(abs_f64(f64::from(dec0) - f64::from(z0)) <= max_z_err + 1e-4);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_quantize_dequantize_error_bound_int_shift() {
        let a: i32 = kani::any();
        let z_min_i: i32 = kani::any();
        kani::assume((-10_000..=10_000).contains(&z_min_i));
        kani::assume((z_min_i..=10_000).contains(&a));
        let z_min = f64::from(z_min_i);
        let z_max = f64::from(a);
        let max_z_err = 2.0_f64;

        let mut enc = Lerc2Encoder::new();
        enc.header.max_z_error = max_z_err;
        enc.header.dt = DataType::Int;

        let buf = [a];
        let mut quant = Vec::with_capacity(2);
        enc.quantize_slice(&buf, z_min, false, &mut quant).unwrap();
        assert_eq!(quant.len(), 1);

        let d0 = (z_min + f64::from(quant[0]) * (2.0 * max_z_err)).min(z_max) as i32;
        assert!(abs_f64(f64::from(d0) - f64::from(a)) <= max_z_err);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_quantize_dequantize_error_bound_int_floatpath() {
        let a: i32 = kani::any();
        let z_min_i: i32 = kani::any();
        kani::assume((-1000..=1000).contains(&z_min_i));
        kani::assume((z_min_i..=1000).contains(&a));
        let z_min = f64::from(z_min_i);
        let z_max = f64::from(a);
        let max_z_err = 0.25_f64;

        let mut enc = Lerc2Encoder::new();
        enc.header.max_z_error = max_z_err;
        enc.header.dt = DataType::Int;

        let buf = [a];
        let mut quant = Vec::with_capacity(2);
        enc.quantize_slice(&buf, z_min, false, &mut quant).unwrap();
        assert_eq!(quant.len(), 1);

        let d0 = (z_min + f64::from(quant[0]) * (2.0 * max_z_err)).min(z_max) as i32;
        assert!(abs_f64(f64::from(d0) - f64::from(a)) <= max_z_err);
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_encoder_helpers_u8_tile_and_stats() {
        let p0: u8 = kani::any();
        let p1: u8 = kani::any();
        let p2: u8 = kani::any();
        let p3: u8 = kani::any();
        let data = [p0, p1, p2, p3];

        let mut enc = Lerc2Encoder::new();
        enc.set(1, 2, 2, None).unwrap();
        enc.header.dt = DataType::UChar;
        enc.compute_min_max_ranges::<u8>(&data).unwrap();
        assert_eq!(enc.z_min_vec.len(), 1);
        assert!(enc.z_min_vec[0] <= enc.z_max_vec[0]);

        let mut tile_buf = [0u8; 4];
        let (z_min, z_max, cnt, _) =
            enc.get_valid_data_and_stats::<u8>(&data, 0, 2, 0, 2, 0, &mut tile_buf).unwrap();
        assert_eq!(cnt, 4);
        assert!(z_min <= z_max);

        let mut quant = Vec::with_capacity(4);
        enc.header.max_z_error = 0.5;
        enc.quantize_slice(&tile_buf, f64::from(z_min), false, &mut quant).unwrap();
        assert_eq!(quant.len(), 4);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn kani_sort_quant_array_sorted() {
        let q0: u32 = kani::any();
        let q1: u32 = kani::any();
        let q2: u32 = kani::any();
        let q3: u32 = kani::any();
        let quant = [q0, q1, q2, q3];
        let mut sorted = Vec::with_capacity(4);
        sort_quant_array(&quant, &mut sorted).unwrap();
        assert_eq!(sorted.len(), 4);
        for w in sorted.windows(2) {
            assert!(w[0].0 <= w[1].0);
        }
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_encoder_try_raise_max_z_error_f32() {
        let f0: f32 = kani::any();
        let f1: f32 = kani::any();
        kani::assume(f0.is_finite() && f1.is_finite());
        kani::assume(f0 >= -100.0 && f0 <= 100.0);
        kani::assume(f1 >= -100.0 && f1 <= 100.0);
        let mut fbytes = [0u8; 8];
        fbytes[0..4].copy_from_slice(&f0.to_le_bytes());
        fbytes[4..8].copy_from_slice(&f1.to_le_bytes());

        let mut enc = Lerc2Encoder::new();
        enc.set(1, 2, 1, None).unwrap();
        enc.header.dt = DataType::Float;
        let _ = enc.try_raise_max_z_error::<f32>(&fbytes, 0.01).unwrap();
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_encoder_bitplane_guard_u8() {
        let ibytes: [u8; 4] = kani::any();
        let mut ienc = Lerc2Encoder::new();
        ienc.set(1, 2, 2, None).unwrap();
        ienc.header.dt = DataType::UChar;
        // Exercise bit-plane guard path (returns Ok(None) cleanly below BIT_PLANE_MIN_CNT).
        assert_eq!(ienc.try_bit_plane_compression(&ibytes, 0.01).unwrap(), None);
    }

    #[kani::proof]
    #[kani::unwind(8)]
    fn kani_encoder_num_bytes_tile_simple() {
        let mut enc = Lerc2Encoder::new();
        let max_z_err = if kani::any() { 0.0_f64 } else { 0.5_f64 };
        enc.header.max_z_error = max_z_err;
        enc.header.dt = DataType::UChar;
        let z_min_u8: u8 = kani::any();
        let z_max_u8: u8 = kani::any();
        kani::assume(z_min_u8 <= z_max_u8);
        let z_min = f64::from(z_min_u8);
        let z_max = f64::from(z_max_u8);
        let (nb, mode) = enc.num_bytes_tile(4, z_min, z_max, DataType::UChar, false, &[]).unwrap();
        assert!(nb >= 1);
        if z_min == 0.0 && z_max == 0.0 {
            assert_eq!(nb, 1);
            assert_eq!(mode, BlockEncodeMode::RawBinary);
        }
    }
}
