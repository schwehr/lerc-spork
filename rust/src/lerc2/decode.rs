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

//! LERC2 v1–v6 band decoder (`Lerc2.cpp`, `Lerc.cpp::RemapNoData`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;
use core::mem::size_of;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bitmask::BitMask;
use crate::bitstuffer2;
use crate::checksum::compute_checksum_fletcher32;
use crate::error::{DataType, ErrCode, LercResult};
use crate::huffman::{Huffman, HuffmanBitDecoder};
use crate::lerc2::header::{
    data_type_used, read_header, read_mask, read_variable_data_type, ImageEncodeMode,
    Lerc2HeaderInfo, LERC2_CHECKSUM_OFFSET,
};
#[cfg(verus_keep_ghost)]
use crate::lerc2::header::spec_valid_header;
use crate::lerc2::ranges::{c_min_f64, check_min_max_equal, read_min_max_ranges};
use crate::limits::{check_dimensions, check_little_endian, floor_f64, ByteReader, WriteByte};

#[cfg_attr(verus_keep_ghost, verus_verify)]
trait Lerc2Scalar: Copy + PartialEq + 'static {
    const ZERO: Self;
    const IS_INT: bool;
    const MIN_I64: i64;
    const MAX_I64: i64;
    fn read_first(src: &[u8]) -> LercResult<Self>;
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            final(dst)@.len() == old(dst)@.len(),
    ))]
    fn write_first(self, dst: &mut [u8]) -> LercResult<()>;
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    fn write_exact(self, dst: &mut [u8]);
    fn to_f64(self) -> f64;
    fn from_f64_sat(v: f64) -> Self;
    fn from_i64_clamped(v: i64) -> Self;
    fn from_i64_trunc(v: i64) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
trait HuffByte: Lerc2Scalar {
    fn from_huff_i32(v: i32) -> Self;
    fn wrapping_add_scalar(self, rhs: Self) -> Self;
    fn to_u8_bits(self) -> u8;
    fn from_u8_bits(b: u8) -> Self;
}

macro_rules! impl_lerc2_scalar_int {
    ($ty:ty, $n:expr) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl Lerc2Scalar for $ty {
            const ZERO: Self = 0;
            const IS_INT: bool = true;
            const MIN_I64: i64 = <$ty>::MIN as i64;
            const MAX_I64: i64 = <$ty>::MAX as i64;

            #[inline]
            fn read_first(src: &[u8]) -> LercResult<Self> {
                let chunk = src.first_chunk::<$n>().ok_or(ErrCode::Failed)?;
                Ok(Self::from_le_bytes(*chunk))
            }

            #[inline]
            fn write_first(self, dst: &mut [u8]) -> LercResult<()> {
                *dst.first_chunk_mut::<$n>().ok_or(ErrCode::Failed)? = self.to_le_bytes();
                Ok(())
            }

            #[inline]
            #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
            fn write_exact(self, dst: &mut [u8]) {
                dst.copy_from_slice(&self.to_le_bytes());
            }

            #[inline]
            fn to_f64(self) -> f64 {
                self as f64
            }

            #[inline]
            fn from_f64_sat(v: f64) -> Self {
                v as Self
            }

            #[inline]
            fn from_i64_clamped(v: i64) -> Self {
                let lo = Self::MIN_I64;
                let hi = Self::MAX_I64;
                let clamped = if v < lo {
                    lo
                } else if v > hi {
                    hi
                } else {
                    v
                };
                clamped as Self
            }

            #[inline]
            fn from_i64_trunc(v: i64) -> Self {
                v as Self
            }
        }
    };
}

macro_rules! impl_lerc2_scalar_float {
    ($ty:ty, $n:expr) => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        impl Lerc2Scalar for $ty {
            const ZERO: Self = 0.0;
            const IS_INT: bool = false;
            const MIN_I64: i64 = 0;
            const MAX_I64: i64 = 0;

            #[inline]
            fn read_first(src: &[u8]) -> LercResult<Self> {
                let chunk = src.first_chunk::<$n>().ok_or(ErrCode::Failed)?;
                Ok(Self::from_le_bytes(*chunk))
            }

            #[inline]
            fn write_first(self, dst: &mut [u8]) -> LercResult<()> {
                *dst.first_chunk_mut::<$n>().ok_or(ErrCode::Failed)? = self.to_le_bytes();
                Ok(())
            }

            #[inline]
            #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
            fn write_exact(self, dst: &mut [u8]) {
                dst.copy_from_slice(&self.to_le_bytes());
            }

            #[inline]
            fn to_f64(self) -> f64 {
                self as f64
            }

            #[inline]
            fn from_f64_sat(v: f64) -> Self {
                v as Self
            }

            #[inline]
            fn from_i64_clamped(v: i64) -> Self {
                v as Self
            }

            #[inline]
            fn from_i64_trunc(v: i64) -> Self {
                v as Self
            }
        }
    };
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HuffByte for i8 {
    #[inline]
    fn from_huff_i32(v: i32) -> Self {
        v as Self
    }

    #[inline]
    fn wrapping_add_scalar(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }

    #[inline]
    fn to_u8_bits(self) -> u8 {
        self as u8
    }

    #[inline]
    fn from_u8_bits(b: u8) -> Self {
        b as Self
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl HuffByte for u8 {
    #[inline]
    fn from_huff_i32(v: i32) -> Self {
        v as Self
    }

    #[inline]
    fn wrapping_add_scalar(self, rhs: Self) -> Self {
        self.wrapping_add(rhs)
    }

    #[inline]
    fn to_u8_bits(self) -> u8 {
        self
    }

    #[inline]
    fn from_u8_bits(b: u8) -> Self {
        b
    }
}

impl_lerc2_scalar_int!(i8, 1);
impl_lerc2_scalar_int!(u8, 1);
impl_lerc2_scalar_int!(i16, 2);
impl_lerc2_scalar_int!(u16, 2);
impl_lerc2_scalar_int!(i32, 4);
impl_lerc2_scalar_int!(u32, 4);
impl_lerc2_scalar_float!(f32, 4);
impl_lerc2_scalar_float!(f64, 8);

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn read_elem<T: Lerc2Scalar>(buf: &[u8], elem_idx: usize) -> LercResult<T> {
    let off = elem_idx.checked_mul(size_of::<T>()).ok_or(ErrCode::Failed)?;
    T::read_first(buf.get(off..).ok_or(ErrCode::Failed)?)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(buf)@.len() == old(buf)@.len(),
))]
fn write_elem<T: Lerc2Scalar>(buf: &mut [u8], elem_idx: usize, val: T) -> LercResult<()> {
    let off = elem_idx.checked_mul(size_of::<T>()).ok_or(ErrCode::Failed)?;
    val.write_first(buf.get_mut(off..).ok_or(ErrCode::Failed)?)
}

/// Reusable stateful LERC2 band decoder preserving `BitMask` and tile scratch buffers across bands.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, Default)]
pub struct Lerc2Decoder {
    bit_mask: BitMask,
    z_min_vec: Vec<f64>,
    z_max_vec: Vec<f64>,
    tile_buf: Vec<u32>,
    huffman: Huffman,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Lerc2Decoder {
        pub closed spec fn inv(&self) -> bool {
            self.bit_mask.inv()
        }

        pub closed spec fn spec_bit_mask(&self) -> BitMask {
            self.bit_mask
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lerc2Decoder {
    /// Creates an empty `Lerc2Decoder`.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret.inv(),
    ))]
    pub const fn new() -> Self {
        Self {
            bit_mask: BitMask::empty(),
            z_min_vec: Vec::new(),
            z_max_vec: Vec::new(),
            tile_buf: Vec::new(),
            huffman: Huffman::new(),
        }
    }

    /// Clears the retained validity mask so this decoder can decode an unrelated blob without
    /// carrying over shared-mask state across separate blobs (`num_bytes_mask == 0`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).inv(),
    ))]
    pub fn reset(&mut self) {
        self.bit_mask = BitMask::empty();
    }

    /// Returns the most recently decoded band's validity bitmask.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            *ret == self.spec_bit_mask(),
            self.inv() ==> ret.inv(),
    ))]
    pub const fn bit_mask(&self) -> &BitMask {
        &self.bit_mask
    }

    /// Decodes one LERC2 band from `reader` into zero-initialized little-endian `dst_bytes`.
    ///
    /// Construct one `Lerc2Decoder` per blob (or call [`Lerc2Decoder::reset`] between blobs) so
    /// shared-mask state from an earlier blob cannot leak into a subsequent blob's band 0.
    /// Enforces `header.version >= 1` (`Lerc.cpp:418`), `header.dt == expected_dt` ->
    /// `ErrCode::WrongParam` (`spec/lerc_format_spec.md` §1.2), and Fletcher-32 validation over
    /// `blob[14..header.blob_size]` for `version >= 3`. Matching `Lerc2.cpp:589-694`, `reader`
    /// advances by decoded payload bytes without clamping to `header.blob_size`. Note that
    /// `mask_bytes_out` length mismatch returns `ErrCode::WrongParam`, whereas `dst_bytes` length
    /// mismatch returns `ErrCode::Failed`.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
            ret matches Ok(h) ==> spec_valid_header(h) && h.version >= 1 && h.dt == expected_dt,
    ))]
    pub fn decode_band_bytes(
        &mut self,
        reader: &mut ByteReader<'_>,
        expected_dt: DataType,
        dst_bytes: &mut [u8],
        mask_bytes_out: Option<&mut [u8]>,
    ) -> LercResult<Lerc2HeaderInfo> {
        self.decode_band_bytes_inner(reader, expected_dt, dst_bytes, mask_bytes_out, false)
    }

    /// Decodes one LERC2 band into pre-zeroed `dst_bytes` and optional write-only mask bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
            ret matches Ok(h) ==> spec_valid_header(h) && h.version >= 1 && h.dt == expected_dt,
    ))]
    pub fn decode_band_bytes_prezeroed<B: WriteByte>(
        &mut self,
        reader: &mut ByteReader<'_>,
        expected_dt: DataType,
        dst_bytes: &mut [u8],
        mask_bytes_out: Option<&mut [B]>,
    ) -> LercResult<Lerc2HeaderInfo> {
        self.decode_band_bytes_inner(reader, expected_dt, dst_bytes, mask_bytes_out, true)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
            ret matches Ok(h) ==> spec_valid_header(h) && h.version >= 1 && h.dt == expected_dt,
    ))]
    fn decode_band_bytes_inner<B: WriteByte>(
        &mut self,
        reader: &mut ByteReader<'_>,
        expected_dt: DataType,
        dst_bytes: &mut [u8],
        mask_bytes_out: Option<&mut [B]>,
        prezeroed: bool,
    ) -> LercResult<Lerc2HeaderInfo> {
        check_little_endian()?;

        let blob_start = reader.as_slice();
        let header = read_header(reader)?;
        if header.version < 1 {
            return Err(ErrCode::Failed);
        }
        if header.dt.as_u32() != expected_dt.as_u32() {
            return Err(ErrCode::WrongParam);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::error::lemma_data_type_bijection(header.dt, header.dt.spec_u32());
            crate::error::lemma_data_type_bijection(expected_dt, expected_dt.spec_u32());
        }

        let elem_size = expected_dt.size_bytes();
        let Ok(num_elems) = check_dimensions(header.n_depth, header.n_cols, header.n_rows, elem_size)
        else {
            return Err(ErrCode::Failed);
        };
        let expected_len = num_elems * elem_size;
        if dst_bytes.len() != expected_len {
            return Err(ErrCode::Failed);
        }

        let blob_size = header.blob_size as usize;
        let blob_slice = blob_start.get(..blob_size).ok_or(ErrCode::Failed)?;
        if header.version >= 3 {
            let payload = blob_slice.get(LERC2_CHECKSUM_OFFSET..).ok_or(ErrCode::Failed)?;
            if compute_checksum_fletcher32(payload) != header.checksum {
                return Err(ErrCode::Failed);
            }
        }

        read_mask(reader, &header, &mut self.bit_mask)?;
        if let Some(mask_out) = mask_bytes_out {
            self.bit_mask.write_valid_bytes(mask_out)?;
        }

        match expected_dt {
            DataType::Char => {
                self.decode_band_typed::<i8>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::UChar => {
                self.decode_band_typed::<u8>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::Short => {
                self.decode_band_typed::<i16>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::UShort => {
                self.decode_band_typed::<u16>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::Int => {
                self.decode_band_typed::<i32>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::UInt => {
                self.decode_band_typed::<u32>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::Float => {
                self.decode_band_typed::<f32>(reader, &header, dst_bytes, prezeroed)?
            }
            DataType::Double => {
                self.decode_band_typed::<f64>(reader, &header, dst_bytes, prezeroed)?
            }
        }

        Ok(header)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
            spec_valid_header(*header),
            old(self).bit_mask.spec_width() == header.n_cols as usize,
            old(self).bit_mask.spec_height() == header.n_rows as usize,
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
    ))]
    fn decode_band_typed<T: Lerc2Scalar>(
        &mut self,
        reader: &mut ByteReader<'_>,
        header: &Lerc2HeaderInfo,
        dst_bytes: &mut [u8],
        prezeroed: bool,
    ) -> LercResult<()> {
        let n_depth = header.n_depth as usize;

        if !prezeroed {
            dst_bytes.fill(0);
        }
        if header.num_valid_pixel == 0 {
            return Ok(());
        }

        if header.z_min == header.z_max {
            return self.fill_const_image::<T>(header, dst_bytes);
        }

        if header.version >= 4 {
            read_min_max_ranges(
                reader,
                header.dt,
                n_depth,
                &mut self.z_min_vec,
                &mut self.z_max_vec,
            )?;
            if check_min_max_equal(&self.z_min_vec, &self.z_max_vec) {
                return self.fill_const_image::<T>(header, dst_bytes);
            }
        }

        let read_data_one_sweep = reader.read_u8()?;
        if read_data_one_sweep != 0 {
            return self.read_data_one_sweep::<T>(reader, header, dst_bytes);
        }

        if header.try_huffman_int() || header.try_huffman_flt() {
            let mode_byte = reader.read_u8()?;
            let mode = ImageEncodeMode::from_u8(mode_byte).ok_or(ErrCode::Failed)?;
            if (mode_byte > 2 && header.version < 6) || (mode_byte > 1 && header.version < 4) {
                return Err(ErrCode::Failed);
            }

            match mode {
                ImageEncodeMode::Tiling => {}
                ImageEncodeMode::DeltaHuffman | ImageEncodeMode::Huffman => {
                    return match header.dt {
                        DataType::Char if header.try_huffman_int() => {
                            self.decode_huffman::<i8>(reader, header, mode, dst_bytes)
                        }
                        DataType::UChar if header.try_huffman_int() => {
                            self.decode_huffman::<u8>(reader, header, mode, dst_bytes)
                        }
                        _ => Err(ErrCode::Failed),
                    };
                }
                ImageEncodeMode::DeltaDeltaHuffman => {
                    if !header.try_huffman_flt() {
                        return Err(ErrCode::Failed);
                    }
                    let is_double = header.dt == DataType::Double;
                    return crate::fpl::LosslessFpCompression::decode_huffman_flt(
                        reader,
                        dst_bytes,
                        is_double,
                        header.n_cols as usize,
                        header.n_rows as usize,
                        header.n_depth as usize,
                    );
                }
            }
        }

        self.read_tiles::<T>(reader, header, dst_bytes)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            spec_valid_header(*header),
        ensures
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
    ))]
    fn fill_const_image<T: Lerc2Scalar>(
        &self,
        header: &Lerc2HeaderInfo,
        dst_bytes: &mut [u8],
    ) -> LercResult<()> {
        let n_pix = (header.n_cols as usize).checked_mul(header.n_rows as usize).ok_or(ErrCode::Failed)?;
        let n_depth = header.n_depth as usize;

        if n_depth == 1 {
            let z0 = T::from_f64_sat(header.z_min);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.inv(),
                    dst_bytes@.len() == old(dst_bytes)@.len(),
            ))]
            for k in 0..n_pix {
                if self.bit_mask.is_valid(k) {
                    write_elem(dst_bytes, k, z0)?;
                }
            }
            return Ok(());
        }

        let z0 = T::from_f64_sat(header.z_min);
        let per_depth_diff = header.z_min != header.z_max;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                dst_bytes@.len() == old(dst_bytes)@.len(),
        ))]
        for k in 0..n_pix {
            if self.bit_mask.is_valid(k) {
                let base = k.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        dst_bytes@.len() == old(dst_bytes)@.len(),
                ))]
                for m in 0..n_depth {
                    let val = if per_depth_diff {
                        let zm = *self.z_min_vec.get(m).ok_or(ErrCode::Failed)?;
                        T::from_f64_sat(zm)
                    } else {
                        z0
                    };
                    let idx = base.checked_add(m).ok_or(ErrCode::Failed)?;
                    write_elem(dst_bytes, idx, val)?;
                }
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            spec_valid_header(*header),
        ensures
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
    ))]
    fn read_data_one_sweep<T: Lerc2Scalar>(
        &self,
        reader: &mut ByteReader<'_>,
        header: &Lerc2HeaderInfo,
        dst_bytes: &mut [u8],
    ) -> LercResult<()> {
        let n_pix = (header.n_cols as usize).checked_mul(header.n_rows as usize).ok_or(ErrCode::Failed)?;
        let n_depth = header.n_depth as usize;
        let pixel_bytes = n_depth.checked_mul(size_of::<T>()).ok_or(ErrCode::Failed)?;
        let n_valid = self.bit_mask.count_valid_bits();
        let total_bytes = n_valid.checked_mul(pixel_bytes).ok_or(ErrCode::Failed)?;
        let raw = reader.read_bytes(total_bytes)?;
        let mut src_off = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                dst_bytes@.len() == old(dst_bytes)@.len(),
        ))]
        for k in 0..n_pix {
            if self.bit_mask.is_valid(k) {
                let src_end = src_off.checked_add(pixel_bytes).ok_or(ErrCode::Failed)?;
                let src = raw.get(src_off..src_end).ok_or(ErrCode::Failed)?;
                src_off = src_end;
                let dst_start = k.checked_mul(pixel_bytes).ok_or(ErrCode::Failed)?;
                let dst_end = dst_start.checked_add(pixel_bytes).ok_or(ErrCode::Failed)?;
                let dst = dst_bytes.get_mut(dst_start..dst_end).ok_or(ErrCode::Failed)?;
                dst.copy_from_slice(src);
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
            spec_valid_header(*header),
            old(self).bit_mask.spec_width() == header.n_cols as usize,
            old(self).bit_mask.spec_height() == header.n_rows as usize,
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
    ))]
    fn decode_huffman<T: HuffByte>(
        &mut self,
        reader: &mut ByteReader<'_>,
        header: &Lerc2HeaderInfo,
        mode: ImageEncodeMode,
        dst_bytes: &mut [u8],
    ) -> LercResult<()> {
        self.huffman.read_code_table(reader, header.version)?;
        let _ = self.huffman.build_tree_from_codes()?;

        let offset = if header.dt == DataType::Char { 128i32 } else { 0 };
        let height = header.n_rows as usize;
        let width = header.n_cols as usize;
        let n_depth = header.n_depth as usize;
        let n_pix = width.checked_mul(height).ok_or(ErrCode::Failed)?;
        let all_valid = (header.num_valid_pixel as usize) == n_pix;
        let total_elems = n_pix.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
        if dst_bytes.len() < total_elems {
            return Err(ErrCode::Failed);
        }
        let mut dec = HuffmanBitDecoder::new(&self.huffman, reader)?;

        match mode {
            ImageEncodeMode::DeltaHuffman if all_valid && (n_depth == 1 || n_depth == 3) => {
                let dst = dst_bytes.get_mut(..total_elems).ok_or(ErrCode::Failed)?;
                dec.decode_delta_all_valid(dst, width, height, n_depth, offset)?;
            }
            ImageEncodeMode::DeltaHuffman if all_valid => {
                let row_stride = width.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        dec.inv(),
                        dst_bytes@.len() == old(dst_bytes)@.len(),
                        width >= 1,
                ))]
                for i_depth in 0..n_depth {
                    let mut prev_val = T::ZERO;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            self.inv(),
                            dec.inv(),
                            dst_bytes@.len() == old(dst_bytes)@.len(),
                            width >= 1,
                    ))]
                    for i in 0..height {
                        let row_base = i.checked_mul(row_stride).ok_or(ErrCode::Failed)?;
                        let row_start = row_base.checked_add(i_depth).ok_or(ErrCode::Failed)?;
                        let ref_val = if i > 0 {
                            let prev_pos = row_start.checked_sub(row_stride).ok_or(ErrCode::Failed)?;
                            let top_byte = *dst_bytes.get(prev_pos).ok_or(ErrCode::Failed)?;
                            T::from_u8_bits(top_byte)
                        } else {
                            prev_val
                        };
                        let first_sym = dec.decode_next()? as i32;
                        let first_dec =
                            T::from_huff_i32(first_sym.wrapping_sub(offset)).wrapping_add_scalar(ref_val);
                        let first_slot = dst_bytes.get_mut(row_start).ok_or(ErrCode::Failed)?;
                        *first_slot = first_dec.to_u8_bits();
                        prev_val = first_dec;

                        let mut j = 1usize;
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                self.inv(),
                                dec.inv(),
                                dst_bytes@.len() == old(dst_bytes)@.len(),
                                1 <= j && j <= width,
                            decreases width - j,
                        ))]
                        while j < width {
                            let off = j.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                            let pos = row_start.checked_add(off).ok_or(ErrCode::Failed)?;
                            let val = dec.decode_next()? as i32;
                            prev_val = T::from_huff_i32(val.wrapping_sub(offset))
                                .wrapping_add_scalar(prev_val);
                            let slot = dst_bytes.get_mut(pos).ok_or(ErrCode::Failed)?;
                            *slot = prev_val.to_u8_bits();
                            j += 1;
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
                        n_pix == (width as int) * (height as int),
                        dec.inv(),
                        dst_bytes@.len() == old(dst_bytes)@.len(),
                ))]
                for i_depth in 0..n_depth {
                    let mut prev_val = T::ZERO;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            self.inv(),
                            self.bit_mask.spec_width() == width,
                            self.bit_mask.spec_height() == height,
                            n_pix == (width as int) * (height as int),
                            dec.inv(),
                            dst_bytes@.len() == old(dst_bytes)@.len(),
                    ))]
                    for i in 0..height {
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                self.inv(),
                                self.bit_mask.spec_width() == width,
                                self.bit_mask.spec_height() == height,
                                n_pix == (width as int) * (height as int),
                                i < height,
                                dec.inv(),
                                dst_bytes@.len() == old(dst_bytes)@.len(),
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
                            let val = dec.decode_next()? as i32;
                            let base = T::from_huff_i32(val.wrapping_sub(offset));
                            let m_base = k.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                            let m = m_base.checked_add(i_depth).ok_or(ErrCode::Failed)?;
                            let ref_val = if j > 0 && self.bit_mask.is_valid_in_bounds(k - 1) {
                                prev_val
                            } else if i > 0 && self.bit_mask.is_valid_in_bounds(k - width) {
                                let stride = width.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                                let up = m.checked_sub(stride).ok_or(ErrCode::Failed)?;
                                T::from_u8_bits(*dst_bytes.get(up).ok_or(ErrCode::Failed)?)
                            } else {
                                prev_val
                            };
                            let decoded = base.wrapping_add_scalar(ref_val);
                            *dst_bytes.get_mut(m).ok_or(ErrCode::Failed)? = decoded.to_u8_bits();
                            prev_val = decoded;
                        }
                    }
                }
            }
            _ if all_valid => {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        dec.inv(),
                        dst_bytes@.len() == old(dst_bytes)@.len(),
                ))]
                for pos in 0..total_elems {
                    let val = dec.decode_next()? as i32;
                    let slot = dst_bytes.get_mut(pos).ok_or(ErrCode::Failed)?;
                    *slot = T::from_huff_i32(val.wrapping_sub(offset)).to_u8_bits();
                }
            }
            _ => {
                // ImageEncodeMode::Huffman
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        self.bit_mask.spec_width() == width,
                        self.bit_mask.spec_height() == height,
                        n_pix == (width as int) * (height as int),
                        dec.inv(),
                        dst_bytes@.len() == old(dst_bytes)@.len(),
                ))]
                for k in 0..n_pix {
                    if !self.bit_mask.is_valid_in_bounds(k) {
                        continue;
                    }
                    let row_base = k.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            self.inv(),
                            dec.inv(),
                            dst_bytes@.len() == old(dst_bytes)@.len(),
                    ))]
                    for m in 0..n_depth {
                        let pos = row_base.checked_add(m).ok_or(ErrCode::Failed)?;
                        let val = dec.decode_next()? as i32;
                        let slot = dst_bytes.get_mut(pos).ok_or(ErrCode::Failed)?;
                        *slot = T::from_huff_i32(val.wrapping_sub(offset)).to_u8_bits();
                    }
                }
            }
        }

        dec.finish_lerc2(reader)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
            spec_valid_header(*header),
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
    ))]
    fn read_tiles<T: Lerc2Scalar>(
        &mut self,
        reader: &mut ByteReader<'_>,
        header: &Lerc2HeaderInfo,
        dst_bytes: &mut [u8],
    ) -> LercResult<()> {
        let mb_size = header.micro_block_size as usize;
        let n_rows = header.n_rows as usize;
        let n_cols = header.n_cols as usize;
        let n_depth = header.n_depth as usize;

        let num_tiles_vert = n_rows.div_ceil(mb_size);
        let num_tiles_hori = n_cols.div_ceil(mb_size);

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(),
                spec_valid_header(*header),
                dst_bytes@.len() == old(dst_bytes)@.len(),
                1 <= mb_size && mb_size <= 32,
                n_rows == header.n_rows as usize && n_cols == header.n_cols as usize,
                num_tiles_vert as int == (n_rows as int) / (mb_size as int)
                    + (if (n_rows as int) % (mb_size as int) > 0 { 1int } else { 0int }),
                num_tiles_hori as int == (n_cols as int) / (mb_size as int)
                    + (if (n_cols as int) % (mb_size as int) > 0 { 1int } else { 0int }),
        ))]
        for i_tile in 0..num_tiles_vert {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((i_tile as int) * (mb_size as int) < n_rows as int) by (nonlinear_arith)
                    requires
                        i_tile < num_tiles_vert,
                        mb_size > 0,
                        num_tiles_vert as int == (n_rows as int) / (mb_size as int)
                            + (if (n_rows as int) % (mb_size as int) > 0 { 1int } else { 0int });
            }
            let i0 = i_tile.checked_mul(mb_size).ok_or(ErrCode::Failed)?;
            let i1 = i0.saturating_add(mb_size).min(n_rows);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.inv(),
                    spec_valid_header(*header),
                    dst_bytes@.len() == old(dst_bytes)@.len(),
                    1 <= mb_size && mb_size <= 32,
                    n_rows == header.n_rows as usize && n_cols == header.n_cols as usize,
                    num_tiles_hori as int == (n_cols as int) / (mb_size as int)
                        + (if (n_cols as int) % (mb_size as int) > 0 { 1int } else { 0int }),
                    i0 <= i1 && i1 <= n_rows,
            ))]
            for j_tile in 0..num_tiles_hori {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((j_tile as int) * (mb_size as int) < n_cols as int) by (nonlinear_arith)
                        requires
                            j_tile < num_tiles_hori,
                            mb_size > 0,
                            num_tiles_hori as int == (n_cols as int) / (mb_size as int)
                                + (if (n_cols as int) % (mb_size as int) > 0 { 1int } else { 0int });
                }
                let j0 = j_tile.checked_mul(mb_size).ok_or(ErrCode::Failed)?;
                let j1 = j0.saturating_add(mb_size).min(n_cols);
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        self.inv(),
                        spec_valid_header(*header),
                        dst_bytes@.len() == old(dst_bytes)@.len(),
                        n_rows == header.n_rows as usize && n_cols == header.n_cols as usize,
                        i0 <= i1 && i1 <= n_rows,
                        j0 <= j1 && j1 <= n_cols,
                ))]
                for i_depth in 0..n_depth {
                    self.read_tile::<T>(reader, header, dst_bytes, i0, i1, j0, j1, i_depth)?;
                }
            }
        }

        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            old(self).inv(),
            spec_valid_header(*header),
            i0 <= i1 && i1 <= header.n_rows as usize,
            j0 <= j1 && j1 <= header.n_cols as usize,
        ensures
            final(self).inv(),
            final(dst_bytes)@.len() == old(dst_bytes)@.len(),
    ))]
    fn read_tile<T: Lerc2Scalar>(
        &mut self,
        reader: &mut ByteReader<'_>,
        header: &Lerc2HeaderInfo,
        dst_bytes: &mut [u8],
        i0: usize,
        i1: usize,
        j0: usize,
        j1: usize,
        i_depth: usize,
    ) -> LercResult<()> {
        let compr_flag = reader.read_u8()?;
        let b_diff_enc = header.version >= 5 && (compr_flag & 4) != 0;
        let pattern: u8 = if header.version >= 5 { 14 } else { 15 };

        if ((compr_flag >> 2) & pattern) != (((j0 >> 3) as u8) & pattern) {
            return Err(ErrCode::Failed);
        }
        if b_diff_enc && i_depth == 0 {
            return Err(ErrCode::Failed);
        }

        let n_cols = header.n_cols as usize;
        let n_depth = header.n_depth as usize;
        let bits67 = compr_flag >> 6;
        let mode = compr_flag & 3;

        if mode == 2 {
            for i in i0..i1 {
                for j in j0..j1 {
                    let k = i * n_cols + j;
                    if self.bit_mask.is_valid(k) {
                        let m = k * n_depth + i_depth;
                        let val =
                            if b_diff_enc { read_elem::<T>(dst_bytes, m - 1)? } else { T::ZERO };
                        write_elem(dst_bytes, m, val)?;
                    }
                }
            }
            return Ok(());
        }

        if mode == 0 {
            if b_diff_enc {
                return Err(ErrCode::Failed);
            }
            for i in i0..i1 {
                for j in j0..j1 {
                    let k = i * n_cols + j;
                    if self.bit_mask.is_valid(k) {
                        let val = T::read_first(reader.read_bytes(size_of::<T>())?)?;
                        write_elem(dst_bytes, k * n_depth + i_depth, val)?;
                    }
                }
            }
            return Ok(());
        }

        let base_dt = if b_diff_enc && header.dt.is_int() { DataType::Int } else { header.dt };
        let dt_used = data_type_used(base_dt, bits67).ok_or(ErrCode::Failed)?;
        let offset = read_variable_data_type(reader, dt_used)?;
        let z_max = if header.version >= 4 && n_depth > 1 {
            *self.z_max_vec.get(i_depth).ok_or(ErrCode::Failed)?
        } else {
            header.z_max
        };

        if mode == 3 {
            let const_val = T::from_f64_sat(offset);
            for i in i0..i1 {
                for j in j0..j1 {
                    let k = i * n_cols + j;
                    if self.bit_mask.is_valid(k) {
                        let m = k * n_depth + i_depth;
                        let val = if b_diff_enc {
                            let prev = read_elem::<T>(dst_bytes, m - 1)?.to_f64();
                            T::from_f64_sat(c_min_f64(offset + prev, z_max))
                        } else {
                            const_val
                        };
                        write_elem(dst_bytes, m, val)?;
                    }
                }
            }
            return Ok(());
        }

        let max_element_count = (i1 - i0) * (j1 - j0);
        let max_possible_code = bitstuffer2::decode_into(
            reader,
            &mut self.tile_buf,
            max_element_count,
            header.version,
        )?;

        let inv_scale = 2.0 * header.max_z_error;
        let all_valid_tile = self.tile_buf.len() == max_element_count;
        let tile_w = j1 - j0;
        let elem_bytes = size_of::<T>();

        let can_int_fast = T::IS_INT
            && !b_diff_enc
            && inv_scale.is_finite()
            && (1.0..=1_048_576.0).contains(&inv_scale)
            && floor_f64(inv_scale) == inv_scale
            && offset.is_finite()
            && floor_f64(offset) == offset
            && (-4_294_967_296.0..=4_294_967_296.0).contains(&offset)
            && z_max.is_finite()
            && floor_f64(z_max) == z_max
            && (((i64::MIN / 2) as f64)..=((i64::MAX / 2) as f64)).contains(&z_max);

        if all_valid_tile && !b_diff_enc {
            let codes_slice = self.tile_buf.get(..max_element_count).ok_or(ErrCode::Failed)?;
            let mut codes_rows = codes_slice.chunks_exact(tile_w);

            if n_depth == 1 {
                let row_bytes = tile_w * elem_bytes;
                if can_int_fast {
                    let offset_i64 = offset as i64;
                    let scale_i64 = inv_scale as i64;
                    let z_max_i64 = z_max as i64;
                    let in_type_bounds = offset_i64 >= T::MIN_I64
                        && z_max_i64 >= T::MIN_I64
                        && z_max_i64 <= T::MAX_I64;
                    let no_z_max_clamp = offset_i64
                        .checked_add(i64::from(max_possible_code).saturating_mul(scale_i64))
                        .is_some_and(|hi| hi <= z_max_i64);

                    if in_type_bounds && no_z_max_clamp && scale_i64 == 1 {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * elem_bytes;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            for (dst_slot, &code) in
                                dst_row.chunks_exact_mut(elem_bytes).zip(codes_row)
                            {
                                T::from_i64_trunc(offset_i64.wrapping_add(i64::from(code)))
                                    .write_exact(dst_slot);
                            }
                        }
                    } else if in_type_bounds && no_z_max_clamp {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * elem_bytes;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            for (dst_slot, &code) in
                                dst_row.chunks_exact_mut(elem_bytes).zip(codes_row)
                            {
                                T::from_i64_trunc(
                                    offset_i64
                                        .wrapping_add(i64::from(code).wrapping_mul(scale_i64)),
                                )
                                .write_exact(dst_slot);
                            }
                        }
                    } else if in_type_bounds {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * elem_bytes;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            for (dst_slot, &code) in
                                dst_row.chunks_exact_mut(elem_bytes).zip(codes_row)
                            {
                                let z = offset_i64
                                    .wrapping_add(i64::from(code).wrapping_mul(scale_i64));
                                T::from_i64_trunc(z.min(z_max_i64)).write_exact(dst_slot);
                            }
                        }
                    } else {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * elem_bytes;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            for (dst_slot, &code) in
                                dst_row.chunks_exact_mut(elem_bytes).zip(codes_row)
                            {
                                let z = offset_i64
                                    .wrapping_add(i64::from(code).wrapping_mul(scale_i64));
                                T::from_i64_clamped(z.min(z_max_i64)).write_exact(dst_slot);
                            }
                        }
                    }
                    return Ok(());
                }

                let no_float_clamp = offset.is_finite()
                    && inv_scale.is_finite()
                    && inv_scale >= 0.0
                    && z_max.is_finite()
                    && (offset + f64::from(max_possible_code) * inv_scale) <= z_max;
                if no_float_clamp {
                    for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                        let r_start = (i * n_cols + j0) * elem_bytes;
                        let dst_row = dst_bytes
                            .get_mut(r_start..r_start + row_bytes)
                            .ok_or(ErrCode::Failed)?;
                        for (dst_slot, &code) in dst_row.chunks_exact_mut(elem_bytes).zip(codes_row)
                        {
                            // Non-FMA oracle: keep multiplication and addition separate.
                            T::from_f64_sat(offset + f64::from(code) * inv_scale)
                                .write_exact(dst_slot);
                        }
                    }
                } else {
                    for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                        let r_start = (i * n_cols + j0) * elem_bytes;
                        let dst_row = dst_bytes
                            .get_mut(r_start..r_start + row_bytes)
                            .ok_or(ErrCode::Failed)?;
                        for (dst_slot, &code) in dst_row.chunks_exact_mut(elem_bytes).zip(codes_row)
                        {
                            // Non-FMA oracle: keep multiplication and addition separate.
                            let z = offset + f64::from(code) * inv_scale;
                            T::from_f64_sat(c_min_f64(z, z_max)).write_exact(dst_slot);
                        }
                    }
                }
                return Ok(());
            }

            let pix_bytes = n_depth * elem_bytes;
            let row_bytes = tile_w * pix_bytes;
            if n_depth == 3 && can_int_fast && elem_bytes == 1 {
                let offset_i64 = offset as i64;
                let scale_i64 = inv_scale as i64;
                let z_max_i64 = z_max as i64;
                let no_z_max_clamp = offset_i64 >= T::MIN_I64
                    && z_max_i64 <= T::MAX_I64
                    && offset_i64
                        .checked_add(i64::from(max_possible_code).saturating_mul(scale_i64))
                        .is_some_and(|hi| hi <= z_max_i64);
                match i_depth {
                    0 => {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * 3;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            let (pix_chunks, _) = dst_row.as_chunks_mut::<3>();
                            for ([s0, _, _], &code) in pix_chunks.iter_mut().zip(codes_row) {
                                let z = offset_i64
                                    .wrapping_add(i64::from(code).wrapping_mul(scale_i64));
                                let v = if no_z_max_clamp {
                                    T::from_i64_trunc(z)
                                } else {
                                    T::from_i64_clamped(z.min(z_max_i64))
                                };
                                v.write_exact(core::slice::from_mut(s0));
                            }
                        }
                    }
                    1 => {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * 3;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            let (pix_chunks, _) = dst_row.as_chunks_mut::<3>();
                            for ([_, s1, _], &code) in pix_chunks.iter_mut().zip(codes_row) {
                                let z = offset_i64
                                    .wrapping_add(i64::from(code).wrapping_mul(scale_i64));
                                let v = if no_z_max_clamp {
                                    T::from_i64_trunc(z)
                                } else {
                                    T::from_i64_clamped(z.min(z_max_i64))
                                };
                                v.write_exact(core::slice::from_mut(s1));
                            }
                        }
                    }
                    _ => {
                        for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                            let r_start = (i * n_cols + j0) * 3;
                            let dst_row = dst_bytes
                                .get_mut(r_start..r_start + row_bytes)
                                .ok_or(ErrCode::Failed)?;
                            let (pix_chunks, _) = dst_row.as_chunks_mut::<3>();
                            for ([_, _, s2], &code) in pix_chunks.iter_mut().zip(codes_row) {
                                let z = offset_i64
                                    .wrapping_add(i64::from(code).wrapping_mul(scale_i64));
                                let v = if no_z_max_clamp {
                                    T::from_i64_trunc(z)
                                } else {
                                    T::from_i64_clamped(z.min(z_max_i64))
                                };
                                v.write_exact(core::slice::from_mut(s2));
                            }
                        }
                    }
                }
                return Ok(());
            }
            let depth_off = i_depth * elem_bytes;
            for (i, codes_row) in (i0..i1).zip(codes_rows.by_ref()) {
                let r_start = (i * n_cols + j0) * pix_bytes;
                let dst_row =
                    dst_bytes.get_mut(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                for (pix_slot, &code) in dst_row.chunks_exact_mut(pix_bytes).zip(codes_row) {
                    if let Some(dst_slot) = pix_slot.get_mut(depth_off..depth_off + elem_bytes) {
                        // Non-FMA oracle: keep multiplication and addition separate.
                        let z = offset + f64::from(code) * inv_scale;
                        T::from_f64_sat(c_min_f64(z, z_max)).write_exact(dst_slot);
                    }
                }
            }
            return Ok(());
        }

        if !b_diff_enc && n_depth == 1 {
            let row_bytes = tile_w * elem_bytes;
            let mut src_iter = self.tile_buf.iter().copied();
            if can_int_fast {
                let offset_i64 = offset as i64;
                let scale_i64 = inv_scale as i64;
                let z_max_i64 = z_max as i64;
                for i in i0..i1 {
                    let r_start = (i * n_cols + j0) * elem_bytes;
                    let dst_row =
                        dst_bytes.get_mut(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                    let k_base = i * n_cols + j0;
                    for (j_off, dst_slot) in dst_row.chunks_exact_mut(elem_bytes).enumerate() {
                        if self.bit_mask.is_valid_in_bounds(k_base + j_off) {
                            let code = src_iter.next().ok_or(ErrCode::Failed)?;
                            let z =
                                offset_i64.wrapping_add(i64::from(code).wrapping_mul(scale_i64));
                            T::from_i64_clamped(z.min(z_max_i64)).write_exact(dst_slot);
                        }
                    }
                }
            } else {
                for i in i0..i1 {
                    let r_start = (i * n_cols + j0) * elem_bytes;
                    let dst_row =
                        dst_bytes.get_mut(r_start..r_start + row_bytes).ok_or(ErrCode::Failed)?;
                    let k_base = i * n_cols + j0;
                    for (j_off, dst_slot) in dst_row.chunks_exact_mut(elem_bytes).enumerate() {
                        if self.bit_mask.is_valid_in_bounds(k_base + j_off) {
                            let code = src_iter.next().ok_or(ErrCode::Failed)?;
                            // Non-FMA oracle: keep multiplication and addition separate.
                            let z = offset + f64::from(code) * inv_scale;
                            T::from_f64_sat(c_min_f64(z, z_max)).write_exact(dst_slot);
                        }
                    }
                }
            }
            return Ok(());
        }

        let mut src_iter = self.tile_buf.iter().copied();
        for i in i0..i1 {
            for j in j0..j1 {
                let k = i * n_cols + j;
                if all_valid_tile || self.bit_mask.is_valid_in_bounds(k) {
                    let code = src_iter.next().ok_or(ErrCode::Failed)?;
                    let m = k * n_depth + i_depth;
                    // Non-FMA oracle: keep multiplication and addition separate.
                    let base = offset + f64::from(code) * inv_scale;
                    let z = if b_diff_enc {
                        base + read_elem::<T>(dst_bytes, m - 1)?.to_f64()
                    } else {
                        base
                    };
                    write_elem(dst_bytes, m, T::from_f64_sat(c_min_f64(z, z_max)))?;
                }
            }
        }

        Ok(())
    }
}

/// Remaps temporary 4D `noDataVal` pixels back to `noDataValOrig` (`Lerc::RemapNoData`, `Lerc.cpp:1050-1079`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        bit_mask.inv(),
    ensures
        final(dst_bytes)@.len() == old(dst_bytes)@.len(),
))]
pub fn remap_no_data_bytes(
    dst_bytes: &mut [u8],
    bit_mask: &BitMask,
    header: &Lerc2HeaderInfo,
) -> LercResult<()> {
    match header.dt {
        DataType::Char => remap_no_data_typed::<i8>(dst_bytes, bit_mask, header),
        DataType::UChar => remap_no_data_typed::<u8>(dst_bytes, bit_mask, header),
        DataType::Short => remap_no_data_typed::<i16>(dst_bytes, bit_mask, header),
        DataType::UShort => remap_no_data_typed::<u16>(dst_bytes, bit_mask, header),
        DataType::Int => remap_no_data_typed::<i32>(dst_bytes, bit_mask, header),
        DataType::UInt => remap_no_data_typed::<u32>(dst_bytes, bit_mask, header),
        DataType::Float => remap_no_data_typed::<f32>(dst_bytes, bit_mask, header),
        DataType::Double => remap_no_data_typed::<f64>(dst_bytes, bit_mask, header),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        bit_mask.inv(),
    ensures
        final(dst_bytes)@.len() == old(dst_bytes)@.len(),
))]
fn remap_no_data_typed<T: Lerc2Scalar>(
    dst_bytes: &mut [u8],
    bit_mask: &BitMask,
    header: &Lerc2HeaderInfo,
) -> LercResult<()> {
    let elem_size = size_of::<T>();
    let Ok(num_elems) = check_dimensions(header.n_depth, header.n_cols, header.n_rows, elem_size)
    else {
        return Err(ErrCode::Failed);
    };
    if dst_bytes.len() != num_elems * elem_size {
        return Err(ErrCode::Failed);
    }
    let n_cols = header.n_cols as usize;
    let n_rows = header.n_rows as usize;
    let n_depth = header.n_depth as usize;

    let old_nd = T::from_f64_sat(header.no_data_val);
    let new_nd = T::from_f64_sat(header.no_data_val_orig);
    if old_nd == new_nd {
        return Ok(());
    }

    let n_pix = n_cols.checked_mul(n_rows).ok_or(ErrCode::Failed)?;
    let use_mask = bit_mask.width() == n_cols && bit_mask.height() == n_rows;
    if !use_mask || (header.num_valid_pixel >= 0 && header.num_valid_pixel as usize == n_pix) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                dst_bytes@.len() == old(dst_bytes)@.len(),
        ))]
        for idx in 0..num_elems {
            if read_elem::<T>(dst_bytes, idx)? == old_nd {
                write_elem(dst_bytes, idx, new_nd)?;
            }
        }
        return Ok(());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bit_mask.inv(),
            bit_mask.spec_width() == n_cols && bit_mask.spec_height() == n_rows,
            n_pix == (n_cols as int) * (n_rows as int),
            dst_bytes@.len() == old(dst_bytes)@.len(),
    ))]
    for k in 0..n_pix {
        if bit_mask.is_valid_in_bounds(k) {
            let base = k.checked_mul(n_depth).ok_or(ErrCode::Failed)?;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    dst_bytes@.len() == old(dst_bytes)@.len(),
            ))]
            for m in 0..n_depth {
                let idx = base.checked_add(m).ok_or(ErrCode::Failed)?;
                if read_elem::<T>(dst_bytes, idx)? == old_nd {
                    write_elem(dst_bytes, idx, new_nd)?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "decode_tests.rs"]
mod tests;
