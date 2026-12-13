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

//! Security bounds, dimension checks, fallible `alloc` helpers, and bounds-checked byte reader.

#![forbid(unsafe_code)]

use alloc::vec::Vec;
use core::mem::{size_of, MaybeUninit};

use crate::error::{ErrCode, LercResult};

/// Maximum encoded or decoded bytes allowed per band (`INT_MAX`, `2 GB - 1`).
pub const MAX_BAND_BYTES: u64 = i32::MAX as u64;

/// Maximum total encoded LERC blob size across all bands (`UINT_MAX`, `4 GB - 1`).
pub const MAX_BLOB_BYTES: u64 = u32::MAX as u64;

/// Maximum width or height allowed by legacy LERC1 (`CntZImage`).
pub const LERC1_MAX_DIM: i32 = 40_000;

/// Size in bytes of `struct CntZ { float cnt, z; }` in LERC1.
pub const LERC1_CNTZ_SIZE: u64 = 8;

/// Verifies at runtime that the host CPU is little-endian (matching wire scalars).
#[inline]
pub const fn check_little_endian() -> LercResult<()> {
    check_little_endian_impl(cfg!(target_endian = "little"))
}

/// Pure helper enabling unit tests of the non-little-endian rejection path.
#[inline]
pub const fn check_little_endian_impl(is_little_endian: bool) -> LercResult<()> {
    if is_little_endian {
        Ok(())
    } else {
        Err(ErrCode::Failed)
    }
}

/// Validates LERC2 per-band dimensions and byte count against `Lerc::CheckDimensions`.
///
/// Enforces `n_rows * n_cols <= INT_MAX`, `elem_size * n_depth <= INT_MAX`,
/// `elem_size * n_depth * n_rows * n_cols <= INT_MAX`, and `usize` / `isize::MAX` safety.
/// Returns `n_depth * n_cols * n_rows` on success.
pub fn check_dimensions(
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    elem_size: usize,
) -> LercResult<usize> {
    if n_depth <= 0 || n_cols <= 0 || n_rows <= 0 || elem_size == 0 || elem_size > 8 {
        return Err(ErrCode::DimensionsTooLarge);
    }

    // With `0 < elem_size <= 8` and positive `i32` inputs, `depth_bytes` and `num_pixels` are
    // each bounded by `MAX_BAND_BYTES < 2^31`, so their intermediate `u64` product is `< 2^62`.
    let num_pixels = (n_rows as u64) * (n_cols as u64);
    let depth_u64 = n_depth as u64;
    let depth_bytes = (elem_size as u64) * depth_u64;

    if num_pixels > MAX_BAND_BYTES || depth_bytes > MAX_BAND_BYTES {
        return Err(ErrCode::DimensionsTooLarge);
    }

    let band_bytes = depth_bytes * num_pixels;
    if band_bytes > MAX_BAND_BYTES || band_bytes > isize::MAX as u64 {
        return Err(ErrCode::DimensionsTooLarge);
    }

    let num_values = depth_u64 * num_pixels;
    usize::try_from(num_values).map_err(|_| ErrCode::DimensionsTooLarge)
}

/// Validates legacy LERC1 dimensions against `CntZImage` bounds (`1..=40000` and
/// `8 * width * height <= INT_MAX`). Returns `width * height` on success.
pub fn check_lerc1_dimensions(width: i32, height: i32) -> LercResult<usize> {
    if width <= 0 || height <= 0 || width > LERC1_MAX_DIM || height > LERC1_MAX_DIM {
        return Err(ErrCode::Failed);
    }
    let num_pixels = (width as u64) * (height as u64);
    if num_pixels * LERC1_CNTZ_SIZE > MAX_BAND_BYTES {
        return Err(ErrCode::Failed);
    }
    usize::try_from(num_pixels).map_err(|_| ErrCode::Failed)
}

/// Pure-`core` IEEE-754 binary64 `floor` preserving signed zeros, infinities, and `NaN` bit
/// patterns without requiring `std`.
#[inline]
#[must_use]
pub fn floor_f64(x: f64) -> f64 {
    let bits = x.to_bits();
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    if exp >= 52 {
        return x;
    }
    if exp < 0 {
        if (bits & 0x7fff_ffff_ffff_ffff) == 0 {
            return x;
        }
        return if (bits >> 63) != 0 { -1.0 } else { 0.0 };
    }
    let frac_mask = (1u64 << (52 - exp)) - 1;
    if (bits & frac_mask) == 0 {
        return x;
    }
    let trunc = f64::from_bits(bits & !frac_mask);
    if (bits >> 63) != 0 {
        trunc - 1.0
    } else {
        trunc
    }
}

/// Pure-`core` IEEE-754 binary64 absolute value clearing the sign bit.
#[inline]
#[must_use]
pub const fn abs_f64(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & 0x7fff_ffff_ffff_ffff)
}

/// Pure-`core` IEEE-754 binary64 `round` (halfway away from zero), matching C++ `std::round`.
#[inline]
#[must_use]
pub fn round_f64(x: f64) -> f64 {
    let bits = x.to_bits();
    let sign = bits & (1u64 << 63);
    let abs_bits = bits & 0x7fff_ffff_ffff_ffff;
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    if exp >= 52 {
        return x;
    }
    if exp < 0 {
        return if abs_bits < 0x3fe0_0000_0000_0000 {
            f64::from_bits(sign)
        } else {
            f64::from_bits(sign | 0x3ff0_0000_0000_0000)
        };
    }
    let half_bit = 1u64 << (51 - exp);
    let frac_mask = (1u64 << (52 - exp)) - 1;
    let trunc = f64::from_bits(bits & !frac_mask);
    if (bits & half_bit) != 0 {
        if sign != 0 {
            trunc - 1.0
        } else {
            trunc + 1.0
        }
    } else {
        trunc
    }
}

/// Extracts `(significand_53bit, unbiased_exp)` for positive finite `f64` (`x > 0`).
#[inline]
fn normalize_pos_f64(x: f64) -> (u64, i32) {
    let bits = x.to_bits();
    let e_bits = ((bits >> 52) & 0x7ff) as i32;
    let mut sig = bits & ((1u64 << 52) - 1);
    let exp = if e_bits == 0 {
        let shift = sig.leading_zeros() as i32 - 11;
        sig <<= shift;
        1 - 1023 - shift
    } else {
        sig |= 1u64 << 52;
        e_bits - 1023
    };
    (sig, exp)
}

/// Pure-`core` exact IEEE-754 binary64 square root matching `std::sqrt` to 0 ULP.
#[must_use]
pub fn sqrt_f64(x: f64) -> f64 {
    if x.is_nan() || x == 0.0 || (x.is_infinite() && x > 0.0) {
        return x;
    }
    if x < 0.0 {
        return f64::NAN;
    }

    let (mut sig, mut exp) = normalize_pos_f64(x);
    if (exp & 1) != 0 {
        sig <<= 1;
        exp -= 1;
    }
    let exp_out = exp >> 1;

    // `S = sig * 2^54` lies in `[2^106, 2^108)`, so `q = floor(sqrt(S))` lies in `[2^53, 2^54)`.
    // Exact halfway is impossible because binary64 significands have at most 53 bits.
    let q = (u128::from(sig) << 54).isqrt();
    let mant = ((q >> 1) + (q & 1)) as u64;
    let biased_exp = (exp_out + 1023) as u64;
    f64::from_bits((biased_exp << 52) | (mant & ((1u64 << 52) - 1)))
}

/// Pure-`core` IEEE-754 binary64 base-2 logarithm (within `<= 4 ULP` of glibc `libm::log2`)
/// without requiring `std`.
#[inline]
#[must_use]
pub fn log2_f64(x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x.is_infinite() {
        return f64::INFINITY;
    }

    let (sig, mut exp) = normalize_pos_f64(x);
    let mut m = f64::from_bits((1023u64 << 52) | (sig & ((1u64 << 52) - 1)));
    if m >= core::f64::consts::SQRT_2 {
        m *= 0.5;
        exp += 1;
    }

    let y = (m - 1.0) / (m + 1.0);
    let y2 = y * y;
    // Odd Taylor polynomial on |y| <= 3 - 2*sqrt(2) ~= 0.1716; Horner evaluation avoids FMA.
    let poly = 1.0
        + y2 * (1.0 / 3.0
            + y2 * (1.0 / 5.0
                + y2 * (1.0 / 7.0
                    + y2 * (1.0 / 9.0
                        + y2 * (1.0 / 11.0
                            + y2 * (1.0 / 13.0
                                + y2 * (1.0 / 15.0 + y2 * (1.0 / 17.0 + y2 * (1.0 / 19.0)))))))));
    let log2_m = (2.0 * y * poly) * core::f64::consts::LOG2_E;
    (exp as f64) + log2_m
}

/// Safe write-only byte sink implemented for initialized `u8` and `MaybeUninit<u8>` FFI buffers.
pub trait WriteByte {
    /// Overwrites this slot with `byte` without reading prior contents.
    fn write_byte(&mut self, byte: u8);
}

impl WriteByte for u8 {
    #[inline]
    fn write_byte(&mut self, byte: u8) {
        *self = byte;
    }
}

impl WriteByte for MaybeUninit<u8> {
    #[inline]
    fn write_byte(&mut self, byte: u8) {
        self.write(byte);
    }
}

/// Safe write-only slot abstraction for initialized `T` and uninitialized `MaybeUninit<T>` slices.
pub trait WriteSlot<T> {
    /// Writes `value` into this slot without reading prior contents.
    fn write_slot(&mut self, value: T);
}

impl<T> WriteSlot<T> for T {
    #[inline]
    fn write_slot(&mut self, value: T) {
        *self = value;
    }
}

impl<T> WriteSlot<T> for MaybeUninit<T> {
    #[inline]
    fn write_slot(&mut self, value: T) {
        self.write(value);
    }
}

/// Safe mutable byte-buffer abstraction supporting both initialized `[u8]` slices and
/// uninitialized FFI destination slices (`MaybeUninit<u8>` via `OutBytes`) without `unsafe` in
/// core modules.
pub trait ByteSink {
    /// Concrete slot type exposed for write-only operations (`u8` or `MaybeUninit<u8>`).
    type Byte: WriteByte;

    /// Total length of the destination buffer in bytes.
    fn len(&self) -> usize;

    /// Returns `true` when the destination buffer is empty.
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Exposes the entire buffer as write-only byte slots without reading prior contents.
    fn as_write_bytes_mut(&mut self) -> &mut [Self::Byte];

    /// Zero-initializes `self[range]` and passes it to `f` as a mutable `&mut [u8]` slice.
    fn with_zeroed_range<R>(
        &mut self,
        range: core::ops::Range<usize>,
        f: impl FnOnce(&mut [u8]) -> LercResult<R>,
    ) -> LercResult<R>;

    /// Splits `self` at `tail_offset`, exposes `..tail_offset` as write-only `Self::Byte` slots,
    /// zero-initializes `tail_offset..tail_offset + tail_len` (leaving trailing bytes untouched),
    /// and passes both slices to `f`.
    fn with_prefix_and_zeroed_tail<R>(
        &mut self,
        tail_offset: usize,
        tail_len: usize,
        f: impl FnOnce(&mut [Self::Byte], &mut [u8]) -> LercResult<R>,
    ) -> LercResult<R>;

    /// Copies `src` into `self[offset..offset + src.len()]` without pre-zeroing other bytes.
    fn copy_from_slice_at(&mut self, offset: usize, src: &[u8]) -> LercResult<()>;

    /// Zero-initializes `self[range]`.
    fn zero_range(&mut self, range: core::ops::Range<usize>) -> LercResult<()>;
}

impl ByteSink for [u8] {
    type Byte = u8;

    #[inline]
    fn len(&self) -> usize {
        <[u8]>::len(self)
    }

    #[inline]
    fn as_write_bytes_mut(&mut self) -> &mut [u8] {
        self
    }

    fn with_zeroed_range<R>(
        &mut self,
        range: core::ops::Range<usize>,
        f: impl FnOnce(&mut [u8]) -> LercResult<R>,
    ) -> LercResult<R> {
        let sub = self.get_mut(range).ok_or(ErrCode::Failed)?;
        sub.fill(0);
        f(sub)
    }

    fn with_prefix_and_zeroed_tail<R>(
        &mut self,
        tail_offset: usize,
        tail_len: usize,
        f: impl FnOnce(&mut [u8], &mut [u8]) -> LercResult<R>,
    ) -> LercResult<R> {
        let end = tail_offset.checked_add(tail_len).ok_or(ErrCode::Failed)?;
        let active = self.get_mut(..end).ok_or(ErrCode::Failed)?;
        let (prefix, tail) = active.split_at_mut_checked(tail_offset).ok_or(ErrCode::Failed)?;
        tail.fill(0);
        f(prefix, tail)
    }

    #[inline]
    fn copy_from_slice_at(&mut self, offset: usize, src: &[u8]) -> LercResult<()> {
        let end = offset.checked_add(src.len()).ok_or(ErrCode::BufferTooSmall)?;
        let dst = self.get_mut(offset..end).ok_or(ErrCode::BufferTooSmall)?;
        dst.copy_from_slice(src);
        Ok(())
    }

    #[inline]
    fn zero_range(&mut self, range: core::ops::Range<usize>) -> LercResult<()> {
        self.get_mut(range).ok_or(ErrCode::Failed)?.fill(0);
        Ok(())
    }
}

fn check_alloc_size<T>(len: usize) -> LercResult<()> {
    let elem_size = size_of::<T>();
    if elem_size > 0 && len.checked_mul(elem_size).is_none_or(|bytes| bytes > isize::MAX as usize) {
        return Err(ErrCode::Failed);
    }
    Ok(())
}

/// Allocates a `Vec<T>` with exact capacity `cap`, mapping OOM or `isize::MAX` overflow to
/// `ErrCode::Failed`.
pub fn try_vec_with_capacity<T>(cap: usize) -> LercResult<Vec<T>> {
    check_alloc_size::<T>(cap)?;
    let mut v = Vec::new();
    v.try_reserve_exact(cap).map_err(|_| ErrCode::Failed)?;
    Ok(v)
}

/// Allocates a zero-filled `Vec<T>` fallibly, mapping OOM or size overflow to `ErrCode::Failed`.
pub fn try_vec_zeroed<T: Copy + Default>(len: usize) -> LercResult<Vec<T>> {
    try_vec_filled(len, T::default())
}

/// Clears `vec` and fallibly resizes it to `len` zeroed elements, preventing stale-element reuse.
pub fn try_resize_zeroed<T: Copy + Default>(vec: &mut Vec<T>, len: usize) -> LercResult<()> {
    check_alloc_size::<T>(len)?;
    vec.clear();
    vec.try_reserve_exact(len).map_err(|_| ErrCode::Failed)?;
    vec.resize(len, T::default());
    Ok(())
}

/// Allocates a `Vec<T>` filled with `value` fallibly, mapping OOM or overflow to
/// `ErrCode::Failed`.
pub fn try_vec_filled<T: Clone>(len: usize, value: T) -> LercResult<Vec<T>> {
    let mut v = try_vec_with_capacity(len)?;
    v.resize(len, value);
    Ok(v)
}

/// Fallibly reserves capacity for `additional` items and pushes `value`.
#[inline]
pub fn try_push<T>(vec: &mut Vec<T>, value: T) -> LercResult<()> {
    vec.try_reserve(1).map_err(|_| ErrCode::Failed)?;
    vec.push(value);
    Ok(())
}

/// Fallibly reserves capacity for `slice.len()` bytes and extends `vec`.
#[inline]
pub fn try_extend_from_slice(vec: &mut Vec<u8>, slice: &[u8]) -> LercResult<()> {
    vec.try_reserve(slice.len()).map_err(|_| ErrCode::Failed)?;
    vec.extend_from_slice(slice);
    Ok(())
}

/// Appends little-endian `i32` to `out` fallibly.
#[inline]
pub fn try_push_i32_le(out: &mut Vec<u8>, value: i32) -> LercResult<()> {
    try_extend_from_slice(out, &value.to_le_bytes())
}

/// Bounds-checked little-endian slice cursor with zero unchecked indexing.
#[derive(Copy, Clone, Debug)]
pub struct ByteReader<'buf> {
    buf: &'buf [u8],
}

impl<'buf> ByteReader<'buf> {
    /// Creates a new reader over `buf`.
    #[must_use]
    pub const fn new(buf: &'buf [u8]) -> Self {
        Self { buf }
    }

    /// Returns the number of unread bytes remaining.
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.buf.len()
    }

    /// Returns the remaining unread slice.
    #[must_use]
    pub const fn as_slice(&self) -> &'buf [u8] {
        self.buf
    }

    /// Advances past `n` bytes without copying them.
    pub fn skip(&mut self, n: usize) -> LercResult<()> {
        let _ = self.read_bytes(n)?;
        Ok(())
    }

    /// Consumes and returns a subslice of length `n`.
    pub fn read_bytes(&mut self, n: usize) -> LercResult<&'buf [u8]> {
        let Some((head, tail)) = self.buf.split_at_checked(n) else {
            return Err(ErrCode::Failed);
        };
        self.buf = tail;
        Ok(head)
    }

    /// Reads an exact fixed-size byte array `[u8; N]`.
    pub fn read_array<const N: usize>(&mut self) -> LercResult<[u8; N]> {
        let Some((chunk, tail)) = self.buf.split_first_chunk::<N>() else {
            return Err(ErrCode::Failed);
        };
        self.buf = tail;
        Ok(*chunk)
    }

    /// Reads a single `u8`.
    pub fn read_u8(&mut self) -> LercResult<u8> {
        let [b] = self.read_array::<1>()?;
        Ok(b)
    }

    /// Reads a little-endian `i16`.
    pub fn read_i16_le(&mut self) -> LercResult<i16> {
        Ok(i16::from_le_bytes(self.read_array::<2>()?))
    }

    /// Reads a little-endian `u16`.
    pub fn read_u16_le(&mut self) -> LercResult<u16> {
        Ok(u16::from_le_bytes(self.read_array::<2>()?))
    }

    /// Reads a little-endian `i32`.
    pub fn read_i32_le(&mut self) -> LercResult<i32> {
        Ok(i32::from_le_bytes(self.read_array::<4>()?))
    }

    /// Reads a little-endian `u32`.
    pub fn read_u32_le(&mut self) -> LercResult<u32> {
        Ok(u32::from_le_bytes(self.read_array::<4>()?))
    }

    /// Reads a little-endian `f32`.
    pub fn read_f32_le(&mut self) -> LercResult<f32> {
        Ok(f32::from_le_bytes(self.read_array::<4>()?))
    }

    /// Reads a little-endian `f64`.
    pub fn read_f64_le(&mut self) -> LercResult<f64> {
        Ok(f64::from_le_bytes(self.read_array::<8>()?))
    }
}

#[cfg(test)]
#[path = "limits_tests.rs"]
mod tests;
