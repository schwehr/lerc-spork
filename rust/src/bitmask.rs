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

//! Packed MSB-first pixel validity bitmask matching `BitMask` and `Lerc::MasksDiffer`.

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::error::{ErrCode, LercResult};
use crate::limits::{
    try_extend_from_slice, try_vec_filled, try_vec_with_capacity, try_vec_zeroed, WriteByte,
};

/// Packed MSB-first binary validity mask (`width * height` bits).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BitMask {
    bits: Vec<u8>,
    width: usize,
    height: usize,
}

impl BitMask {
    /// Returns an empty `0 x 0` bitmask with zero allocation.
    #[must_use]
    pub const fn empty() -> Self {
        Self { bits: Vec::new(), width: 0, height: 0 }
    }

    /// Returns the packed byte length `(width * height + 7) >> 3`.
    pub fn packed_len(width: usize, height: usize) -> LercResult<usize> {
        let num_pixels = width.checked_mul(height).ok_or(ErrCode::DimensionsTooLarge)?;
        num_pixels.checked_add(7).map(|n| n >> 3).ok_or(ErrCode::DimensionsTooLarge)
    }

    /// Allocates a bitmask of `width x height` pixels with all bits set invalid (`0`).
    pub fn try_new_zeroed(width: usize, height: usize) -> LercResult<Self> {
        let len = Self::packed_len(width, height)?;
        Ok(Self { bits: try_vec_zeroed(len)?, width, height })
    }

    /// Allocates a bitmask of `width x height` pixels with all bytes set to `0xFF`.
    ///
    /// Note that unused trailing bits in the final byte are also `1`, matching
    /// `BitMask::SetAllValid()` (`BitMask.h:59`).
    pub fn try_new_all_valid(width: usize, height: usize) -> LercResult<Self> {
        let len = Self::packed_len(width, height)?;
        Ok(Self { bits: try_vec_filled(len, 0xFF)?, width, height })
    }

    /// Allocates a packed copy fallibly, returning `ErrCode::Failed` on OOM.
    pub fn try_clone(&self) -> LercResult<Self> {
        let mut bits = try_vec_with_capacity::<u8>(self.bits.len())?;
        try_extend_from_slice(&mut bits, &self.bits)?;
        Self::from_packed(bits, self.width, self.height)
    }

    /// Wraps an already-allocated packed buffer after validating its exact byte length.
    pub fn from_packed(bits: Vec<u8>, width: usize, height: usize) -> LercResult<Self> {
        let expected_len = Self::packed_len(width, height)?;
        if bits.len() != expected_len {
            return Err(ErrCode::Failed);
        }
        Ok(Self { bits, width, height })
    }

    /// Builds a packed bitmask from caller validity bytes (non-zero = valid, `0` = invalid).
    ///
    /// Trailing unused bits in the final byte stay `1` (`0xFF` initialization), matching
    /// `Lerc.cpp:970`.
    pub fn from_valid_bytes(valid_bytes: &[u8], width: usize, height: usize) -> LercResult<Self> {
        let num_pixels = width.checked_mul(height).ok_or(ErrCode::DimensionsTooLarge)?;
        let valid_slice = valid_bytes.get(..num_pixels).ok_or(ErrCode::WrongParam)?;
        let mut mask = Self::try_new_all_valid(width, height)?;
        let (chunks, rem) = valid_slice.as_chunks::<8>();
        for (dst, &[v0, v1, v2, v3, v4, v5, v6, v7]) in mask.bits.iter_mut().zip(chunks.iter()) {
            let mut b = 0xFFu8;
            if v0 == 0 {
                b &= !0x80;
            }
            if v1 == 0 {
                b &= !0x40;
            }
            if v2 == 0 {
                b &= !0x20;
            }
            if v3 == 0 {
                b &= !0x10;
            }
            if v4 == 0 {
                b &= !0x08;
            }
            if v5 == 0 {
                b &= !0x04;
            }
            if v6 == 0 {
                b &= !0x02;
            }
            if v7 == 0 {
                b &= !0x01;
            }
            *dst = b;
        }
        if !rem.is_empty()
            && let Some(last) = mask.bits.last_mut()
        {
            let mut b = 0xFFu8;
            for (bit_idx, &v) in rem.iter().enumerate() {
                if v == 0 {
                    b &= !(0x80u8 >> bit_idx);
                }
            }
            *last = b;
        }
        Ok(mask)
    }

    /// Expands this bitmask into strict `{0u8, 1u8}` validity bytes in `dst[..width * height]`.
    pub fn write_valid_bytes<B: WriteByte>(&self, dst: &mut [B]) -> LercResult<()> {
        let num_pixels = self.num_pixels();
        let slice = dst.get_mut(..num_pixels).ok_or(ErrCode::WrongParam)?;
        let (out_chunks, out_rem) = slice.as_chunks_mut::<8>();
        for ([d0, d1, d2, d3, d4, d5, d6, d7], &byte) in out_chunks.iter_mut().zip(self.bits.iter())
        {
            d0.write_byte((byte >> 7) & 1);
            d1.write_byte((byte >> 6) & 1);
            d2.write_byte((byte >> 5) & 1);
            d3.write_byte((byte >> 4) & 1);
            d4.write_byte((byte >> 3) & 1);
            d5.write_byte((byte >> 2) & 1);
            d6.write_byte((byte >> 1) & 1);
            d7.write_byte(byte & 1);
        }
        if !out_rem.is_empty() {
            let last_byte = self.bits.get(out_chunks.len()).copied().unwrap_or(0);
            for (bit_idx, out) in out_rem.iter_mut().enumerate() {
                out.write_byte((last_byte >> (7 - bit_idx)) & 1);
            }
        }
        Ok(())
    }

    /// Returns the number of columns (`nCols`).
    #[must_use]
    pub const fn width(&self) -> usize {
        self.width
    }

    /// Returns the number of rows (`nRows`).
    #[must_use]
    pub const fn height(&self) -> usize {
        self.height
    }

    /// Returns `width * height`.
    #[must_use]
    pub const fn num_pixels(&self) -> usize {
        self.width * self.height
    }

    /// Returns the packed bitset slice.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bits
    }

    /// Returns a mutable reference to the packed bitset slice.
    pub fn as_bytes_mut(&mut self) -> &mut [u8] {
        &mut self.bits
    }

    /// Returns the bit mask inside a byte for pixel index `k` (`0x80 >> (k & 7)`).
    #[inline]
    #[must_use]
    pub const fn bit(k: usize) -> u8 {
        0x80u8 >> (k & 7)
    }

    /// Returns `true` if pixel `k` (`< width * height`) is marked valid (`1`).
    #[inline]
    #[must_use]
    pub fn is_valid(&self, k: usize) -> bool {
        if k >= self.num_pixels() {
            return false;
        }
        self.is_valid_in_bounds(k)
    }

    /// Returns `true` if pixel `k` (caller-known `< width * height`) is marked valid (`1`).
    #[inline]
    #[must_use]
    pub(crate) fn is_valid_in_bounds(&self, k: usize) -> bool {
        self.bits.get(k >> 3).is_some_and(|&byte| (byte & Self::bit(k)) != 0)
    }

    /// Marks pixel `k` (`< width * height`) as valid (`1`).
    #[inline]
    pub fn set_valid(&mut self, k: usize) {
        if k >= self.num_pixels() {
            return;
        }
        let _ = self.bits.get_mut(k >> 3).map(|byte| *byte |= Self::bit(k));
    }

    /// Marks pixel `k` (`< width * height`) as invalid (`0`).
    #[inline]
    pub fn set_invalid(&mut self, k: usize) {
        if k >= self.num_pixels() {
            return;
        }
        let _ = self.bits.get_mut(k >> 3).map(|byte| *byte &= !Self::bit(k));
    }

    /// Marks all pixels valid (`0xFF`, matching `BitMask::SetAllValid`).
    pub fn set_all_valid(&mut self) {
        self.bits.fill(0xFF);
    }

    /// Marks all pixels invalid (`0x00`, matching `BitMask::SetAllInvalid`).
    pub fn set_all_invalid(&mut self) {
        self.bits.fill(0);
    }

    /// Counts valid pixels in `0..width * height` (`BitMask::CountValidBits`).
    #[must_use]
    pub fn count_valid_bits(&self) -> usize {
        let Some((&last_byte, prefix)) = self.bits.split_last() else {
            return 0;
        };
        let mut sum: usize = prefix.iter().map(|&b| b.count_ones() as usize).sum();
        let rem = self.num_pixels() & 7;
        let last_mask = if rem == 0 { 0xFFu8 } else { 0xFFu8 << (8 - rem) };
        sum += (last_byte & last_mask).count_ones() as usize;
        sum
    }
}

/// Compares two optional per-band validity masks following `Lerc::MasksDiffer` (`Lerc.cpp:1002`).
///
/// Matches C++ raw-byte semantics: if both slices are provided, raw bytes are compared (`1 != 255`
/// evaluates to `true`); if only one is provided, returns `true` iff it contains any `0` byte.
#[must_use]
pub fn masks_differ(mask_a: Option<&[u8]>, mask_b: Option<&[u8]>) -> bool {
    match (mask_a, mask_b) {
        (None, None) => false,
        (Some(a), Some(b)) => a != b,
        (Some(m), None) | (None, Some(m)) => m.contains(&0),
    }
}

#[cfg(test)]
#[path = "bitmask_tests.rs"]
mod tests;
