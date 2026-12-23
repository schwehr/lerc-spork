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
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

/// Packed MSB-first binary validity mask (`width * height` bits).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BitMask {
    bits: Vec<u8>,
    width: usize,
    height: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl BitMask {
        pub closed spec fn spec_width(&self) -> usize {
            self.width
        }

        pub closed spec fn spec_height(&self) -> usize {
            self.height
        }

        pub closed spec fn spec_bits(&self) -> Seq<u8> {
            self.bits@
        }

        pub open spec fn spec_num_pixels(&self) -> int {
            (self.spec_width() as int) * (self.spec_height() as int)
        }

        /// Representation invariant: dimensions fit without overflow and `bits.len() == ceil(w*h / 8)`.
        pub open spec fn inv(&self) -> bool {
            &&& (self.spec_width() as int) * (self.spec_height() as int) + 7 <= usize::MAX as int
            &&& self.spec_bits().len() == ((self.spec_width() as int) * (self.spec_height() as int) + 7) / 8
        }

        /// Ghost pixel validity predicate for pixel index `k`.
        pub open spec fn spec_is_valid(&self, k: int) -> bool {
            0 <= k < self.spec_num_pixels()
                && (k / 8) < self.spec_bits().len()
                && (self.spec_bits()[k / 8] & (0x80u8 >> ((k % 8) as u8))) != 0u8
        }
    }

    proof fn lemma_packed_len_shr(n: usize)
        ensures
            (n >> 3usize) as int == (n as int) / 8,
    {
        assert((n >> 3usize) == n / 8usize) by (bit_vector);
    }

    proof fn lemma_bit_index_math(k: usize, num_pixels: usize)
        requires
            k < num_pixels,
            (num_pixels as int) + 7 <= usize::MAX as int,
        ensures
            (k >> 3usize) as int == (k as int) / 8,
            (k & 7usize) as int == (k as int) % 8,
            ((k >> 3usize) as int) < ((num_pixels as int) + 7) / 8,
    {
        assert((k >> 3usize) == k / 8usize) by (bit_vector);
        assert((k & 7usize) == k % 8usize) by (bit_vector);
    }

    proof fn lemma_set_bit_semantics(byte: u8, b_idx: u8, other_idx: u8)
        requires
            b_idx < 8u8,
            other_idx < 8u8,
        ensures
            ((byte | (0x80u8 >> b_idx)) & (0x80u8 >> b_idx)) != 0u8,
            ((byte & !(0x80u8 >> b_idx)) & (0x80u8 >> b_idx)) == 0u8,
            other_idx != b_idx ==> (((byte | (0x80u8 >> b_idx)) & (0x80u8 >> other_idx)) != 0u8
                <==> (byte & (0x80u8 >> other_idx)) != 0u8),
            other_idx != b_idx ==> (((byte & !(0x80u8 >> b_idx)) & (0x80u8 >> other_idx)) != 0u8
                <==> (byte & (0x80u8 >> other_idx)) != 0u8),
    {
        assert(((byte | (0x80u8 >> b_idx)) & (0x80u8 >> b_idx)) != 0u8) by (bit_vector)
            requires b_idx < 8u8;
        assert(((byte & !(0x80u8 >> b_idx)) & (0x80u8 >> b_idx)) == 0u8) by (bit_vector)
            requires b_idx < 8u8;
        assert(other_idx != b_idx ==> (((byte | (0x80u8 >> b_idx)) & (0x80u8 >> other_idx)) != 0u8
            <==> (byte & (0x80u8 >> other_idx)) != 0u8)) by (bit_vector)
            requires b_idx < 8u8, other_idx < 8u8;
        assert(other_idx != b_idx ==> (((byte & !(0x80u8 >> b_idx)) & (0x80u8 >> other_idx)) != 0u8
            <==> (byte & (0x80u8 >> other_idx)) != 0u8)) by (bit_vector)
            requires b_idx < 8u8, other_idx < 8u8;
    }
    proof fn lemma_masked_count_ones_bound(b: u8, rem: u8)
        requires
            1u8 <= rem && rem < 8u8,
        ensures
            vstd::bits::nat_count_ones((b & (0xFFu8 << sub(8u8, rem))) as nat) <= rem as nat,
    {
        let shift: u8 = sub(8u8, rem);
        let masked: u8 = b & (0xFFu8 << shift);
        assert((masked >> shift) < (1u8 << rem)) by (bit_vector)
            requires 1u8 <= rem && rem < 8u8, shift == sub(8u8, rem), masked == (b & (0xFFu8 << shift));
        assert((masked & sub(1u8 << shift, 1u8)) == 0u8) by (bit_vector)
            requires 1u8 <= rem && rem < 8u8, shift == sub(8u8, rem), masked == (b & (0xFFu8 << shift));
        assert((1u8 << rem) as nat == vstd::arithmetic::power2::pow2(rem as nat)) by {
            vstd::arithmetic::power2::lemma2_to64();
            assert((1u8 << 1u8) == 2u8 && (1u8 << 2u8) == 4u8 && (1u8 << 3u8) == 8u8
                && (1u8 << 4u8) == 16u8 && (1u8 << 5u8) == 32u8 && (1u8 << 6u8) == 64u8
                && (1u8 << 7u8) == 128u8) by (bit_vector);
        };
        vstd::bits::lemma_nat_count_ones_bound((masked >> shift) as nat, rem as nat);
        lemma_count_ones_low_zeros(masked, shift);
    }

    proof fn lemma_count_ones_low_zeros(x: u8, shift: u8)
        requires
            shift <= 7u8,
            (x & sub(1u8 << shift, 1u8)) == 0u8,
        ensures
            vstd::bits::nat_count_ones(x as nat) == vstd::bits::nat_count_ones((x >> shift) as nat),
        decreases shift,
    {
        if shift == 0 {
            assert((x >> 0u8) == x) by (bit_vector);
        } else {
            let s1: u8 = sub(shift, 1u8);
            assert((x % 2u8) == 0u8) by (bit_vector)
                requires 1u8 <= shift && shift <= 7u8, (x & sub(1u8 << shift, 1u8)) == 0u8;
            assert((x >> 1u8) == x / 2u8) by (bit_vector);
            assert(((x >> 1u8) & sub(1u8 << s1, 1u8)) == 0u8) by (bit_vector)
                requires 1u8 <= shift && shift <= 7u8, s1 == sub(shift, 1u8), (x & sub(1u8 << shift, 1u8)) == 0u8;
            assert(((x >> 1u8) >> s1) == (x >> shift)) by (bit_vector)
                requires 1u8 <= shift && shift <= 7u8, s1 == sub(shift, 1u8);
            lemma_count_ones_low_zeros(x >> 1u8, s1);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BitMask {
    /// Returns an empty `0 x 0` bitmask with zero allocation.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret.inv(),
            ret.spec_width() == 0usize,
            ret.spec_height() == 0usize,
            ret.spec_bits() == Seq::<u8>::empty(),
    ))]
    pub const fn empty() -> Self {
        Self { bits: Vec::new(), width: 0, height: 0 }
    }

    /// Returns the packed byte length `(width * height + 7) >> 3`.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(len) => (width as int) * (height as int) + 7 <= usize::MAX as int
                    && len as int == ((width as int) * (height as int) + 7) / 8,
                Err(e) => e == ErrCode::DimensionsTooLarge
                    && (width as int) * (height as int) + 7 > usize::MAX as int,
            }
    ))]
    pub fn packed_len(width: usize, height: usize) -> LercResult<usize> {
        let num_pixels = width.checked_mul(height).ok_or(ErrCode::DimensionsTooLarge)?;
        match num_pixels.checked_add(7) {
            Some(n) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_packed_len_shr(n);
                }
                Ok(n >> 3)
            }
            None => Err(ErrCode::DimensionsTooLarge),
        }
    }

    /// Allocates a bitmask of `width x height` pixels with all bits set invalid (`0`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(m) => m.inv()
                    && m.spec_width() == width
                    && m.spec_height() == height,
                Err(_) => true,
            }
    ))]
    pub fn try_new_zeroed(width: usize, height: usize) -> LercResult<Self> {
        let len = Self::packed_len(width, height)?;
        Ok(Self { bits: try_vec_zeroed(len)?, width, height })
    }

    /// Allocates a bitmask of `width x height` pixels with all bytes set to `0xFF`.
    ///
    /// Note that unused trailing bits in the final byte are also `1`, matching
    /// `BitMask::SetAllValid()` (`BitMask.h:59`).
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(m) => m.inv()
                    && m.spec_width() == width
                    && m.spec_height() == height
                    && forall|i: int| 0 <= i < m.spec_bits().len() ==> #[trigger] m.spec_bits()[i] == 0xFFu8,
                Err(_) => true,
            }
    ))]
    pub fn try_new_all_valid(width: usize, height: usize) -> LercResult<Self> {
        let len = Self::packed_len(width, height)?;
        let bits = try_vec_filled(len, 0xFF)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < bits@.len() implies bits@[i] == 0xFFu8 by {
                assert(cloned(0xFFu8, bits@[i]));
            };
        }
        Ok(Self { bits, width, height })
    }

    /// Allocates a packed copy fallibly, returning `ErrCode::Failed` on OOM.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
        ensures
            match ret {
                Ok(m) => m.inv()
                    && m.spec_width() == self.spec_width()
                    && m.spec_height() == self.spec_height()
                    && m.spec_bits() =~= self.spec_bits(),
                Err(e) => e == ErrCode::Failed,
            }
    ))]
    pub fn try_clone(&self) -> LercResult<Self> {
        let mut bits = try_vec_with_capacity::<u8>(self.bits.len())?;
        try_extend_from_slice(&mut bits, &self.bits)?;
        Self::from_packed(bits, self.width, self.height)
    }

    /// Wraps an already-allocated packed buffer after validating its exact byte length.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(m) => m.inv()
                    && m.spec_width() == width
                    && m.spec_height() == height
                    && m.spec_bits() == bits@,
                Err(e) => (e == ErrCode::DimensionsTooLarge && (width as int) * (height as int) + 7 > usize::MAX as int)
                    || (e == ErrCode::Failed && bits@.len() != ((width as int) * (height as int) + 7) / 8),
            }
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            match ret {
                Ok(m) => m.inv()
                    && m.spec_width() == width
                    && m.spec_height() == height,
                Err(_) => true,
            }
    ))]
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
        if rem.is_empty() {
            return Ok(mask);
        }
        if let Some(last) = mask.bits.last_mut() {
            let mut b = 0xFFu8;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                it =>
                invariant
                    it.seq().len() == rem@.len(),
                    rem@.len() < 8,
            ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
        ensures
            match ret {
                Ok(()) => old(dst)@.len() >= self.spec_num_pixels(),
                Err(e) => e == ErrCode::WrongParam && old(dst)@.len() < self.spec_num_pixels(),
            },
            final(dst)@.len() == old(dst)@.len(),
    ))]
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
            #[cfg_attr(verus_keep_ghost, verus_spec(
                it =>
                invariant
                    it.seq().len() < 8,
            ))]
            for (bit_idx, out) in out_rem.iter_mut().enumerate() {
                out.write_byte((last_byte >> (7 - bit_idx)) & 1);
            }
        }
        Ok(())
    }

    /// Returns the number of columns (`nCols`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == self.spec_width()))]
    pub const fn width(&self) -> usize {
        self.width
    }

    /// Returns the number of rows (`nRows`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret == self.spec_height()))]
    pub const fn height(&self) -> usize {
        self.height
    }

    /// Returns `width * height`.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
        ensures
            ret as int == self.spec_num_pixels(),
    ))]
    pub const fn num_pixels(&self) -> usize {
        self.width * self.height
    }

    /// Returns the packed bitset slice.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret@ == self.spec_bits()))]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bits
    }

    /// Returns a mutable reference to the packed bitset slice.
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret@ == old(self).spec_bits(),
            final(self).spec_width() == old(self).spec_width(),
            final(self).spec_height() == old(self).spec_height(),
            final(self).spec_bits() == final(ret)@,
            old(self).inv() && final(ret)@.len() == old(self).spec_bits().len() ==> final(self).inv(),
    ))]
    pub fn as_bytes_mut(&mut self) -> &mut [u8] {
        &mut self.bits
    }

    /// Returns the bit mask inside a byte for pixel index `k` (`0x80 >> (k & 7)`).
    #[inline]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == (0x80u8 >> ((k as int % 8) as u8)),
            ret != 0u8,
    ))]
    pub const fn bit(k: usize) -> u8 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((k & 7usize) == k % 8usize) by (bit_vector);
            let m: u8 = (k & 7usize) as u8;
            assert((0x80u8 >> m) != 0u8) by (bit_vector)
                requires m < 8u8;
        }
        0x80u8 >> (k & 7)
    }

    /// Returns `true` if pixel `k` (`< width * height`) is marked valid (`1`).
    #[inline]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
        ensures
            ret == self.spec_is_valid(k as int),
    ))]
    pub fn is_valid(&self, k: usize) -> bool {
        if k >= self.num_pixels() {
            return false;
        }
        self.is_valid_in_bounds(k)
    }

    /// Returns `true` if pixel `k` (caller-known `< width * height`) is marked valid (`1`).
    #[inline]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
            k < self.spec_num_pixels(),
        ensures
            ret == self.spec_is_valid(k as int),
    ))]
    pub(crate) fn is_valid_in_bounds(&self, k: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bit_index_math(k, (self.width * self.height) as usize);
        }
        match self.bits.get(k >> 3) {
            Some(&byte) => (byte & Self::bit(k)) != 0,
            None => false,
        }
    }

    /// Marks pixel `k` (`< width * height`) as valid (`1`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_width() == old(self).spec_width(),
            final(self).spec_height() == old(self).spec_height(),
            (k as int) < old(self).spec_num_pixels() ==> final(self).spec_is_valid(k as int),
            forall|j: int| 0 <= j < old(self).spec_num_pixels() && j != k as int
                ==> #[trigger] final(self).spec_is_valid(j) == old(self).spec_is_valid(j),
    ))]
    pub fn set_valid(&mut self, k: usize) {
        if k >= self.num_pixels() {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bit_index_math(k, (self.width * self.height) as usize);
        }
        if let Some(byte) = self.bits.get_mut(k >> 3) {
            let mask = Self::bit(k);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost old_b: u8 = *byte;
            }
            *byte |= mask;
            #[cfg(verus_keep_ghost)]
            proof! {
                let bi = ((k as int) % 8) as u8;
                assert forall|j: int| 0 <= j < old(self).spec_num_pixels() && j != k as int
                    implies #[trigger] final(self).spec_is_valid(j) == old(self).spec_is_valid(j) by {
                    if j / 8 == (k as int) / 8 {
                        let oi = (j % 8) as u8;
                        assert(oi != bi);
                        lemma_set_bit_semantics(old_b, bi, oi);
                    }
                };
                lemma_set_bit_semantics(old_b, bi, bi);
            }
        }
    }

    /// Marks pixel `k` (`< width * height`) as invalid (`0`).
    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_width() == old(self).spec_width(),
            final(self).spec_height() == old(self).spec_height(),
            !final(self).spec_is_valid(k as int),
            forall|j: int| 0 <= j < old(self).spec_num_pixels() && j != k as int
                ==> #[trigger] final(self).spec_is_valid(j) == old(self).spec_is_valid(j),
    ))]
    pub fn set_invalid(&mut self, k: usize) {
        if k >= self.num_pixels() {
            return;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_bit_index_math(k, (self.width * self.height) as usize);
        }
        if let Some(byte) = self.bits.get_mut(k >> 3) {
            let mask = Self::bit(k);
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost old_b: u8 = *byte;
            }
            *byte &= !mask;
            #[cfg(verus_keep_ghost)]
            proof! {
                let bi = ((k as int) % 8) as u8;
                assert forall|j: int| 0 <= j < old(self).spec_num_pixels() && j != k as int
                    implies #[trigger] final(self).spec_is_valid(j) == old(self).spec_is_valid(j) by {
                    if j / 8 == (k as int) / 8 {
                        let oi = (j % 8) as u8;
                        assert(oi != bi);
                        lemma_set_bit_semantics(old_b, bi, oi);
                    }
                };
                lemma_set_bit_semantics(old_b, bi, bi);
            }
        }
    }

    /// Marks all pixels valid (`0xFF`, matching `BitMask::SetAllValid`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_width() == old(self).spec_width(),
            final(self).spec_height() == old(self).spec_height(),
            forall|i: int| 0 <= i < final(self).spec_bits().len() ==> #[trigger] final(self).spec_bits()[i] == 0xFFu8,
    ))]
    pub fn set_all_valid(&mut self) {
        self.bits.fill(0xFF);
    }

    /// Marks all pixels invalid (`0x00`, matching `BitMask::SetAllInvalid`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).spec_width() == old(self).spec_width(),
            final(self).spec_height() == old(self).spec_height(),
            forall|i: int| 0 <= i < final(self).spec_bits().len() ==> #[trigger] final(self).spec_bits()[i] == 0u8,
    ))]
    pub fn set_all_invalid(&mut self) {
        self.bits.fill(0);
    }

    /// Counts valid pixels in `0..width * height` (`BitMask::CountValidBits`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            self.inv(),
        ensures
            ret as int <= self.spec_num_pixels(),
    ))]
    pub fn count_valid_bits(&self) -> usize {
        let Some((&last_byte, prefix)) = self.bits.split_last() else {
            return 0;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.spec_num_pixels() > 0);
            assert(prefix@.len() * 8 < self.spec_num_pixels());
            assert(self.spec_num_pixels() <= usize::MAX as int);
        }
        let mut sum: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            it =>
            invariant
                it.seq().len() == prefix@.len(),
                prefix@.len() * 8 < self.spec_num_pixels(),
                self.spec_num_pixels() <= usize::MAX as int,
                sum as int <= it.index() * 8,
        ))]
        for &b in prefix {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::power2::lemma2_to64();
                vstd::bits::lemma_nat_count_ones_bound(b as nat, 8nat);
            }
            sum += b.count_ones() as usize;
        }
        let rem = self.num_pixels() & 7;
        #[cfg(verus_keep_ghost)]
        proof! {
            let np = (self.width * self.height) as usize;
            assert((np & 7usize) == np % 8usize) by (bit_vector);
            assert(rem < 8usize);
            assert(prefix@.len() * 8 + (if rem == 0usize { 8int } else { rem as int }) == self.spec_num_pixels());
        }
        let last_mask = if rem == 0 { 0xFFu8 } else { 0xFFu8 << (8 - rem) };
        #[cfg(verus_keep_ghost)]
        proof! {
            let masked = last_byte & last_mask;
            if rem == 0 {
                vstd::arithmetic::power2::lemma2_to64();
                vstd::bits::lemma_nat_count_ones_bound(masked as nat, 8nat);
            } else {
                lemma_masked_count_ones_bound(last_byte, rem as u8);
            }
        }
        sum += (last_byte & last_mask).count_ones() as usize;
        sum
    }
}

/// Compares two optional per-band validity masks following `Lerc::MasksDiffer` (`Lerc.cpp:1002`).
///
/// Matches C++ raw-byte semantics: if both slices are provided, raw bytes are compared (`1 != 255`
/// evaluates to `true`); if only one is provided, returns `true` iff it contains any `0` byte.
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match (mask_a, mask_b) {
            (None, None) => !ret,
            (Some(a), Some(b)) => ret == (a@ != b@),
            (Some(m), None) | (None, Some(m)) => ret == m@.contains(0u8),
        }
))]
pub fn masks_differ(mask_a: Option<&[u8]>, mask_b: Option<&[u8]>) -> bool {
    match (mask_a, mask_b) {
        (None, None) => false,
        (Some(a), Some(b)) => {
            let res = a != b;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((a@ =~= b@) <==> (a@ == b@));
            }
            res
        }
        (Some(m), None) | (None, Some(m)) => {
            let res = m.contains(&0);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(res <==> m@.contains(0u8)) by {
                    if res {
                        let i = choose|i: int| 0 <= i < m@.len() && m@[i] == 0u8;
                        assert(m@[i] == 0u8);
                    }
                    if m@.contains(0u8) {
                        let i = choose|i: int| 0 <= i < m@.len() && m@[i] == 0u8;
                        assert(0 <= i < m@.len() && m@[i] == 0u8);
                    }
                };
            }
            res
        }
    }
}

#[cfg(test)]
#[path = "bitmask_tests.rs"]
mod tests;
