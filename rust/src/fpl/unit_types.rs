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

//! Floating-point unit transforms and spatial derivatives (`fpl_UnitTypes.{h,cpp}`).

#![forbid(unsafe_code)]

use crate::error::{ErrCode, LercResult};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const FLT_MANT_MASK: u32 = 0x007F_FFFF;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FLT_EXP8_MASK: u32 = 0x7F80_0000;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DBL_MANT_MASK: u64 = 0x000F_FFFF_FFFF_FFFF;

/// Supported floating-point element unit types in FPL (`UnitType` with `FLT_TYPES_ONLY`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum UnitType {
    /// 32-bit IEEE-754 float (`UNIT_TYPE_FLOAT`).
    Float,
    /// 64-bit IEEE-754 double (`UNIT_TYPE_DOUBLE`).
    Double,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl UnitType {
    /// Returns the byte width of a single floating-point element (`UnitTypes::size`).
    #[inline]
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            self == UnitType::Float ==> ret == 4usize,
            self == UnitType::Double ==> ret == 8usize,
            ret == 4usize || ret == 8usize,
    ))]
    pub const fn byte_size(self) -> usize {
        match self {
            Self::Float => 4,
            Self::Double => 8,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn spec_move_bits_to_front_u32(a: u32) -> u32 {
        (a & 0x007F_FFFFu32) | ((a & 0x7F80_0000u32) << 1u32) | ((a >> 8u32) & 0x0080_0000u32)
    }

    pub open spec fn spec_undo_move_bits_to_front_u32(a: u32) -> u32 {
        (a & 0x007F_FFFFu32) | ((a >> 1u32) & 0x7F80_0000u32) | ((a & 0x0080_0000u32) << 8u32)
    }

    pub open spec fn spec_sub32_bit_flt(a: u32, b: u32) -> u32 {
        let mant = sub(a, b) & 0x007F_FFFFu32;
        let ae = (a >> 23u32) & 0x1FFu32;
        let be = (b >> 23u32) & 0x1FFu32;
        mant | ((sub(ae, be) & 0x1FFu32) << 23u32)
    }

    pub open spec fn spec_add32_bit_flt(a: u32, b: u32) -> u32 {
        let mant = add(a, b) & 0x007F_FFFFu32;
        let ae = (a >> 23u32) & 0x1FFu32;
        let be = (b >> 23u32) & 0x1FFu32;
        mant | ((add(ae, be) & 0x1FFu32) << 23u32)
    }

    pub open spec fn spec_sub64_bit_dbl(a: u64, b: u64) -> u64 {
        let am = a & 0x000F_FFFF_FFFF_FFFFu64;
        let bm = b & 0x000F_FFFF_FFFF_FFFFu64;
        let mant = sub(am, bm) & 0x000F_FFFF_FFFF_FFFFu64;
        let ae = (a >> 52u64) & 0xFFFu64;
        let be = (b >> 52u64) & 0xFFFu64;
        mant | ((sub(ae, be) & 0xFFFu64) << 52u64)
    }

    pub open spec fn spec_add64_bit_dbl(a: u64, b: u64) -> u64 {
        let am = a & 0x000F_FFFF_FFFF_FFFFu64;
        let bm = b & 0x000F_FFFF_FFFF_FFFFu64;
        let mant = add(am, bm) & 0x000F_FFFF_FFFF_FFFFu64;
        let ae = (a >> 52u64) & 0xFFFu64;
        let be = (b >> 52u64) & 0xFFFu64;
        mant | ((add(ae, be) & 0xFFFu64) << 52u64)
    }

    /// Proves `move_bits_to_front_u32` and `undo_move_bits_to_front_u32` are exact bijective
    /// inverses across all `2^32` bit patterns.
    pub proof fn lemma_move_bits_bijection(a: u32)
        ensures
            spec_undo_move_bits_to_front_u32(spec_move_bits_to_front_u32(a)) == a,
            spec_move_bits_to_front_u32(spec_undo_move_bits_to_front_u32(a)) == a,
    {
        assert(spec_undo_move_bits_to_front_u32(spec_move_bits_to_front_u32(a)) == a) by (bit_vector);
        assert(spec_move_bits_to_front_u32(spec_undo_move_bits_to_front_u32(a)) == a) by (bit_vector);
    }

    /// Proves 32-bit float split-field subtraction and addition are exact inverses across all
    /// `(a, b) in u32 x u32`.
    pub proof fn lemma_sub32_add32_invertible(a: u32, b: u32)
        ensures
            spec_add32_bit_flt(spec_sub32_bit_flt(a, b), b) == a,
            spec_sub32_bit_flt(spec_add32_bit_flt(a, b), b) == a,
    {
        assert(spec_add32_bit_flt(spec_sub32_bit_flt(a, b), b) == a) by (bit_vector);
        assert(spec_sub32_bit_flt(spec_add32_bit_flt(a, b), b) == a) by (bit_vector);
    }

    /// Proves 64-bit double split-field subtraction and addition are exact inverses across all
    /// `(a, b) in u64 x u64`.
    pub proof fn lemma_sub64_add64_invertible(a: u64, b: u64)
        ensures
            spec_add64_bit_dbl(spec_sub64_bit_dbl(a, b), b) == a,
            spec_sub64_bit_dbl(spec_add64_bit_dbl(a, b), b) == a,
    {
        assert(spec_add64_bit_dbl(spec_sub64_bit_dbl(a, b), b) == a) by (bit_vector);
        assert(spec_sub64_bit_dbl(spec_add64_bit_dbl(a, b), b) == a) by (bit_vector);
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_move_bits_to_front_u32(a),
))]
const fn move_bits_to_front_u32(a: u32) -> u32 {
    let mant = a & FLT_MANT_MASK;
    let exp = (a & FLT_EXP8_MASK) << 1;
    let sign = (a >> 8) & 0x0080_0000;
    mant | exp | sign
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_undo_move_bits_to_front_u32(a),
))]
const fn undo_move_bits_to_front_u32(a: u32) -> u32 {
    let mant = a & FLT_MANT_MASK;
    let exp = (a >> 1) & FLT_EXP8_MASK;
    let sign = (a & 0x0080_0000) << 8;
    mant | exp | sign
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_sub32_bit_flt(a, b),
))]
const fn sub32_bit_flt(a: u32, b: u32) -> u32 {
    let mant = a.wrapping_sub(b) & FLT_MANT_MASK;
    let ae = (a >> 23) & 0x1FF;
    let be = (b >> 23) & 0x1FF;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a.wrapping_sub(b) == sub(a, b)) by (bit_vector);
        assert(ae.wrapping_sub(be) == sub(ae, be)) by (bit_vector);
    }
    mant | ((ae.wrapping_sub(be) & 0x1FF) << 23)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_add32_bit_flt(a, b),
))]
const fn add32_bit_flt(a: u32, b: u32) -> u32 {
    let mant = a.wrapping_add(b) & FLT_MANT_MASK;
    let ae = (a >> 23) & 0x1FF;
    let be = (b >> 23) & 0x1FF;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a.wrapping_add(b) == add(a, b)) by (bit_vector);
        assert(ae.wrapping_add(be) == add(ae, be)) by (bit_vector);
    }
    mant | ((ae.wrapping_add(be) & 0x1FF) << 23)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_sub64_bit_dbl(a, b),
))]
const fn sub64_bit_dbl(a: u64, b: u64) -> u64 {
    let am = a & DBL_MANT_MASK;
    let bm = b & DBL_MANT_MASK;
    let mant = am.wrapping_sub(bm) & DBL_MANT_MASK;
    let ae = (a >> 52) & 0xFFF;
    let be = (b >> 52) & 0xFFF;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(am.wrapping_sub(bm) == sub(am, bm)) by (bit_vector);
        assert(ae.wrapping_sub(be) == sub(ae, be)) by (bit_vector);
    }
    mant | ((ae.wrapping_sub(be) & 0xFFF) << 52)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_add64_bit_dbl(a, b),
))]
const fn add64_bit_dbl(a: u64, b: u64) -> u64 {
    let am = a & DBL_MANT_MASK;
    let bm = b & DBL_MANT_MASK;
    let mant = am.wrapping_add(bm) & DBL_MANT_MASK;
    let ae = (a >> 52) & 0xFFF;
    let be = (b >> 52) & 0xFFF;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(am.wrapping_add(bm) == add(am, bm)) by (bit_vector);
        assert(ae.wrapping_add(be) == add(ae, be)) by (bit_vector);
    }
    mant | ((ae.wrapping_add(be) & 0xFFF) << 52)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
trait FplWord: Copy {
    fn sub_fpl(self, prev: Self) -> Self;
    fn add_fpl(self, prev: Self) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FplWord for [u8; 4] {
    #[inline]
    fn sub_fpl(self, prev: Self) -> Self {
        sub32_bit_flt(u32::from_le_bytes(self), u32::from_le_bytes(prev)).to_le_bytes()
    }

    #[inline]
    fn add_fpl(self, prev: Self) -> Self {
        add32_bit_flt(u32::from_le_bytes(self), u32::from_le_bytes(prev)).to_le_bytes()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FplWord for [u8; 8] {
    #[inline]
    fn sub_fpl(self, prev: Self) -> Self {
        sub64_bit_dbl(u64::from_le_bytes(self), u64::from_le_bytes(prev)).to_le_bytes()
    }

    #[inline]
    fn add_fpl(self, prev: Self) -> Self {
        add64_bit_dbl(u64::from_le_bytes(self), u64::from_le_bytes(prev)).to_le_bytes()
    }
}

/// Applies `moveBits2Front` across all little-endian 32-bit float words (`UnitTypes::doFloatTransform`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        ret is Ok <==> old(bytes)@.len() % 4 == 0,
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
))]
pub fn do_float_transform(bytes: &mut [u8]) -> LercResult<()> {
    let (chunks, rem) = bytes.as_chunks_mut::<4>();
    if !rem.is_empty() {
        return Err(ErrCode::Failed);
    }
    for chunk in chunks.iter_mut() {
        let val = u32::from_le_bytes(*chunk);
        *chunk = move_bits_to_front_u32(val).to_le_bytes();
    }
    Ok(())
}

/// Reverses `moveBits2Front` across all little-endian 32-bit float words (`UnitTypes::undoFloatTransform`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        ret is Ok <==> old(bytes)@.len() % 4 == 0,
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
))]
pub fn undo_float_transform(bytes: &mut [u8]) -> LercResult<()> {
    let (chunks, rem) = bytes.as_chunks_mut::<4>();
    if !rem.is_empty() {
        return Err(ErrCode::Failed);
    }
    for chunk in chunks.iter_mut() {
        let val = u32::from_le_bytes(*chunk);
        *chunk = undo_move_bits_to_front_u32(val).to_le_bytes();
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(words)@.len() == old(words)@.len(),
        ret is Ok <==> (cols > 0 && rows > 0 && old(words)@.len() == (cols as int) * (rows as int)),
))]
fn set_row_delta1_words<W: FplWord>(words: &mut [W], cols: usize, rows: usize) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    let mut row_idx = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cols > 0 && rows > 0,
            expected == (cols as int) * (rows as int),
            words@.len() == expected,
            row_idx <= rows,
        decreases rows - row_idx,
    ))]
    while row_idx < rows {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((row_idx as int) * (cols as int) + (cols as int) <= (rows as int) * (cols as int)) by (nonlinear_arith)
                requires row_idx < rows, cols > 0;
        }
        let start = row_idx * cols;
        let end = start + cols;
        let row = words.get_mut(start..end).ok_or(ErrCode::Failed)?;
        if let Some((first, rest)) = row.split_first_mut() {
            let mut prev = *first;
            for slot in rest.iter_mut() {
                let orig = *slot;
                *slot = orig.sub_fpl(prev);
                prev = orig;
            }
        }
        row_idx += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(words)@.len() == old(words)@.len(),
        ret is Ok <==> (cols > 0 && rows > 0 && old(words)@.len() == (cols as int) * (rows as int)),
))]
fn set_col_delta1_words<W: FplWord>(words: &mut [W], cols: usize, rows: usize) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    let mut row_idx = rows;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cols > 0 && rows > 0,
            expected == (cols as int) * (rows as int),
            words@.len() == expected,
            1usize <= row_idx && row_idx <= rows,
        decreases row_idx,
    ))]
    while row_idx > 1 {
        let curr_row_idx = row_idx - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cols as int <= (curr_row_idx as int) * (cols as int)) by (nonlinear_arith)
                requires curr_row_idx >= 1, cols > 0;
            assert((curr_row_idx as int) * (cols as int) + (cols as int) <= (rows as int) * (cols as int)) by (nonlinear_arith)
                requires curr_row_idx < rows, cols > 0;
        }
        let split = curr_row_idx * cols;
        let (above, below) = words.split_at_mut(split);
        let prev_row = above.get(split - cols..split).ok_or(ErrCode::Failed)?;
        let curr_row = below.get_mut(..cols).ok_or(ErrCode::Failed)?;
        for (dst, &prev) in curr_row.iter_mut().zip(prev_row.iter()) {
            *dst = dst.sub_fpl(prev);
        }
        row_idx = curr_row_idx;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(words)@.len() == old(words)@.len(),
        ret is Ok <==> (cols > 0 && rows > 0 && old(words)@.len() == (cols as int) * (rows as int)),
))]
fn restore_row_delta1_words<W: FplWord>(
    words: &mut [W],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    let mut row_idx = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cols > 0 && rows > 0,
            expected == (cols as int) * (rows as int),
            words@.len() == expected,
            row_idx <= rows,
        decreases rows - row_idx,
    ))]
    while row_idx < rows {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((row_idx as int) * (cols as int) + (cols as int) <= (rows as int) * (cols as int)) by (nonlinear_arith)
                requires row_idx < rows, cols > 0;
        }
        let start = row_idx * cols;
        let end = start + cols;
        let row = words.get_mut(start..end).ok_or(ErrCode::Failed)?;
        if let Some((first, rest)) = row.split_first_mut() {
            let mut acc = *first;
            for slot in rest.iter_mut() {
                acc = slot.add_fpl(acc);
                *slot = acc;
            }
        }
        row_idx += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(words)@.len() == old(words)@.len(),
        ret is Ok <==> (cols > 0 && rows > 0 && old(words)@.len() == (cols as int) * (rows as int)),
))]
fn restore_col_delta1_words<W: FplWord>(
    words: &mut [W],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    let mut row_idx = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cols > 0 && rows > 0,
            expected == (cols as int) * (rows as int),
            words@.len() == expected,
            1usize <= row_idx && row_idx <= rows,
        decreases rows - row_idx,
    ))]
    while row_idx < rows {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cols as int <= (row_idx as int) * (cols as int)) by (nonlinear_arith)
                requires row_idx >= 1, cols > 0;
            assert((row_idx as int) * (cols as int) + (cols as int) <= (rows as int) * (cols as int)) by (nonlinear_arith)
                requires row_idx < rows, cols > 0;
        }
        let split = row_idx * cols;
        let (above, below) = words.split_at_mut(split);
        let prev_row = above.get(split - cols..split).ok_or(ErrCode::Failed)?;
        let curr_row = below.get_mut(..cols).ok_or(ErrCode::Failed)?;
        for (dst, &prev) in curr_row.iter_mut().zip(prev_row.iter()) {
            *dst = dst.add_fpl(prev);
        }
        row_idx += 1;
    }
    Ok(())
}

/// Applies 1st-order row-wise unit difference in-place (`setBlockDerivative(..., 1, 1)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
))]
pub fn set_row_delta1(
    unit_type: UnitType,
    bytes: &mut [u8],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    match unit_type {
        UnitType::Float => {
            let (words, rem) = bytes.as_chunks_mut::<4>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            set_row_delta1_words(words, cols, rows)
        }
        UnitType::Double => {
            let (words, rem) = bytes.as_chunks_mut::<8>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            set_row_delta1_words(words, cols, rows)
        }
    }
}

/// Applies 1st-order column-wise unit difference in-place (`setCrossDerivative(..., phase = 2)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
))]
pub fn set_col_delta1(
    unit_type: UnitType,
    bytes: &mut [u8],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    match unit_type {
        UnitType::Float => {
            let (words, rem) = bytes.as_chunks_mut::<4>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            set_col_delta1_words(words, cols, rows)
        }
        UnitType::Double => {
            let (words, rem) = bytes.as_chunks_mut::<8>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            set_col_delta1_words(words, cols, rows)
        }
    }
}

/// Restores 1st-order row-wise unit difference in-place (`restoreBlockSequence(1, ...)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
))]
pub fn restore_row_delta1(
    unit_type: UnitType,
    bytes: &mut [u8],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    match unit_type {
        UnitType::Float => {
            let (words, rem) = bytes.as_chunks_mut::<4>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            restore_row_delta1_words(words, cols, rows)
        }
        UnitType::Double => {
            let (words, rem) = bytes.as_chunks_mut::<8>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            restore_row_delta1_words(words, cols, rows)
        }
    }
}

/// Restores 1st-order column-wise unit difference in-place (column pass of `restoreCrossBytes(2, ...)`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
))]
pub fn restore_col_delta1(
    unit_type: UnitType,
    bytes: &mut [u8],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    match unit_type {
        UnitType::Float => {
            let (words, rem) = bytes.as_chunks_mut::<4>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            restore_col_delta1_words(words, cols, rows)
        }
        UnitType::Double => {
            let (words, rem) = bytes.as_chunks_mut::<8>();
            if !rem.is_empty() {
                return Err(ErrCode::Failed);
            }
            restore_col_delta1_words(words, cols, rows)
        }
    }
}
