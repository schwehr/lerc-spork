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

const FLT_MANT_MASK: u32 = 0x007F_FFFF;
const FLT_EXP8_MASK: u32 = 0x7F80_0000;
const DBL_MANT_MASK: u64 = 0x000F_FFFF_FFFF_FFFF;

/// Supported floating-point element unit types in FPL (`UnitType` with `FLT_TYPES_ONLY`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnitType {
    /// 32-bit IEEE-754 float (`UNIT_TYPE_FLOAT`).
    Float,
    /// 64-bit IEEE-754 double (`UNIT_TYPE_DOUBLE`).
    Double,
}

impl UnitType {
    /// Returns the byte width of a single floating-point element (`UnitTypes::size`).
    #[inline]
    #[must_use]
    pub const fn byte_size(self) -> usize {
        match self {
            Self::Float => 4,
            Self::Double => 8,
        }
    }
}

#[inline]
const fn move_bits_to_front_u32(a: u32) -> u32 {
    let mant = a & FLT_MANT_MASK;
    let exp = (a & FLT_EXP8_MASK) << 1;
    let sign = (a >> 8) & 0x0080_0000;
    mant | exp | sign
}

#[inline]
const fn undo_move_bits_to_front_u32(a: u32) -> u32 {
    let mant = a & FLT_MANT_MASK;
    let exp = (a >> 1) & FLT_EXP8_MASK;
    let sign = (a & 0x0080_0000) << 8;
    mant | exp | sign
}

#[inline]
const fn sub32_bit_flt(a: u32, b: u32) -> u32 {
    let mant = a.wrapping_sub(b) & FLT_MANT_MASK;
    let ae = (a >> 23) & 0x1FF;
    let be = (b >> 23) & 0x1FF;
    mant | ((ae.wrapping_sub(be) & 0x1FF) << 23)
}

#[inline]
const fn add32_bit_flt(a: u32, b: u32) -> u32 {
    let mant = a.wrapping_add(b) & FLT_MANT_MASK;
    let ae = (a >> 23) & 0x1FF;
    let be = (b >> 23) & 0x1FF;
    mant | ((ae.wrapping_add(be) & 0x1FF) << 23)
}

#[inline]
const fn sub64_bit_dbl(a: u64, b: u64) -> u64 {
    let am = a & DBL_MANT_MASK;
    let bm = b & DBL_MANT_MASK;
    let mant = am.wrapping_sub(bm) & DBL_MANT_MASK;
    let ae = (a >> 52) & 0xFFF;
    let be = (b >> 52) & 0xFFF;
    mant | ((ae.wrapping_sub(be) & 0xFFF) << 52)
}

#[inline]
const fn add64_bit_dbl(a: u64, b: u64) -> u64 {
    let am = a & DBL_MANT_MASK;
    let bm = b & DBL_MANT_MASK;
    let mant = am.wrapping_add(bm) & DBL_MANT_MASK;
    let ae = (a >> 52) & 0xFFF;
    let be = (b >> 52) & 0xFFF;
    mant | ((ae.wrapping_add(be) & 0xFFF) << 52)
}

trait FplWord: Copy {
    fn sub_fpl(self, prev: Self) -> Self;
    fn add_fpl(self, prev: Self) -> Self;
}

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
pub fn do_float_transform(bytes: &mut [u8]) -> LercResult<()> {
    let (chunks, rem) = bytes.as_chunks_mut::<4>();
    if !rem.is_empty() {
        return Err(ErrCode::Failed);
    }
    for chunk in chunks {
        let val = u32::from_le_bytes(*chunk);
        *chunk = move_bits_to_front_u32(val).to_le_bytes();
    }
    Ok(())
}

/// Reverses `moveBits2Front` across all little-endian 32-bit float words (`UnitTypes::undoFloatTransform`).
pub fn undo_float_transform(bytes: &mut [u8]) -> LercResult<()> {
    let (chunks, rem) = bytes.as_chunks_mut::<4>();
    if !rem.is_empty() {
        return Err(ErrCode::Failed);
    }
    for chunk in chunks {
        let val = u32::from_le_bytes(*chunk);
        *chunk = undo_move_bits_to_front_u32(val).to_le_bytes();
    }
    Ok(())
}

fn set_row_delta1_words<W: FplWord>(words: &mut [W], cols: usize, rows: usize) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    for row in words.chunks_exact_mut(cols) {
        if let Some((first, rest)) = row.split_first_mut() {
            let mut prev = *first;
            for slot in rest {
                let orig = *slot;
                *slot = orig.sub_fpl(prev);
                prev = orig;
            }
        }
    }
    Ok(())
}

fn set_col_delta1_words<W: FplWord>(words: &mut [W], cols: usize, rows: usize) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    let mut rem = words;
    while rem.len() > cols {
        let split = rem.len() - cols;
        let (above, curr_row) = rem.split_at_mut(split);
        let (_, prev_row) = above.split_at(above.len() - cols);
        for (dst, &prev) in curr_row.iter_mut().zip(prev_row.iter()) {
            *dst = dst.sub_fpl(prev);
        }
        rem = above;
    }
    Ok(())
}

fn restore_row_delta1_words<W: FplWord>(
    words: &mut [W],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    for row in words.chunks_exact_mut(cols) {
        if let Some((first, rest)) = row.split_first_mut() {
            let mut acc = *first;
            for slot in rest {
                acc = slot.add_fpl(acc);
                *slot = acc;
            }
        }
    }
    Ok(())
}

fn restore_col_delta1_words<W: FplWord>(
    words: &mut [W],
    cols: usize,
    rows: usize,
) -> LercResult<()> {
    let expected = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
    if cols == 0 || rows == 0 || words.len() != expected {
        return Err(ErrCode::Failed);
    }
    if rows <= 1 {
        return Ok(());
    }
    let (mut prev_row, mut rest) = words.split_at_mut(cols);
    while !rest.is_empty() {
        let (curr_row, next) = rest.split_at_mut(cols);
        for (dst, &prev) in curr_row.iter_mut().zip(prev_row.iter()) {
            *dst = dst.add_fpl(prev);
        }
        prev_row = curr_row;
        rest = next;
    }
    Ok(())
}

/// Applies 1st-order row-wise unit difference in-place (`setBlockDerivative(..., 1, 1)`).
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
