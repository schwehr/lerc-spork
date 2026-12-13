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

//! Floating-point lossless (FPL) byte-plane codec (`fpl_Lerc2Ext.{h,cpp}`).

#![forbid(unsafe_code)]

pub mod compression;
pub mod esri_huffman;
pub mod predictor;
pub mod unit_types;

use alloc::vec::Vec;

use crate::error::{ErrCode, LercResult};
use crate::fpl::compression::{compress_buffer, extract_buffer, get_entropy_size, PRIME_MULT};
use crate::fpl::predictor::{PredictorType, MAX_DELTA};
use crate::fpl::unit_types::{
    do_float_transform, restore_col_delta1, restore_row_delta1, set_col_delta1, set_row_delta1,
    undo_float_transform, UnitType,
};
use crate::limits::{
    round_f64, sqrt_f64, try_extend_from_slice, try_push, try_vec_zeroed, ByteReader,
};

const BLOCK_TARGET_SIZE: usize = 8 * 1024;

#[derive(Debug, Clone, Copy)]
struct TestBlock {
    top: usize,
    height: usize,
}

#[derive(Debug)]
struct EncodedPlane {
    byte_index: u8,
    best_level: u8,
    compressed: Vec<u8>,
}

/// Stateful encoder and stateless decoder for Esri's LERC2 floating-point lossless (FPL) extension.
#[derive(Debug, Default)]
pub struct LosslessFpCompression {
    predictor_code: u8,
    planes: Vec<EncodedPlane>,
}

impl LosslessFpCompression {
    /// Creates an empty `LosslessFpCompression` instance.
    #[must_use]
    pub const fn new() -> Self {
        Self { predictor_code: 0, planes: Vec::new() }
    }

    /// Releases any previously encoded byte planes.
    pub fn clear(&mut self) {
        self.predictor_code = 0;
        self.planes.clear();
    }

    /// Computes encoded FPL byte planes for a typed slice (`f32` or `f64`).
    ///
    /// Note: Unconditionally clears prior slice state even on error or multi-band (`depth > 1`)
    /// inputs to avoid leaking stale planes (`spec/lerc_format_spec.md` §1.2).
    pub fn compute_huffman_codes_flt(
        &mut self,
        input_le_bytes: &[u8],
        is_double: bool,
        cols: usize,
        rows: usize,
        depth: usize,
    ) -> LercResult<()> {
        self.clear();

        if cols == 0 || rows == 0 || depth == 0 {
            return Err(ErrCode::Failed);
        }

        if depth == 1 {
            self.compute_huffman_codes_flt_slice(input_le_bytes, is_double, cols, rows)
        } else {
            let pixels = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
            if pixels >= i32::MAX as usize {
                return Err(ErrCode::Failed);
            }
            self.compute_huffman_codes_flt_slice(input_le_bytes, is_double, depth, pixels)
        }
    }

    /// Returns total serialized byte length of the currently prepared FPL payload.
    pub fn compressed_length(&self) -> LercResult<usize> {
        if self.planes.is_empty() {
            return Err(ErrCode::Failed);
        }
        let mut total = 1usize; // predictor code
        for plane in &self.planes {
            let plane_total = plane.compressed.len().checked_add(6).ok_or(ErrCode::Failed)?;
            total = total.checked_add(plane_total).ok_or(ErrCode::Failed)?;
        }
        Ok(total)
    }

    /// Appends the prepared FPL payload to `out` (`EncodeHuffmanFlt`).
    pub fn encode_huffman_flt(&self, out: &mut Vec<u8>) -> LercResult<()> {
        if self.planes.is_empty() {
            return Err(ErrCode::Failed);
        }
        let needed = self.compressed_length()?;
        out.try_reserve(needed).map_err(|_| ErrCode::Failed)?;

        try_push(out, self.predictor_code)?;
        for plane in &self.planes {
            let comp_len = u32::try_from(plane.compressed.len()).map_err(|_| ErrCode::Failed)?;
            try_push(out, plane.byte_index)?;
            try_push(out, plane.best_level)?;
            try_extend_from_slice(out, &comp_len.to_le_bytes())?;
            try_extend_from_slice(out, &plane.compressed)?;
        }
        Ok(())
    }

    /// Decodes an FPL payload from `reader` into little-endian float/double bytes (`DecodeHuffmanFlt`).
    pub fn decode_huffman_flt(
        reader: &mut ByteReader<'_>,
        out_le_bytes: &mut [u8],
        is_double: bool,
        width: usize,
        height: usize,
        depth: usize,
    ) -> LercResult<()> {
        if width == 0 || height == 0 || depth == 0 {
            return Err(ErrCode::Failed);
        }
        if depth == 1 {
            decode_huffman_flt_slice(reader, out_le_bytes, is_double, width, height)
        } else {
            let pixels = width.checked_mul(height).ok_or(ErrCode::Failed)?;
            if pixels >= i32::MAX as usize {
                return Err(ErrCode::Failed);
            }
            decode_huffman_flt_slice(reader, out_le_bytes, is_double, depth, pixels)
        }
    }

    fn compute_huffman_codes_flt_slice(
        &mut self,
        input_le_bytes: &[u8],
        is_double: bool,
        cols: usize,
        rows: usize,
    ) -> LercResult<()> {
        let unit_type = if is_double { UnitType::Double } else { UnitType::Float };
        let unit_size = unit_type.byte_size();
        let block_size = cols.checked_mul(rows).ok_or(ErrCode::Failed)?;
        let total_bytes = block_size.checked_mul(unit_size).ok_or(ErrCode::Failed)?;
        if input_le_bytes.len() != total_bytes {
            return Err(ErrCode::Failed);
        }

        let mut block_values = Vec::new();
        try_extend_from_slice(&mut block_values, input_le_bytes)?;
        if unit_type == UnitType::Float {
            do_float_transform(&mut block_values)?;
        }

        let stats = select_initial_linear_or_cross_delta(unit_type, &block_values, cols, rows)?;
        let predictor = match min_index_of_3(stats) {
            0 => PredictorType::None,
            1 => PredictorType::Delta1,
            _ => PredictorType::RowsCols,
        };

        match predictor {
            PredictorType::None => {}
            PredictorType::Delta1 => {
                set_row_delta1(unit_type, &mut block_values, cols, rows)?;
            }
            PredictorType::RowsCols => {
                set_row_delta1(unit_type, &mut block_values, cols, rows)?;
                set_col_delta1(unit_type, &mut block_values, cols, rows)?;
            }
        }

        let max_delta = predictor.max_byte_delta().min(MAX_DELTA);
        let mut block_buff = try_vec_zeroed::<u8>(block_size)?;
        let mut planes = Vec::new();
        planes.try_reserve(unit_size).map_err(|_| ErrCode::Failed)?;

        for byte_idx in 0..unit_size {
            copy_byte_plane(&block_values, byte_idx, unit_size, &mut block_buff)?;
            let best_level = get_best_level(&block_buff, max_delta)?;
            set_derivative(&mut block_buff, best_level);

            let compressed = compress_buffer(&block_buff)?;
            if compressed.len() > u32::MAX as usize {
                return Err(ErrCode::Failed);
            }
            try_push(
                &mut planes,
                EncodedPlane {
                    byte_index: byte_idx as u8,
                    best_level: best_level as u8,
                    compressed,
                },
            )?;
        }

        self.predictor_code = predictor.as_u8();
        self.planes = planes;
        Ok(())
    }
}

fn min_index_of_3(vals: [usize; 3]) -> usize {
    let mut best_idx = 0usize;
    let mut best_val = vals[0];
    if vals[1] < best_val {
        best_val = vals[1];
        best_idx = 1;
    }
    if vals[2] < best_val {
        best_idx = 2;
    }
    best_idx
}

fn copy_byte_plane(
    src: &[u8],
    byte_idx: usize,
    unit_size: usize,
    dst: &mut [u8],
) -> LercResult<()> {
    let needed = dst.len().checked_mul(unit_size).ok_or(ErrCode::Failed)?;
    if byte_idx >= unit_size || src.len() < needed {
        return Err(ErrCode::Failed);
    }
    let exact = src.get(..needed).ok_or(ErrCode::Failed)?;
    match unit_size {
        4 => {
            let (chunks, _) = exact.as_chunks::<4>();
            match byte_idx {
                0 => {
                    for (slot, &[b0, _, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b0;
                    }
                }
                1 => {
                    for (slot, &[_, b1, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b1;
                    }
                }
                2 => {
                    for (slot, &[_, _, b2, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b2;
                    }
                }
                _ => {
                    for (slot, &[_, _, _, b3]) in dst.iter_mut().zip(chunks) {
                        *slot = b3;
                    }
                }
            }
        }
        8 => {
            let (chunks, _) = exact.as_chunks::<8>();
            match byte_idx {
                0 => {
                    for (slot, &[b0, _, _, _, _, _, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b0;
                    }
                }
                1 => {
                    for (slot, &[_, b1, _, _, _, _, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b1;
                    }
                }
                2 => {
                    for (slot, &[_, _, b2, _, _, _, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b2;
                    }
                }
                3 => {
                    for (slot, &[_, _, _, b3, _, _, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b3;
                    }
                }
                4 => {
                    for (slot, &[_, _, _, _, b4, _, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b4;
                    }
                }
                5 => {
                    for (slot, &[_, _, _, _, _, b5, _, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b5;
                    }
                }
                6 => {
                    for (slot, &[_, _, _, _, _, _, b6, _]) in dst.iter_mut().zip(chunks) {
                        *slot = b6;
                    }
                }
                _ => {
                    for (slot, &[_, _, _, _, _, _, _, b7]) in dst.iter_mut().zip(chunks) {
                        *slot = b7;
                    }
                }
            }
        }
        _ => {
            let tail = exact.get(byte_idx..).ok_or(ErrCode::Failed)?;
            for (slot, &b) in dst.iter_mut().zip(tail.iter().step_by(unit_size)) {
                *slot = b;
            }
        }
    }
    Ok(())
}

fn generate_list_of_test_blocks(width: usize, height: usize) -> LercResult<Vec<TestBlock>> {
    let size = width.checked_mul(height).ok_or(ErrCode::Failed)?;
    if size == 0 {
        return Err(ErrCode::Failed);
    }

    let t = round_f64((size as f64) / (BLOCK_TARGET_SIZE as f64));
    let mut count = round_f64(sqrt_f64(t + 1.0)) as usize;
    let block_height = (BLOCK_TARGET_SIZE / width).max(4);

    while count.saturating_mul(block_height) > height && count > 1 {
        count -= 1;
    }

    let top_margin = (((height as isize) - (count as isize) * (block_height as isize)) as f64
        / (2.0 * (count as f64))) as f32;
    let delta = 2.0_f32 * top_margin + (block_height as f32);

    let mut blocks = Vec::new();
    blocks.try_reserve(count).map_err(|_| ErrCode::Failed)?;
    for i in 0..count {
        let raw_top = (top_margin + delta * (i as f32)) as isize;
        let top = usize::try_from(raw_top.max(0)).unwrap_or(0);
        let h = block_height.min(height.saturating_sub(top));
        if h > 0 {
            try_push(&mut blocks, TestBlock { top, height: h })?;
        }
    }
    Ok(blocks)
}

fn set_derivative_prime(data: &mut [u8]) {
    let mut iter = data.chunks_mut(PRIME_MULT);
    let Some(first) = iter.next() else {
        return;
    };
    let mut prev_tail = first.last().copied().unwrap_or(0);
    for chunk in iter {
        if let Some(head) = chunk.first_mut() {
            *head = head.wrapping_sub(prev_tail);
        }
        prev_tail = chunk.last().copied().unwrap_or(0);
    }
}

fn set_derivative_slice(slice: &mut [u8], level: usize) {
    let Some((head, tail)) = slice.split_at_mut_checked(level) else {
        return;
    };
    let mut prev = head.last().copied().unwrap_or(0);
    for slot in tail {
        let orig = *slot;
        *slot = orig.wrapping_sub(prev);
        prev = orig;
    }
}

fn set_derivative(data: &mut [u8], level: usize) {
    for l in 1..=level {
        set_derivative_slice(data, l);
    }
}

fn restore_sequence(data: &mut [u8], level: usize) {
    for l in (1..=level).rev() {
        let Some((head, tail)) = data.split_at_mut_checked(l) else {
            continue;
        };
        let mut acc = head.last().copied().unwrap_or(0);
        for slot in tail {
            acc = acc.wrapping_add(*slot);
            *slot = acc;
        }
    }
}

fn test_blocks_size(
    blocks: &[TestBlock],
    unit_type: UnitType,
    data: &[u8],
    raster_width: usize,
) -> LercResult<usize> {
    let unit_size = unit_type.byte_size();
    let max_len = blocks.iter().map(|b| b.height.saturating_mul(raster_width)).max().unwrap_or(0);
    let mut plane_buffer = try_vec_zeroed::<u8>(max_len)?;
    let mut total = 0usize;

    for tb in blocks {
        let start = tb
            .top
            .checked_mul(raster_width)
            .and_then(|p| p.checked_mul(unit_size))
            .ok_or(ErrCode::Failed)?;
        let length = tb.height.checked_mul(raster_width).ok_or(ErrCode::Failed)?;
        let buf = plane_buffer.get_mut(..length).ok_or(ErrCode::Failed)?;
        let src_slice = data.get(start..).ok_or(ErrCode::Failed)?;

        for byte_idx in 0..unit_size {
            copy_byte_plane(src_slice, byte_idx, unit_size, buf)?;
            let est1 = get_entropy_size(buf);
            set_derivative_prime(buf);
            let est2 = get_entropy_size(buf);
            total = total.saturating_add(est1.min(est2));
        }
    }

    Ok(total)
}

fn select_initial_linear_or_cross_delta(
    unit_type: UnitType,
    block_values: &[u8],
    width: usize,
    height: usize,
) -> LercResult<[usize; 3]> {
    let blocks = generate_list_of_test_blocks(width, height)?;
    let mut copy = Vec::new();
    try_extend_from_slice(&mut copy, block_values)?;

    let stat0 = test_blocks_size(&blocks, unit_type, &copy, width)?;

    set_row_delta1(unit_type, &mut copy, width, height)?;
    let stat1 = test_blocks_size(&blocks, unit_type, &copy, width)?;

    set_col_delta1(unit_type, &mut copy, width, height)?;
    let stat2 = test_blocks_size(&blocks, unit_type, &copy, width)?;

    Ok([stat0, stat1, stat2])
}

fn get_best_level(data: &[u8], max_delta_order: usize) -> LercResult<usize> {
    if max_delta_order == 0 {
        return Ok(0);
    }

    let size = data.len();
    let t = round_f64((size as f64) / (BLOCK_TARGET_SIZE as f64));
    let mut count = round_f64(sqrt_f64(t + 1.0)) as usize;
    while count.saturating_mul(BLOCK_TARGET_SIZE) > size && count > 0 {
        count -= 1;
    }
    if count == 0 {
        return Ok(0);
    }

    let top_margin = (((size - count * BLOCK_TARGET_SIZE) as f64) / (2.0 * (count as f64))) as f32;
    let delta = 2.0_f32 * top_margin + (BLOCK_TARGET_SIZE as f32);

    let mut snippets_buf = Vec::new();
    let mut ranges = Vec::new();
    ranges.try_reserve(count).map_err(|_| ErrCode::Failed)?;
    let total_snippet_bytes = count.saturating_mul(BLOCK_TARGET_SIZE).min(size);
    snippets_buf.try_reserve(total_snippet_bytes).map_err(|_| ErrCode::Failed)?;
    for i in 0..count {
        let start = ((top_margin + delta * (i as f32)) as isize).max(0) as usize;
        let len = BLOCK_TARGET_SIZE.min(size.saturating_sub(start));
        if len > 0 {
            let src = data.get(start..start + len).ok_or(ErrCode::Failed)?;
            let buf_start = snippets_buf.len();
            try_extend_from_slice(&mut snippets_buf, src)?;
            try_push(&mut ranges, (buf_start, buf_start + len))?;
        }
    }

    let mut best_comp = usize::MAX;
    let mut best_level = 0usize;

    for l in 0..=max_delta_order {
        let mut comp = 0usize;
        for &(buf_start, buf_end) in &ranges {
            let slice = snippets_buf.get_mut(buf_start..buf_end).ok_or(ErrCode::Failed)?;
            if l > 0 {
                set_derivative_slice(slice, l);
            }
            comp = comp.saturating_add(get_entropy_size(slice));
        }

        if l == 0 || comp < best_comp {
            best_comp = comp;
            best_level = l;
        } else {
            break;
        }
    }

    Ok(best_level)
}

fn decode_huffman_flt_slice(
    reader: &mut ByteReader<'_>,
    out_le_bytes: &mut [u8],
    is_double: bool,
    width: usize,
    height: usize,
) -> LercResult<()> {
    let unit_type = if is_double { UnitType::Double } else { UnitType::Float };
    let unit_size = unit_type.byte_size();
    let block_size = width.checked_mul(height).ok_or(ErrCode::Failed)?;
    let total_bytes = block_size.checked_mul(unit_size).ok_or(ErrCode::Failed)?;
    if out_le_bytes.len() != total_bytes {
        return Err(ErrCode::Failed);
    }

    let predictor = PredictorType::from_u8(reader.read_u8()?)?;

    let mut planes: [Option<Vec<u8>>; 8] = [None, None, None, None, None, None, None, None];
    for _ in 0..unit_size {
        let byte_index = usize::from(reader.read_u8()?);
        let plane_slot = planes.get_mut(byte_index).ok_or(ErrCode::Failed)?;
        if byte_index >= unit_size || plane_slot.is_some() {
            return Err(ErrCode::Failed);
        }

        let best_level = usize::from(reader.read_u8()?);
        if best_level > MAX_DELTA {
            return Err(ErrCode::Failed);
        }

        let compressed_size = reader.read_u32_le()? as usize;
        let compressed = reader.read_bytes(compressed_size)?;
        let mut extracted = extract_buffer(compressed, block_size)?;
        restore_sequence(&mut extracted, best_level);
        *plane_slot = Some(extracted);
    }

    let p0 = planes[0].as_deref().ok_or(ErrCode::Failed)?;
    let p1 = planes[1].as_deref().ok_or(ErrCode::Failed)?;
    let p2 = planes[2].as_deref().ok_or(ErrCode::Failed)?;
    let p3 = planes[3].as_deref().ok_or(ErrCode::Failed)?;

    if unit_type == UnitType::Float {
        let (chunks, _) = out_le_bytes.as_chunks_mut::<4>();
        for (chunk, (((&b0, &b1), &b2), &b3)) in
            chunks.iter_mut().zip(p0.iter().zip(p1).zip(p2).zip(p3))
        {
            *chunk = [b0, b1, b2, b3];
        }
    } else {
        let p4 = planes[4].as_deref().ok_or(ErrCode::Failed)?;
        let p5 = planes[5].as_deref().ok_or(ErrCode::Failed)?;
        let p6 = planes[6].as_deref().ok_or(ErrCode::Failed)?;
        let p7 = planes[7].as_deref().ok_or(ErrCode::Failed)?;
        let (chunks, _) = out_le_bytes.as_chunks_mut::<8>();
        let (c0, r0) = p0.as_chunks::<4>();
        let (c1, r1) = p1.as_chunks::<4>();
        let (c2, r2) = p2.as_chunks::<4>();
        let (c3, r3) = p3.as_chunks::<4>();
        let (c4, r4) = p4.as_chunks::<4>();
        let (c5, r5) = p5.as_chunks::<4>();
        let (c6, r6) = p6.as_chunks::<4>();
        let (c7, r7) = p7.as_chunks::<4>();
        let (out_blocks, out_rem) = chunks.as_chunks_mut::<4>();
        for (ob, (((((((&a0, &a1), &a2), &a3), &a4), &a5), &a6), &a7)) in out_blocks
            .iter_mut()
            .zip(c0.iter().zip(c1).zip(c2).zip(c3).zip(c4).zip(c5).zip(c6).zip(c7))
        {
            *ob = [
                [a0[0], a1[0], a2[0], a3[0], a4[0], a5[0], a6[0], a7[0]],
                [a0[1], a1[1], a2[1], a3[1], a4[1], a5[1], a6[1], a7[1]],
                [a0[2], a1[2], a2[2], a3[2], a4[2], a5[2], a6[2], a7[2]],
                [a0[3], a1[3], a2[3], a3[3], a4[3], a5[3], a6[3], a7[3]],
            ];
        }
        for (chunk, (((((((&b0, &b1), &b2), &b3), &b4), &b5), &b6), &b7)) in out_rem
            .iter_mut()
            .zip(r0.iter().zip(r1).zip(r2).zip(r3).zip(r4).zip(r5).zip(r6).zip(r7))
        {
            *chunk = [b0, b1, b2, b3, b4, b5, b6, b7];
        }
    }

    match predictor {
        PredictorType::None => {}
        PredictorType::Delta1 => {
            restore_row_delta1(unit_type, out_le_bytes, width, height)?;
        }
        PredictorType::RowsCols => {
            restore_col_delta1(unit_type, out_le_bytes, width, height)?;
            restore_row_delta1(unit_type, out_le_bytes, width, height)?;
        }
    }

    if unit_type == UnitType::Float {
        undo_float_transform(out_le_bytes)?;
    }

    Ok(())
}

#[cfg(test)]
#[path = "fpl_tests.rs"]
mod tests;
