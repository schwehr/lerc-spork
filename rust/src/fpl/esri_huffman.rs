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

//! Esri byte-plane Huffman / RLE / PackBits / raw encoder & decoder (`fpl_EsriHuffman.{h,cpp}`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::error::{ErrCode, LercResult};
use crate::huffman::{Huffman, HuffmanBitDecoder, HuffmanBitWriter};
use crate::limits::{try_extend_from_slice, try_push, try_vec_zeroed, ByteReader};

/// Version tag passed to `Huffman::{write,read}_code_table` inside FPL byte planes.
const FPL_HUFFMAN_VERSION: i32 = 5;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum HuffmanFirstByte {
    Normal = 0,
    Rle = 1,
    NoEncoding = 2,
    PackBits = 3,
}

impl HuffmanFirstByte {
    const fn from_u8(byte: u8) -> LercResult<Self> {
        match byte {
            0 => Ok(Self::Normal),
            1 => Ok(Self::Rle),
            2 => Ok(Self::NoEncoding),
            3 => Ok(Self::PackBits),
            _ => Err(ErrCode::Failed),
        }
    }
}

fn compute_histo(data: &[u8]) -> ([i32; 256], bool) {
    let mut histo = [0i32; 256];
    for &val in data {
        // `val` is `u8`, so `usize::from(val)` is guaranteed in `0..256`.
        let _ = histo.get_mut(usize::from(val)).map(|slot| {
            *slot = slot.wrapping_add(1);
        });
    }
    let mut distinct = 0usize;
    for &cnt in &histo {
        if cnt > 0 {
            distinct += 1;
            if distinct == 2 {
                return (histo, true);
            }
        }
    }
    (histo, false)
}

/// Computes PackBits output size matching `getPackBitsSize`, aborting early (`None`) if it exceeds `limit`.
fn get_packbits_size(input: &[u8], limit: usize) -> Option<usize> {
    let mut curr = 0usize;
    let mut literal_count = 0usize;
    let mut literal_active = false;
    let mut rem = input;

    while let Some((&byte, mut rest)) = rem.split_first() {
        if curr > limit {
            return None;
        }
        if rest.first() != Some(&byte) {
            rem = rest;
            if !literal_active {
                literal_active = true;
                curr += 1;
            }
            curr += 1;
            literal_count += 1;
            if literal_count == 128 {
                literal_count = 0;
                literal_active = false;
            }
        } else {
            let mut repeat_count = 0usize;
            while let Some((&next, next_rest)) = rest.split_first() {
                if next != byte || repeat_count >= 128 {
                    break;
                }
                rest = next_rest;
                repeat_count += 1;
            }
            rem = rest;
            literal_active = false;
            literal_count = 0;
            curr += 2;
        }
    }

    if curr > limit {
        return None;
    }
    Some(curr)
}

fn encode_packbits(input: &[u8], out: &mut Vec<u8>) -> LercResult<()> {
    let size = input.len();
    let mut literal_count = 0usize;
    let mut literal_len_pos: Option<usize> = None;
    let mut i = 0usize;

    while i <= size {
        let b = input.get(i).copied();
        let mut repeat_count = 0usize;
        if let Some(byte) = b {
            while i + 1 < size && input.get(i + 1) == Some(&byte) && repeat_count < 128 {
                i += 1;
                repeat_count += 1;
            }
        }
        i += 1;

        if let Some(byte) = b
            && repeat_count == 0
        {
            if literal_len_pos.is_none() {
                literal_len_pos = Some(out.len());
                try_push(out, 0)?;
            }
            try_push(out, byte)?;
            literal_count += 1;
            if literal_count == 128 {
                if let Some(pos) = literal_len_pos {
                    let slot = out.get_mut(pos).ok_or(ErrCode::Failed)?;
                    *slot = (literal_count - 1) as u8;
                }
                literal_count = 0;
                literal_len_pos = None;
            }
        } else {
            if literal_count > 0
                && let Some(pos) = literal_len_pos
            {
                let slot = out.get_mut(pos).ok_or(ErrCode::Failed)?;
                *slot = (literal_count - 1) as u8;
                literal_len_pos = None;
                literal_count = 0;
            }
            if repeat_count > 0
                && let Some(byte) = b
            {
                try_push(out, (127 + repeat_count) as u8)?;
                try_push(out, byte)?;
            }
        }
    }

    Ok(())
}

/// Decodes a PackBits stream matching `decodePackBits` with full input/output bounds checking.
pub(crate) fn decode_packbits(input: &[u8], expected: usize) -> LercResult<Vec<u8>> {
    // Each opcode+operand pair consumes at least 2 input bytes and expands to at most 129 bytes.
    if expected > (input.len() / 2).saturating_mul(129) {
        return Err(ErrCode::Failed);
    }
    let mut out = try_vec_zeroed::<u8>(expected)?;
    let mut i = 0usize;
    let mut curr = 0usize;

    while i < input.len() {
        let b = usize::from(*input.get(i).ok_or(ErrCode::Failed)?);
        i += 1;

        if b <= 127 {
            let run = b + 1;
            if run > expected - curr {
                return Err(ErrCode::Failed);
            }
            let end_in = i.checked_add(run).ok_or(ErrCode::Failed)?;
            let src = input.get(i..end_in).ok_or(ErrCode::Failed)?;
            let dst = out.get_mut(curr..curr + run).ok_or(ErrCode::Failed)?;
            dst.copy_from_slice(src);
            curr += run;
            i = end_in;
        } else {
            let run = (b - 127) + 1;
            if run > expected - curr {
                return Err(ErrCode::Failed);
            }
            let val = *input.get(i).ok_or(ErrCode::Failed)?;
            i += 1;
            let dst = out.get_mut(curr..curr + run).ok_or(ErrCode::Failed)?;
            dst.fill(val);
            curr += run;
        }
    }

    if curr != expected {
        return Err(ErrCode::Failed);
    }
    Ok(out)
}

/// Compresses one byte plane matching `fpl_EsriHuffman::EncodeHuffman`.
pub fn encode_huffman(input: &[u8], use_rle: bool) -> LercResult<Vec<u8>> {
    if input.is_empty() || input.len() > i32::MAX as usize {
        return Err(ErrCode::Failed);
    }

    let (histo, has_multiple) = compute_histo(input);
    if !has_multiple {
        let len_u32 = u32::try_from(input.len()).map_err(|_| ErrCode::Failed)?;
        let len_bytes = len_u32.to_le_bytes();
        let first_byte = *input.first().ok_or(ErrCode::Failed)?;
        let mut out = Vec::new();
        try_extend_from_slice(
            &mut out,
            &[
                HuffmanFirstByte::Rle as u8,
                first_byte,
                len_bytes[0],
                len_bytes[1],
                len_bytes[2],
                len_bytes[3],
            ],
        )?;
        return Ok(out);
    }

    let mut huffman = Huffman::new();
    huffman.compute_codes(&histo)?;
    let (num_bytes, _) = huffman.compute_compressed_size(&histo)?;

    if use_rle {
        let limit = num_bytes.min(input.len());
        if let Some(rle_len) = get_packbits_size(input, limit)
            && rle_len > 0
            && rle_len < num_bytes
            && rle_len < input.len()
        {
            let mut out = Vec::new();
            let cap = rle_len.checked_add(1).ok_or(ErrCode::Failed)?;
            out.try_reserve(cap).map_err(|_| ErrCode::Failed)?;
            try_push(&mut out, HuffmanFirstByte::PackBits as u8)?;
            encode_packbits(input, &mut out)?;
            return Ok(out);
        }
    }

    if num_bytes >= input.len() {
        let mut out = Vec::new();
        let cap = input.len().checked_add(1).ok_or(ErrCode::Failed)?;
        out.try_reserve(cap).map_err(|_| ErrCode::Failed)?;
        try_push(&mut out, HuffmanFirstByte::NoEncoding as u8)?;
        try_extend_from_slice(&mut out, input)?;
        return Ok(out);
    }

    let mut out = Vec::new();
    let cap = num_bytes.checked_add(1).ok_or(ErrCode::Failed)?;
    out.try_reserve(cap).map_err(|_| ErrCode::Failed)?;
    try_push(&mut out, HuffmanFirstByte::Normal as u8)?;
    huffman.write_code_table(&mut out, FPL_HUFFMAN_VERSION)?;

    let codes = huffman.codes();
    let mut writer = HuffmanBitWriter::new();
    for &val in input {
        let entry = *codes.get(usize::from(val)).ok_or(ErrCode::Failed)?;
        writer.push(&mut out, entry.code, u32::from(entry.len))?;
    }
    writer.finish(&mut out)?;

    Ok(out)
}

/// Decompresses one byte plane matching `fpl_EsriHuffman::DecodeHuffman`.
pub fn decode_huffman(input: &[u8], expected_output_size: usize) -> LercResult<Vec<u8>> {
    let mut reader = ByteReader::new(input);
    let kind = HuffmanFirstByte::from_u8(reader.read_u8()?)?;

    match kind {
        HuffmanFirstByte::Rle => {
            let val = reader.read_u8()?;
            let rle_size = reader.read_u32_le()? as usize;
            if rle_size != expected_output_size {
                return Err(ErrCode::Failed);
            }
            let mut out = Vec::new();
            out.try_reserve_exact(expected_output_size).map_err(|_| ErrCode::Failed)?;
            out.resize(expected_output_size, val);
            Ok(out)
        }
        HuffmanFirstByte::NoEncoding => {
            let payload = reader.read_bytes(expected_output_size)?;
            let mut out = Vec::new();
            try_extend_from_slice(&mut out, payload)?;
            Ok(out)
        }
        HuffmanFirstByte::PackBits => decode_packbits(reader.as_slice(), expected_output_size),
        HuffmanFirstByte::Normal => {
            let mut huffman = Huffman::new();
            huffman.read_code_table(&mut reader, FPL_HUFFMAN_VERSION)?;
            let _num_bits_lut = huffman.build_tree_from_codes()?;
            if expected_output_size > 0
                && reader.remaining() < expected_output_size.div_ceil(8).max(4)
            {
                return Err(ErrCode::Failed);
            }

            let mut out = try_vec_zeroed::<u8>(expected_output_size)?;
            let mut dec = HuffmanBitDecoder::new(&huffman, &reader)?;
            for dst in &mut out {
                let sym = dec.decode_next()?;
                *dst = u8::try_from(sym).map_err(|_| ErrCode::Failed)?;
            }
            Ok(out)
        }
    }
}
