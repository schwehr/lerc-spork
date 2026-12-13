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

//! Legacy LERC1 `CntZImage` parser and tile decoder (`Lerc1Decode/CntZImage.cpp`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;

use crate::bitmask::BitMask;
use crate::error::{ErrCode, LercResult};
use crate::lerc1::bitstuffer;
use crate::limits::{
    check_lerc1_dimensions, check_little_endian, try_resize_zeroed, ByteReader, LERC1_CNTZ_SIZE,
    LERC1_MAX_DIM, MAX_BAND_BYTES,
};
use crate::rle;

/// Selects which parts of a LERC1 band stream to decode (`CntZImage::read`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BandPart {
    /// Band 0: decodes both the validity/count (`cnt`) part and elevation (`z`) part.
    CntAndZ,
    /// Subsequent bands (`iBand > 0`): reuses band 0's `cnt` grid and decodes only `z`.
    ZOnly,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum TilePart {
    Cnt,
    Z,
}

/// 10-byte magic header for LERC1 `CntZImage` streams.
pub const LERC1_MAGIC: &[u8; 10] = b"CntZImage ";

/// Expected format version for `CntZImage`.
pub const LERC1_VERSION: i32 = 11;

/// Expected image enum (`Image::CNT_Z == 8`).
pub const LERC1_TYPE_CNTZ: i32 = 8;

/// Minimum byte length of band 0 (`34 + 16 + 16 + 1 = 67`, `CntZImage.cpp:58-69`).
pub const LERC1_HEADER_SIZE_BAND0: usize = 67;

/// Minimum byte length of subsequent `onlyZPart` bands (`34 + 16 + 1 = 51`).
pub const LERC1_HEADER_SIZE_BAND1: usize = 51;

/// Maximum per-part payload size (`1 GiB`, `CntZImage.cpp:165`).
pub const LERC1_MAX_PART_BYTES: i32 = 1 << 30;

/// Maximum accepted `maxZErrorInFile` (`CntZImage.cpp:121`, `Lerc.cpp:195`).
pub const LERC1_MAX_Z_ERROR_LIMIT: f64 = 1e12;

/// Single LERC1 pixel `(cnt, z)` pair (`struct CntZ`).
#[derive(Copy, Clone, Debug, Default, PartialEq)]
pub struct CntZ {
    pub cnt: f32,
    pub z: f32,
}

/// Parsed 34-byte LERC1 band header.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct CntZHeader {
    pub width: i32,
    pub height: i32,
    pub max_z_error: f64,
}

/// Decoded single-band LERC1 count/elevation buffer matching `LercNS::CntZImage`.
#[derive(Clone, Debug, Default)]
pub struct CntZImage {
    width: usize,
    height: usize,
    data: Vec<CntZ>,
    tmp_data_vec: Vec<u32>,
    decoder_can_ignore_mask: bool,
}

impl CntZImage {
    /// Creates an empty `CntZImage`.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            width: 0,
            height: 0,
            data: Vec::new(),
            tmp_data_vec: Vec::new(),
            decoder_can_ignore_mask: false,
        }
    }

    /// Image width in pixels.
    #[must_use]
    pub const fn width(&self) -> usize {
        self.width
    }

    /// Image height in pixels.
    #[must_use]
    pub const fn height(&self) -> usize {
        self.height
    }

    /// Total number of pixels (`width * height`).
    #[must_use]
    pub const fn num_pixels(&self) -> usize {
        self.data.len()
    }

    /// Decoded `(cnt, z)` pixel slice in row-major order.
    #[must_use]
    pub fn pixels(&self) -> &[CntZ] {
        &self.data
    }

    /// Reads one LERC1 band from `reader` (`CntZImage::read`, `CntZImage.cpp:73-217`).
    pub fn read(
        &mut self,
        reader: &mut ByteReader<'_>,
        max_z_error_limit: f64,
        part: BandPart,
    ) -> LercResult<CntZHeader> {
        let header = read_header(reader, max_z_error_limit)?;

        match part {
            BandPart::CntAndZ => {
                let num_pixels = check_lerc1_dimensions(header.width, header.height)?;
                // Reset dims before `try_resize_zeroed` clears `self.data` so OOM never leaves stale
                // `width`/`height` mismatching `data.len()` (`TImage::resize`, `TImage.hpp:88-90`).
                self.width = 0;
                self.height = 0;
                try_resize_zeroed(&mut self.data, num_pixels)?;
                self.width = header.width as usize;
                self.height = header.height as usize;
            }
            BandPart::ZOnly => {
                if self.width == 0
                    || self.height == 0
                    || self.data.len() != self.width * self.height
                {
                    return Err(ErrCode::Failed);
                }
            }
        }

        // Must reset on every band so `ZOnly` bands always respect `cnt > 0.0` (`CntZImage.cpp:130`).
        self.decoder_can_ignore_mask = false;

        let active_w = self.width;
        let active_h = self.height;

        for tile_part in [TilePart::Cnt, TilePart::Z] {
            if tile_part == TilePart::Cnt && part == BandPart::ZOnly {
                continue;
            }

            let num_tiles_vert = reader.read_i32_le()?;
            let num_tiles_hori = reader.read_i32_le()?;
            let num_bytes = reader.read_i32_le()?;
            let max_val_in_img = reader.read_f32_le()?;

            if !(0..=LERC1_MAX_PART_BYTES).contains(&num_bytes)
                || !(0..=active_h as i32).contains(&num_tiles_vert)
                || !(0..=active_w as i32).contains(&num_tiles_hori)
            {
                return Err(ErrCode::Failed);
            }

            let part_bytes = reader.read_bytes(num_bytes as usize)?;

            if tile_part == TilePart::Cnt && num_tiles_vert == 0 && num_tiles_hori == 0 {
                if num_bytes == 0 {
                    for px in &mut self.data {
                        px.cnt = max_val_in_img;
                    }
                    if max_val_in_img > 0.0 {
                        self.decoder_can_ignore_mask = true;
                    }
                } else {
                    let mut bit_mask = BitMask::try_new_zeroed(active_w, active_h)?;
                    let _ = rle::decompress_into(part_bytes, bit_mask.as_bytes_mut())?;
                    for (k, px) in self.data.iter_mut().enumerate() {
                        px.cnt = if bit_mask.is_valid(k) { 1.0 } else { 0.0 };
                    }
                }
            } else {
                self.read_tiles(
                    tile_part,
                    header.max_z_error,
                    num_tiles_vert as usize,
                    num_tiles_hori as usize,
                    max_val_in_img,
                    part_bytes,
                )?;
            }
        }

        self.tmp_data_vec.clear();
        Ok(header)
    }

    fn read_tiles(
        &mut self,
        tile_part: TilePart,
        max_z_error_in_file: f64,
        num_tiles_vert: usize,
        num_tiles_hori: usize,
        max_val_in_img: f32,
        part_bytes: &[u8],
    ) -> LercResult<()> {
        if num_tiles_vert == 0 || num_tiles_hori == 0 {
            return Err(ErrCode::Failed);
        }

        let mut part_reader = ByteReader::new(part_bytes);
        let nominal_h = self.height / num_tiles_vert;
        let nominal_w = self.width / num_tiles_hori;

        for i_tile in 0..=num_tiles_vert {
            let row0 = i_tile * nominal_h;
            let tile_h =
                if i_tile == num_tiles_vert { self.height % num_tiles_vert } else { nominal_h };
            if tile_h == 0 {
                continue;
            }

            for j_tile in 0..=num_tiles_hori {
                let col0 = j_tile * nominal_w;
                let tile_w =
                    if j_tile == num_tiles_hori { self.width % num_tiles_hori } else { nominal_w };
                if tile_w == 0 {
                    continue;
                }

                match tile_part {
                    TilePart::Z => self.read_z_tile(
                        &mut part_reader,
                        row0,
                        tile_h,
                        col0,
                        tile_w,
                        max_z_error_in_file,
                        max_val_in_img,
                    )?,
                    TilePart::Cnt => {
                        self.read_cnt_tile(&mut part_reader, row0, tile_h, col0, tile_w)?
                    }
                }
            }
        }

        if part_reader.remaining() != 0 {
            return Err(ErrCode::Failed);
        }
        Ok(())
    }

    fn read_cnt_tile(
        &mut self,
        reader: &mut ByteReader<'_>,
        row0: usize,
        tile_h: usize,
        col0: usize,
        tile_w: usize,
    ) -> LercResult<()> {
        let num_pixel = tile_h * tile_w;
        let compr_flag = reader.read_u8()?;

        // `comprFlag == 2` leaves `cnt` zeroed from `try_resize_zeroed`.
        if compr_flag == 2 {
            return Ok(());
        }

        if compr_flag == 3 || compr_flag == 4 {
            let fill = CntZ { cnt: if compr_flag == 3 { -1.0 } else { 1.0 }, z: 0.0 };
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?.fill(fill);
            }
            return Ok(());
        }

        if (compr_flag & 63) > 4 {
            return Err(ErrCode::Failed);
        }

        if compr_flag == 0 {
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    px.cnt = reader.read_f32_le()?;
                }
            }
        } else {
            let n = flt_byte_count(compr_flag >> 6);
            let offset = read_flt(reader, n)?;
            bitstuffer::read_into(reader, &mut self.tmp_data_vec, num_pixel)?;
            if self.tmp_data_vec.len() < num_pixel {
                return Err(ErrCode::Failed);
            }
            let mut src_iter = self.tmp_data_vec.iter().copied();
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    let code = src_iter.next().ok_or(ErrCode::Failed)?;
                    px.cnt = offset + (code as f32);
                }
            }
        }

        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn read_z_tile(
        &mut self,
        reader: &mut ByteReader<'_>,
        row0: usize,
        tile_h: usize,
        col0: usize,
        tile_w: usize,
        max_z_error_in_file: f64,
        max_z_in_img: f32,
    ) -> LercResult<()> {
        let max_num_pixel = tile_h * tile_w;
        let raw_flag = reader.read_u8()?;
        let bits67 = raw_flag >> 6;
        let compr_flag = raw_flag & 63;

        if compr_flag == 2 {
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    if px.cnt > 0.0 {
                        px.z = 0.0;
                    }
                }
            }
            return Ok(());
        }

        if compr_flag > 3 {
            return Err(ErrCode::Failed);
        }

        if compr_flag == 0 {
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    if px.cnt > 0.0 {
                        px.z = reader.read_f32_le()?;
                    }
                }
            }
            return Ok(());
        }

        let offset = read_flt(reader, flt_byte_count(bits67))?;
        if compr_flag == 3 {
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    if px.cnt > 0.0 {
                        px.z = offset;
                    }
                }
            }
            return Ok(());
        }

        bitstuffer::read_into(reader, &mut self.tmp_data_vec, max_num_pixel)?;
        let inv_scale = 2.0 * max_z_error_in_file;

        if self.decoder_can_ignore_mask {
            if self.tmp_data_vec.len() != max_num_pixel {
                return Err(ErrCode::Failed);
            }
            let mut src_iter = self.tmp_data_vec.iter().copied();
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    let code = src_iter.next().ok_or(ErrCode::Failed)?;
                    // Non-FMA oracle: separate multiplication and addition.
                    let z = (f64::from(offset) + f64::from(code) * inv_scale) as f32;
                    px.z = c_min_f32(z, max_z_in_img);
                }
            }
        } else {
            let mut src_iter = self.tmp_data_vec.iter().copied();
            for r in row0..row0 + tile_h {
                let start = r * self.width + col0;
                let row = self.data.get_mut(start..start + tile_w).ok_or(ErrCode::Failed)?;
                for px in row {
                    if px.cnt > 0.0 {
                        let code = src_iter.next().ok_or(ErrCode::Failed)?;
                        let z = (f64::from(offset) + f64::from(code) * inv_scale) as f32;
                        px.z = c_min_f32(z, max_z_in_img);
                    }
                }
            }
        }

        Ok(())
    }
}

/// Parses and validates the 34-byte LERC1 header (`CntZImage::read(..., onlyHeader=true)`).
pub fn read_header(reader: &mut ByteReader<'_>, max_z_error_limit: f64) -> LercResult<CntZHeader> {
    check_little_endian()?;

    let magic = reader.read_array::<10>()?;
    if &magic != LERC1_MAGIC {
        return Err(ErrCode::Failed);
    }

    let version = reader.read_i32_le()?;
    let img_type = reader.read_i32_le()?;
    let height = reader.read_i32_le()?;
    let width = reader.read_i32_le()?;
    let max_z_error = reader.read_f64_le()?;

    if version != LERC1_VERSION || img_type != LERC1_TYPE_CNTZ {
        return Err(ErrCode::Failed);
    }
    if !(0..=LERC1_MAX_DIM).contains(&width) || !(0..=LERC1_MAX_DIM).contains(&height) {
        return Err(ErrCode::Failed);
    }
    if (width as u64) * (height as u64) * LERC1_CNTZ_SIZE > MAX_BAND_BYTES {
        return Err(ErrCode::Failed);
    }
    // Match C++ `if (maxZErrorInFile > maxZError)`: `NaN` evaluates `false` (allowed in C++).
    if max_z_error > max_z_error_limit {
        return Err(ErrCode::Failed);
    }

    Ok(CntZHeader { width, height, max_z_error })
}

/// Peeks and validates band 0's 34-byte LERC1 header without allocating pixel storage.
pub(crate) fn peek_header(blob: &[u8]) -> LercResult<CntZHeader> {
    if blob.len() < LERC1_HEADER_SIZE_BAND0 {
        return Err(ErrCode::Failed);
    }
    let mut reader = ByteReader::new(blob);
    read_header(&mut reader, LERC1_MAX_Z_ERROR_LIMIT)
}

const fn flt_byte_count(bits67: u8) -> usize {
    if bits67 == 0 {
        4
    } else {
        3 - (bits67 as usize)
    }
}

fn read_flt(reader: &mut ByteReader<'_>, num_bytes: usize) -> LercResult<f32> {
    match num_bytes {
        // Google3 `-funsigned-char` oracle: 1-byte `offset` decodes as `0.0..=255.0`.
        1 => Ok(f32::from(reader.read_u8()?)),
        2 => Ok(f32::from(reader.read_i16_le()?)),
        4 => reader.read_f32_le(),
        _ => Err(ErrCode::Failed),
    }
}

/// Matches C++ `std::min(a, b)` (`b < a ? b : a`).
#[inline]
fn c_min_f32(a: f32, b: f32) -> f32 {
    if b < a {
        b
    } else {
        a
    }
}

#[cfg(test)]
#[path = "cntz_image_tests.rs"]
mod tests;
