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

//! LERC2 header parser/writer, `DataTypeUsed`/`ReduceDataType` mappers, and mask reader (`Lerc2.{h,cpp}`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::bitmask::BitMask;
use crate::error::{DataType, ErrCode, LercResult};
use crate::limits::{check_dimensions, check_little_endian, try_extend_from_slice, ByteReader};
use crate::rle;

/// 6-byte magic signature for LERC2 blobs (`Lerc2::FileKey`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC2_MAGIC: &[u8; 6] = b"Lerc2 ";

/// Current supported LERC2 format version (`Lerc2::CurrentVersion`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC2_CURRENT_VERSION: i32 = 6;

/// Maximum microblock edge length (`Lerc2.cpp:910,1684`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC2_MAX_MICRO_BLOCK_SIZE: i32 = 32;

/// Byte offset after the checksum field where Fletcher-32 hashing begins (`6 + 4 + 4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC2_CHECKSUM_OFFSET: usize = 14;

/// Image-level entropy coding selector (`Lerc2::ImageEncodeMode`, `Lerc2.h:144`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum ImageEncodeMode {
    Tiling = 0,
    DeltaHuffman = 1,
    Huffman = 2,
    DeltaDeltaHuffman = 3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ImageEncodeMode {
    /// Parses the serialized mode flag byte (`0..=3`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Some <==> value <= 3,
            ret matches Some(m) ==> (m as u8) == value,
    ))]
    pub const fn from_u8(value: u8) -> Option<Self> {
        match value {
            0 => Some(Self::Tiling),
            1 => Some(Self::DeltaHuffman),
            2 => Some(Self::Huffman),
            3 => Some(Self::DeltaDeltaHuffman),
            _ => None,
        }
    }
}

/// Parsed LERC2 band header (`Lerc2::HeaderInfo`, `Lerc2.h:103-132`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Lerc2HeaderInfo {
    pub version: i32,
    pub checksum: u32,
    pub n_rows: i32,
    pub n_cols: i32,
    pub n_depth: i32,
    pub num_valid_pixel: i32,
    pub micro_block_size: i32,
    pub blob_size: i32,
    pub n_blobs_more: i32,
    pub pass_no_data_values: u8,
    pub is_int: u8,
    pub reserved3: u8,
    pub reserved4: u8,
    pub dt: DataType,
    pub max_z_error: f64,
    pub z_min: f64,
    pub z_max: f64,
    pub no_data_val: f64,
    pub no_data_val_orig: f64,
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Spec version of `Lerc2HeaderInfo::header_size`.
    pub open spec fn spec_lerc2_header_size(version: i32) -> usize {
        if version >= 6 {
            90usize
        } else if version >= 4 {
            66usize
        } else if version >= 3 {
            62usize
        } else {
            58usize
        }
    }

    /// Spec version of `data_type_used`.
    pub open spec fn spec_data_type_used(dt: DataType, tc: u8) -> Option<DataType> {
        match dt {
            DataType::Char => Some(DataType::Char),
            DataType::UChar => Some(DataType::UChar),
            DataType::Short => match tc {
                0 => Some(DataType::Short),
                1 => Some(DataType::UChar),
                2 => Some(DataType::Char),
                _ => None,
            },
            DataType::UShort => match tc {
                0 => Some(DataType::UShort),
                1 => Some(DataType::UChar),
                _ => None,
            },
            DataType::Int => match tc {
                0 => Some(DataType::Int),
                1 => Some(DataType::UShort),
                2 => Some(DataType::Short),
                3 => Some(DataType::UChar),
                4 => Some(DataType::Char),
                _ => None,
            },
            DataType::UInt => match tc {
                0 => Some(DataType::UInt),
                1 => Some(DataType::UShort),
                2 => Some(DataType::UChar),
                _ => None,
            },
            DataType::Float => match tc {
                0 => Some(DataType::Float),
                1 => Some(DataType::Short),
                _ => Some(DataType::UChar),
            },
            DataType::Double => match tc {
                0 => Some(DataType::Double),
                1 => Some(DataType::Float),
                2 => Some(DataType::Int),
                3 => Some(DataType::Short),
                4 => Some(DataType::Char),
                _ => None,
            },
        }
    }

    /// Validity predicate established by `read_header` on every parsed `Lerc2HeaderInfo`.
    pub open spec fn spec_valid_header(h: Lerc2HeaderInfo) -> bool {
        &&& 0 <= h.version && h.version <= LERC2_CURRENT_VERSION
        &&& h.n_rows > 0 && h.n_cols > 0 && h.n_depth > 0
        &&& 0 <= h.num_valid_pixel
        &&& (h.num_valid_pixel as int) <= (h.n_rows as int) * (h.n_cols as int)
        &&& 1 <= h.micro_block_size && h.micro_block_size <= LERC2_MAX_MICRO_BLOCK_SIZE
        &&& h.blob_size > 0
        &&& (h.n_depth as int) * (h.n_cols as int) * (h.n_rows as int) * (h.dt.spec_size_bytes() as int) <= crate::limits::MAX_BAND_BYTES as int
        &&& (h.n_depth as int) * (h.n_cols as int) * (h.n_rows as int) * (h.dt.spec_size_bytes() as int) <= isize::MAX as int
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Lerc2HeaderInfo {
    /// Zero-initialized header struct (`Lerc2::HeaderInfo::RawInit`, `Lerc2.h:128`).
    #[must_use]
    pub const fn raw_init() -> Self {
        Self {
            version: 0,
            checksum: 0,
            n_rows: 0,
            n_cols: 0,
            n_depth: 0,
            num_valid_pixel: 0,
            micro_block_size: 0,
            blob_size: 0,
            n_blobs_more: 0,
            pass_no_data_values: 0,
            is_int: 0,
            reserved3: 0,
            reserved4: 0,
            dt: DataType::Char,
            max_z_error: 0.0,
            z_min: 0.0,
            z_max: 0.0,
            no_data_val: 0.0,
            no_data_val_orig: 0.0,
        }
    }

    /// Exact serialized header byte size for `version` (`Lerc2::ComputeNumBytesHeaderToWrite`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == spec_lerc2_header_size(version),
    ))]
    pub const fn header_size(version: i32) -> usize {
        let mut num_bytes = 6 + 4; // "Lerc2 " + version
        if version >= 3 {
            num_bytes += 4; // checksum
        }
        num_bytes += if version >= 4 { 7 * 4 } else { 6 * 4 };
        if version >= 6 {
            num_bytes += 4 + 4 + 5 * 8; // nBlobsMore + flags[4] + 5 doubles
        } else {
            num_bytes += 3 * 8; // 3 doubles
        }
        num_bytes
    }

    /// Returns `true` when 8-bit lossless Huffman image modes are eligible (`Lerc2.h:130`).
    #[must_use]
    pub const fn try_huffman_int(&self) -> bool {
        self.version >= 2
            && matches!(self.dt, DataType::Char | DataType::UChar)
            && self.max_z_error == 0.5
    }

    /// Returns `true` when v6 lossless floating-point (`FPL`) mode is eligible (`Lerc2.h:131`).
    #[must_use]
    pub const fn try_huffman_flt(&self) -> bool {
        self.version >= 6
            && matches!(self.dt, DataType::Float | DataType::Double)
            && self.max_z_error == 0.0
    }
}

/// Maps `(base_dt, bits67)` to the quantized offset wire type (`Lerc2::GetDataTypeUsed`).
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_data_type_used(dt, tc),
))]
pub const fn data_type_used(dt: DataType, tc: u8) -> Option<DataType> {
    let tc_i32 = tc as i32;
    let base = dt as i32;
    match dt {
        DataType::Char | DataType::UChar => Some(dt),
        DataType::Short | DataType::Int => DataType::from_i32(base - tc_i32),
        DataType::UShort | DataType::UInt => DataType::from_i32(base - 2 * tc_i32),
        DataType::Float => match tc {
            0 => Some(DataType::Float),
            1 => Some(DataType::Short),
            _ => Some(DataType::UChar),
        },
        DataType::Double => {
            if tc == 0 {
                Some(DataType::Double)
            } else {
                DataType::from_i32(base - 2 * tc_i32 + 1)
            }
        }
    }
}

/// Reads a single variable-width little-endian scalar widened to `f64`
/// (`Lerc2::ReadVariableDataType`, `Lerc2.h:619-682`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok <==> old(reader).spec_buf().len() >= dt_used.spec_size_bytes(),
        ret is Ok ==> final(reader).spec_buf() =~= old(reader).spec_buf().skip(dt_used.spec_size_bytes() as int),
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed && final(reader).spec_buf() == old(reader).spec_buf(),
))]
pub fn read_variable_data_type(reader: &mut ByteReader<'_>, dt_used: DataType) -> LercResult<f64> {
    match dt_used {
        DataType::Char => Ok(f64::from(i8::from_le_bytes(reader.read_array::<1>()?))),
        DataType::UChar => Ok(f64::from(reader.read_u8()?)),
        DataType::Short => Ok(f64::from(reader.read_i16_le()?)),
        DataType::UShort => Ok(f64::from(reader.read_u16_le()?)),
        DataType::Int => Ok(f64::from(reader.read_i32_le()?)),
        DataType::UInt => Ok(f64::from(reader.read_u32_le()?)),
        DataType::Float => Ok(f64::from(reader.read_f32_le()?)),
        DataType::Double => reader.read_f64_le(),
    }
}

/// Selects the smallest wire representation holding `z` losslessly given `dt`
/// (`Lerc2::ReduceDataType`, `Lerc2.h:459-516`), returning `(bits67, dt_reduced)`.
#[must_use]
#[allow(clippy::manual_range_contains)] // Verus vstd lacks RangeInclusive::contains
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret.0 <= 3u8,
        spec_data_type_used(dt, ret.0) == Some(ret.1),
        ret.1.spec_size_bytes() <= dt.spec_size_bytes(),
))]
pub fn reduce_data_type(z: f64, dt: DataType) -> (u8, DataType) {
    let b: u8 = if z >= 0.0 && z <= 255.0 { z as u8 } else { 0 };
    match dt {
        DataType::Char | DataType::UChar => (0, dt),
        DataType::Short => {
            let c: i8 = if z >= -128.0 && z <= 127.0 { z as i8 } else { 0 };
            if f64::from(c) == z {
                (2, DataType::Char)
            } else if f64::from(b) == z {
                (1, DataType::UChar)
            } else {
                (0, DataType::Short)
            }
        }
        DataType::UShort => {
            if f64::from(b) == z {
                (1, DataType::UChar)
            } else {
                (0, DataType::UShort)
            }
        }
        DataType::Int => {
            let s: i16 = if z >= -32768.0 && z <= 32767.0 { z as i16 } else { 0 };
            let us: u16 = if z >= 0.0 && z <= 65535.0 { z as u16 } else { 0 };
            if f64::from(b) == z {
                (3, DataType::UChar)
            } else if f64::from(s) == z {
                (2, DataType::Short)
            } else if f64::from(us) == z {
                (1, DataType::UShort)
            } else {
                (0, DataType::Int)
            }
        }
        DataType::UInt => {
            let us: u16 = if z >= 0.0 && z <= 65535.0 { z as u16 } else { 0 };
            if f64::from(b) == z {
                (2, DataType::UChar)
            } else if f64::from(us) == z {
                (1, DataType::UShort)
            } else {
                (0, DataType::UInt)
            }
        }
        DataType::Float => {
            let s: i16 = if z >= -32768.0 && z <= 32767.0 { z as i16 } else { 0 };
            if f64::from(b) == z {
                (2, DataType::UChar)
            } else if f64::from(s) == z {
                (1, DataType::Short)
            } else {
                (0, DataType::Float)
            }
        }
        DataType::Double => {
            let s: i16 = if z >= -32768.0 && z <= 32767.0 { z as i16 } else { 0 };
            let l: i32 = if z >= f64::from(i32::MIN) && z <= f64::from(i32::MAX) {
                z as i32
            } else {
                0
            };
            let f: f32 = if z >= f64::from(f32::MIN) && z <= f64::from(f32::MAX) {
                z as f32
            } else {
                0.0
            };
            if f64::from(s) == z {
                (3, DataType::Short)
            } else if f64::from(l) == z {
                (2, DataType::Int)
            } else if f64::from(f) == z {
                (1, DataType::Float)
            } else {
                (0, DataType::Double)
            }
        }
    }
}

/// Writes `z` encoded as `dt_used` in little-endian wire order
/// (`Lerc2::WriteVariableDataType`, `Lerc2.h:548-614`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok ==> final(out)@.len() == old(out)@.len() + dt_used.spec_size_bytes(),
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
))]
pub fn write_variable_data_type(out: &mut Vec<u8>, z: f64, dt_used: DataType) -> LercResult<()> {
    match dt_used {
        DataType::Char => try_extend_from_slice(out, &(z as i8).to_le_bytes()),
        DataType::UChar => try_extend_from_slice(out, &(z as u8).to_le_bytes()),
        DataType::Short => try_extend_from_slice(out, &(z as i16).to_le_bytes()),
        DataType::UShort => try_extend_from_slice(out, &(z as u16).to_le_bytes()),
        DataType::Int => try_extend_from_slice(out, &(z as i32).to_le_bytes()),
        DataType::UInt => try_extend_from_slice(out, &(z as u32).to_le_bytes()),
        DataType::Float => try_extend_from_slice(out, &(z as f32).to_le_bytes()),
        DataType::Double => try_extend_from_slice(out, &z.to_le_bytes()),
    }
}

/// Serializes a LERC2 `v2..=v6` header with zeroed `checksum` placeholder
/// (`Lerc2::WriteHeader`, `Lerc2.cpp:724-786`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok ==> (
            2 <= header.version && header.version <= LERC2_CURRENT_VERSION
            && final(out)@.len() == old(out)@.len() + spec_lerc2_header_size(header.version)
        ),
        ret is Err ==> ret.unwrap_err() == ErrCode::Failed,
))]
pub fn write_header(out: &mut Vec<u8>, header: &Lerc2HeaderInfo) -> LercResult<()> {
    check_little_endian()?;
    if header.version < 2 || header.version > LERC2_CURRENT_VERSION {
        return Err(ErrCode::Failed);
    }

    let hdr_bytes = Lerc2HeaderInfo::header_size(header.version);
    if out.try_reserve(hdr_bytes).is_err() {
        return Err(ErrCode::Failed);
    }

    try_extend_from_slice(out, LERC2_MAGIC)?;
    try_extend_from_slice(out, &header.version.to_le_bytes())?;
    if header.version >= 3 {
        try_extend_from_slice(out, &0_u32.to_le_bytes())?;
    }

    try_extend_from_slice(out, &header.n_rows.to_le_bytes())?;
    try_extend_from_slice(out, &header.n_cols.to_le_bytes())?;
    if header.version >= 4 {
        try_extend_from_slice(out, &header.n_depth.to_le_bytes())?;
    }
    try_extend_from_slice(out, &header.num_valid_pixel.to_le_bytes())?;
    try_extend_from_slice(out, &header.micro_block_size.to_le_bytes())?;
    try_extend_from_slice(out, &header.blob_size.to_le_bytes())?;
    try_extend_from_slice(out, &(header.dt as i32).to_le_bytes())?;
    if header.version >= 6 {
        try_extend_from_slice(out, &header.n_blobs_more.to_le_bytes())?;
        try_extend_from_slice(
            out,
            &[header.pass_no_data_values, header.is_int, header.reserved3, header.reserved4],
        )?;
    }

    try_extend_from_slice(out, &header.max_z_error.to_le_bytes())?;
    try_extend_from_slice(out, &header.z_min.to_le_bytes())?;
    try_extend_from_slice(out, &header.z_max.to_le_bytes())?;
    if header.version >= 6 {
        try_extend_from_slice(out, &header.no_data_val.to_le_bytes())?;
        try_extend_from_slice(out, &header.no_data_val_orig.to_le_bytes())?;
    }

    Ok(())
}

/// Parses and validates a LERC2 band header (`Lerc2::ReadHeader`, `Lerc2.cpp:790-917`).
///
/// Accepts `version in 0..=6` matching C++ (`Lerc2::GetHeaderInfo` / `Lerc::GetLercInfo` accept
/// `v0`, while callers performing full decode must enforce `version >= 1`).
#[allow(clippy::manual_range_contains)] // Verus vstd lacks RangeInclusive::contains
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok(h) => {
                &&& spec_valid_header(h)
                &&& old(reader).spec_buf().len() >= spec_lerc2_header_size(h.version)
                &&& final(reader).spec_buf().len() == old(reader).spec_buf().len() - spec_lerc2_header_size(h.version)
            },
            Err(e) => e == ErrCode::Failed,
        }
))]
pub fn read_header(reader: &mut ByteReader<'_>) -> LercResult<Lerc2HeaderInfo> {
    check_little_endian()?;

    let magic = reader.read_array::<6>()?;
    if magic[0] != LERC2_MAGIC[0]
        || magic[1] != LERC2_MAGIC[1]
        || magic[2] != LERC2_MAGIC[2]
        || magic[3] != LERC2_MAGIC[3]
        || magic[4] != LERC2_MAGIC[4]
        || magic[5] != LERC2_MAGIC[5]
    {
        return Err(ErrCode::Failed);
    }

    let version = reader.read_i32_le()?;
    if version < 0 || version > LERC2_CURRENT_VERSION {
        return Err(ErrCode::Failed);
    }

    let checksum = if version >= 3 { reader.read_u32_le()? } else { 0 };

    let n_rows = reader.read_i32_le()?;
    let n_cols = reader.read_i32_le()?;
    let n_depth = if version >= 4 { reader.read_i32_le()? } else { 1 };
    let num_valid_pixel = reader.read_i32_le()?;
    let micro_block_size = reader.read_i32_le()?;
    let blob_size = reader.read_i32_le()?;
    let dt_i32 = reader.read_i32_le()?;
    let n_blobs_more = if version >= 6 { reader.read_i32_le()? } else { 0 };

    let [pass_no_data_values, is_int, reserved3, reserved4] =
        if version >= 6 { reader.read_array::<4>()? } else { [0u8; 4] };

    let max_z_error = reader.read_f64_le()?;
    let z_min = reader.read_f64_le()?;
    let z_max = reader.read_f64_le()?;
    let no_data_val = if version >= 6 { reader.read_f64_le()? } else { 0.0 };
    let no_data_val_orig = if version >= 6 { reader.read_f64_le()? } else { 0.0 };

    if n_rows <= 0
        || n_cols <= 0
        || n_depth <= 0
        || num_valid_pixel < 0
        || micro_block_size < 1
        || micro_block_size > LERC2_MAX_MICRO_BLOCK_SIZE
        || blob_size <= 0
    {
        return Err(ErrCode::Failed);
    }

    let dt = DataType::from_i32(dt_i32).ok_or(ErrCode::Failed)?;
    let elem_size = dt.size_bytes();
    let Ok(_num_values) = check_dimensions(n_depth, n_cols, n_rows, elem_size) else {
        return Err(ErrCode::Failed);
    };

    #[cfg(verus_keep_ghost)]
    proof! {
        assert((n_rows as int) * (n_cols as int) <= u64::MAX as int) by (nonlinear_arith)
            requires 0 < n_rows <= i32::MAX, 0 < n_cols <= i32::MAX;
        assert(
            (n_depth as int) * (n_cols as int) * (n_rows as int) * (elem_size as int)
                == (_num_values as int) * (elem_size as int)
        ) by (nonlinear_arith)
            requires _num_values as int == (n_depth as int) * (n_rows as int) * (n_cols as int);
    }
    let num_pixels = (n_rows as u64) * (n_cols as u64);
    if (num_valid_pixel as u64) > num_pixels {
        return Err(ErrCode::Failed);
    }

    Ok(Lerc2HeaderInfo {
        version,
        checksum,
        n_rows,
        n_cols,
        n_depth,
        num_valid_pixel,
        micro_block_size,
        blob_size,
        n_blobs_more,
        pass_no_data_values,
        is_int,
        reserved3,
        reserved4,
        dt,
        max_z_error,
        z_min,
        z_max,
        no_data_val,
        no_data_val_orig,
    })
}

/// Peeks a band header and `bHasMask` flag without advancing an external cursor
/// (`Lerc2::GetHeaderInfo`, `Lerc2.cpp:496-510`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok((h, _)) => spec_valid_header(h),
            Err(e) => e == ErrCode::Failed,
        }
))]
pub fn peek_header_info(blob: &[u8]) -> LercResult<(Lerc2HeaderInfo, bool)> {
    let mut reader = ByteReader::new(blob);
    let header = read_header(&mut reader)?;
    let num_bytes_mask = reader.read_i32_le()?;
    if num_bytes_mask < 0 {
        return Err(ErrCode::Failed);
    }
    Ok((header, num_bytes_mask > 0))
}

/// Reads or updates the per-band validity mask (`Lerc2::ReadMask`, `Lerc2.cpp:961-1008`).
///
/// When `0 < num_valid_pixel < w * h` and `num_bytes_mask == 0`, reuses `bit_mask` from a prior
/// band (or keeps the zero-initialized bitmask on band 0), matching C++ `ReadMask`. Similarly, when
/// `num_bytes_mask > 0` on a reused `bit_mask`, existing bytes are overwritten only up to the RLE
/// output length (matching `Lerc2.cpp:983-997`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    requires
        old(bit_mask).inv(),
    ensures
        final(bit_mask).inv(),
        ret is Ok ==> (
            header.n_cols > 0 && header.n_rows > 0
            && final(bit_mask).spec_width() == header.n_cols as usize
            && final(bit_mask).spec_height() == header.n_rows as usize
        ),
))]
pub fn read_mask(
    reader: &mut ByteReader<'_>,
    header: &Lerc2HeaderInfo,
    bit_mask: &mut BitMask,
) -> LercResult<()> {
    if header.n_rows <= 0 || header.n_cols <= 0 || header.num_valid_pixel < 0 {
        return Err(ErrCode::Failed);
    }
    let w = header.n_cols as usize;
    let h = header.n_rows as usize;
    let total_pixels = w.checked_mul(h).ok_or(ErrCode::Failed)?;
    let num_valid = header.num_valid_pixel as usize;
    if num_valid > total_pixels {
        return Err(ErrCode::Failed);
    }

    let num_bytes_mask = reader.read_i32_le()?;
    if num_bytes_mask < 0 {
        return Err(ErrCode::Failed);
    }
    if (num_valid == 0 || num_valid == total_pixels) && num_bytes_mask != 0 {
        return Err(ErrCode::Failed);
    }
    if reader.remaining() < (num_bytes_mask as usize) {
        return Err(ErrCode::Failed);
    }

    if bit_mask.width() != w || bit_mask.height() != h {
        *bit_mask = BitMask::try_new_zeroed(w, h)?;
    }

    if num_valid == 0 {
        bit_mask.set_all_invalid();
    } else if num_valid == total_pixels {
        bit_mask.set_all_valid();
    } else if num_bytes_mask > 0 {
        let mask_bytes = reader.read_bytes(num_bytes_mask as usize)?;
        let _ = rle::decompress_into(mask_bytes, bit_mask.as_bytes_mut())?;
    }

    Ok(())
}

#[cfg(test)]
#[path = "header_tests.rs"]
mod tests;
