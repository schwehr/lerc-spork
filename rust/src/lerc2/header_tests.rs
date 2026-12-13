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

use alloc::vec::Vec;

use super::*;
use crate::checksum::compute_checksum_fletcher32;

#[derive(Copy, Clone)]
struct HeaderSpec {
    version: i32,
    n_rows: i32,
    n_cols: i32,
    n_depth: i32,
    num_valid_pixel: i32,
    micro_block_size: i32,
    blob_size: i32,
    dt: DataType,
    n_blobs_more: i32,
    pass_no_data_values: u8,
    max_z_error: f64,
    z_min: f64,
    z_max: f64,
    no_data_val: f64,
    no_data_val_orig: f64,
}

impl Default for HeaderSpec {
    fn default() -> Self {
        Self {
            version: 6,
            n_rows: 4,
            n_cols: 4,
            n_depth: 1,
            num_valid_pixel: 16,
            micro_block_size: 8,
            blob_size: 128,
            dt: DataType::Int,
            n_blobs_more: 0,
            pass_no_data_values: 0,
            max_z_error: 0.5,
            z_min: 1.0,
            z_max: 10.0,
            no_data_val: 0.0,
            no_data_val_orig: 0.0,
        }
    }
}

fn build_header_bytes(spec: HeaderSpec, tail: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(LERC2_MAGIC);
    out.extend_from_slice(&spec.version.to_le_bytes());
    if spec.version >= 3 {
        out.extend_from_slice(&0_u32.to_le_bytes());
    }
    out.extend_from_slice(&spec.n_rows.to_le_bytes());
    out.extend_from_slice(&spec.n_cols.to_le_bytes());
    if spec.version >= 4 {
        out.extend_from_slice(&spec.n_depth.to_le_bytes());
    }
    out.extend_from_slice(&spec.num_valid_pixel.to_le_bytes());
    out.extend_from_slice(&spec.micro_block_size.to_le_bytes());
    out.extend_from_slice(&spec.blob_size.to_le_bytes());
    out.extend_from_slice(&(spec.dt as i32).to_le_bytes());
    if spec.version >= 6 {
        out.extend_from_slice(&spec.n_blobs_more.to_le_bytes());
        out.extend_from_slice(&[spec.pass_no_data_values, 0, 0, 0]);
    }
    out.extend_from_slice(&spec.max_z_error.to_le_bytes());
    out.extend_from_slice(&spec.z_min.to_le_bytes());
    out.extend_from_slice(&spec.z_max.to_le_bytes());
    if spec.version >= 6 {
        out.extend_from_slice(&spec.no_data_val.to_le_bytes());
        out.extend_from_slice(&spec.no_data_val_orig.to_le_bytes());
    }
    out.extend_from_slice(tail);
    if spec.version >= 3 && out.len() > LERC2_CHECKSUM_OFFSET {
        let sum = compute_checksum_fletcher32(&out[LERC2_CHECKSUM_OFFSET..]);
        out[10..LERC2_CHECKSUM_OFFSET].copy_from_slice(&sum.to_le_bytes());
    }
    out
}

#[test]
fn header_size_and_mode_predicates_match_spec() {
    assert_eq!(Lerc2HeaderInfo::header_size(0), 58);
    assert_eq!(Lerc2HeaderInfo::header_size(1), 58);
    assert_eq!(Lerc2HeaderInfo::header_size(2), 58);
    assert_eq!(Lerc2HeaderInfo::header_size(3), 62);
    assert_eq!(Lerc2HeaderInfo::header_size(4), 66);
    assert_eq!(Lerc2HeaderInfo::header_size(5), 66);
    assert_eq!(Lerc2HeaderInfo::header_size(6), 90);

    assert_eq!(ImageEncodeMode::from_u8(0), Some(ImageEncodeMode::Tiling));
    assert_eq!(ImageEncodeMode::from_u8(1), Some(ImageEncodeMode::DeltaHuffman));
    assert_eq!(ImageEncodeMode::from_u8(2), Some(ImageEncodeMode::Huffman));
    assert_eq!(ImageEncodeMode::from_u8(3), Some(ImageEncodeMode::DeltaDeltaHuffman));
    assert_eq!(ImageEncodeMode::from_u8(4), None);

    let (hdr_v2_uchar, _) =
        peek_header_info(include_bytes!("../../testdata/valid/lerc2_v2_uchar_huffman_20x20.lerc"))
            .unwrap();
    assert!(hdr_v2_uchar.try_huffman_int());
    assert!(!hdr_v2_uchar.try_huffman_flt());

    let (hdr_v1_uchar, _) = peek_header_info(include_bytes!(
        "../../testdata/valid/lerc2_v1_uchar_no_mode_flag_4x4.lerc"
    ))
    .unwrap();
    assert!(!hdr_v1_uchar.try_huffman_int());

    let (hdr_v6_dbl, _) = peek_header_info(include_bytes!(
        "../../testdata/valid/lerc2_v6_fpl_double_rows_cols_32x32.lerc"
    ))
    .unwrap();
    assert!(!hdr_v6_dbl.try_huffman_int());
    assert!(hdr_v6_dbl.try_huffman_flt());
}

#[test]
fn data_type_used_matches_exhaustive_table() {
    let all_dts = [
        DataType::Char,
        DataType::UChar,
        DataType::Short,
        DataType::UShort,
        DataType::Int,
        DataType::UInt,
        DataType::Float,
        DataType::Double,
    ];
    let expected: [[Option<DataType>; 4]; 8] = [
        [Some(DataType::Char); 4],
        [Some(DataType::UChar); 4],
        [Some(DataType::Short), Some(DataType::UChar), Some(DataType::Char), None],
        [Some(DataType::UShort), Some(DataType::UChar), None, None],
        [Some(DataType::Int), Some(DataType::UShort), Some(DataType::Short), Some(DataType::UChar)],
        [Some(DataType::UInt), Some(DataType::UShort), Some(DataType::UChar), None],
        [
            Some(DataType::Float),
            Some(DataType::Short),
            Some(DataType::UChar),
            Some(DataType::UChar),
        ],
        [Some(DataType::Double), Some(DataType::Float), Some(DataType::Int), Some(DataType::Short)],
    ];
    for (row, &dt) in all_dts.iter().enumerate() {
        for tc in 0..4u8 {
            assert_eq!(data_type_used(dt, tc), expected[row][tc as usize], "dt={dt:?} tc={tc}");
        }
    }
}

#[test]
fn read_variable_data_type_handles_all_variants_and_eof() {
    let cases = [
        (DataType::Char, (-42_i8).to_le_bytes().to_vec(), -42.0),
        (DataType::UChar, [200_u8].to_vec(), 200.0),
        (DataType::Short, (-1234_i16).to_le_bytes().to_vec(), -1234.0),
        (DataType::UShort, 54321_u16.to_le_bytes().to_vec(), 54321.0),
        (DataType::Int, (-100_000_i32).to_le_bytes().to_vec(), -100_000.0),
        (DataType::UInt, 3_000_000_000_u32.to_le_bytes().to_vec(), 3_000_000_000.0),
        (DataType::Float, (-3.25_f32).to_le_bytes().to_vec(), -3.25),
        (DataType::Double, 1234.5_f64.to_le_bytes().to_vec(), 1234.5),
    ];
    for (dt, bytes, want) in cases {
        let mut r = ByteReader::new(&bytes);
        assert_eq!(read_variable_data_type(&mut r, dt), Ok(want));
        assert_eq!(r.remaining(), 0);
        assert_eq!(
            read_variable_data_type(&mut ByteReader::new(&bytes[..bytes.len() - 1]), dt),
            Err(ErrCode::Failed)
        );
    }
}

#[test]
fn read_header_valid_and_error_bounds() {
    let v0 = include_bytes!("../../testdata/invalid/lerc2_v0_rejected_on_decode.lerc");
    let hdr_v0 = read_header(&mut ByteReader::new(v0)).unwrap();
    assert_eq!(hdr_v0.version, 0);
    assert_eq!(hdr_v0.n_depth, 1);

    let mut bad_magic = build_header_bytes(HeaderSpec::default(), &[0; 4]);
    bad_magic[4] = b'1';
    assert_eq!(read_header(&mut ByteReader::new(&bad_magic)), Err(ErrCode::Failed));

    let neg_ver = build_header_bytes(HeaderSpec { version: -1, ..HeaderSpec::default() }, &[]);
    assert_eq!(read_header(&mut ByteReader::new(&neg_ver)), Err(ErrCode::Failed));

    let bad_invalid_ver = include_bytes!("../../testdata/invalid/lerc2_v6_invalid_version_7.lerc");
    assert_eq!(read_header(&mut ByteReader::new(bad_invalid_ver)), Err(ErrCode::Failed));

    let mut bad_neg_valid = build_header_bytes(HeaderSpec::default(), &[]);
    bad_neg_valid[26..30].copy_from_slice(&(-1_i32).to_le_bytes());
    assert_eq!(read_header(&mut ByteReader::new(&bad_neg_valid)), Err(ErrCode::Failed));

    let mut bad_blob_size = build_header_bytes(HeaderSpec::default(), &[]);
    bad_blob_size[34..38].copy_from_slice(&0_i32.to_le_bytes());
    assert_eq!(read_header(&mut ByteReader::new(&bad_blob_size)), Err(ErrCode::Failed));

    for bad_fixture in [
        include_bytes!("../../testdata/invalid/lerc2_v6_dims_exceed_2gb.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_invalid_datatype_8.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_microblock_0.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_microblock_33.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_negative_dims.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_nvalid_exceeds_npix.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_zero_dims.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/truncated_lerc2_header_20b.lerc").as_slice(),
    ] {
        assert_eq!(read_header(&mut ByteReader::new(bad_fixture)), Err(ErrCode::Failed));
    }
}

#[test]
fn peek_header_info_and_read_mask_edge_cases() {
    let masked = include_bytes!("../../testdata/valid/lerc2_v3_short_masked_3x2.lerc");
    let (hdr_m, has_mask) = peek_header_info(masked).unwrap();
    assert!(has_mask);
    assert_eq!(hdr_m.n_cols, 3);

    let unmasked = include_bytes!("../../testdata/valid/lerc2_v6_all_constant_4x4.lerc");
    let (hdr_u, has_u) = peek_header_info(unmasked).unwrap();
    assert!(!has_u);
    assert_eq!(hdr_u.num_valid_pixel, 16);

    // Negative num_bytes_mask fails in both peek_header_info and read_mask.
    let neg_mask_blob = build_header_bytes(HeaderSpec::default(), &(-1_i32).to_le_bytes());
    assert_eq!(peek_header_info(&neg_mask_blob), Err(ErrCode::Failed));
    let mut r = ByteReader::new(&neg_mask_blob);
    let hdr = read_header(&mut r).unwrap();
    let mut bm = BitMask::empty();
    assert_eq!(read_mask(&mut r, &hdr, &mut bm), Err(ErrCode::Failed));

    // All-valid or all-invalid cannot have nonzero mask payload bytes.
    let bad_all_valid = build_header_bytes(
        HeaderSpec { num_valid_pixel: 16, ..HeaderSpec::default() },
        &2_i32.to_le_bytes(),
    );
    let mut r = ByteReader::new(&bad_all_valid);
    let hdr = read_header(&mut r).unwrap();
    assert_eq!(read_mask(&mut r, &hdr, &mut bm), Err(ErrCode::Failed));

    let bad_all_invalid = build_header_bytes(
        HeaderSpec { num_valid_pixel: 0, ..HeaderSpec::default() },
        &1_i32.to_le_bytes(),
    );
    let mut r = ByteReader::new(&bad_all_invalid);
    let hdr = read_header(&mut r).unwrap();
    assert_eq!(read_mask(&mut r, &hdr, &mut bm), Err(ErrCode::Failed));

    // All-invalid mask sets every pixel bit to 0.
    let valid_all_invalid = build_header_bytes(
        HeaderSpec { num_valid_pixel: 0, ..HeaderSpec::default() },
        &0_i32.to_le_bytes(),
    );
    let mut r = ByteReader::new(&valid_all_invalid);
    let hdr = read_header(&mut r).unwrap();
    bm = BitMask::try_new_zeroed(4, 4).unwrap();
    bm.set_all_valid();
    read_mask(&mut r, &hdr, &mut bm).unwrap();
    assert_eq!(bm.count_valid_bits(), 0);

    // Shared mask (partial valid, num_bytes_mask == 0) preserves prior bit_mask bits.
    let partial_shared = build_header_bytes(
        HeaderSpec { num_valid_pixel: 3, ..HeaderSpec::default() },
        &0_i32.to_le_bytes(),
    );
    let mut r = ByteReader::new(&partial_shared);
    let hdr = read_header(&mut r).unwrap();
    bm.set_all_invalid();
    bm.set_valid(0);
    bm.set_valid(5);
    bm.set_valid(15);
    read_mask(&mut r, &hdr, &mut bm).unwrap();
    assert_eq!(bm.count_valid_bits(), 3);
    assert!(bm.is_valid(5));

    // Direct `read_mask` with manually built invalid `Lerc2HeaderInfo` rejects negative dims,
    // out-of-range valid counts, overflow dims, and truncated mask payload before allocating.
    let mut bad_hdr = hdr;
    bad_hdr.n_cols = -1;
    assert_eq!(
        read_mask(&mut ByteReader::new(&0_i32.to_le_bytes()), &bad_hdr, &mut bm),
        Err(ErrCode::Failed)
    );
    bad_hdr.n_cols = 4;
    bad_hdr.num_valid_pixel = 17;
    assert_eq!(
        read_mask(&mut ByteReader::new(&0_i32.to_le_bytes()), &bad_hdr, &mut bm),
        Err(ErrCode::Failed)
    );
    bad_hdr.n_cols = 40_000;
    bad_hdr.n_rows = 40_000;
    bad_hdr.num_valid_pixel = 1;
    assert_eq!(
        read_mask(&mut ByteReader::new(&1000_i32.to_le_bytes()), &bad_hdr, &mut bm),
        Err(ErrCode::Failed)
    );
}

#[test]
fn reduce_data_type_and_variable_write_match_cpp_priority() {
    assert_eq!(reduce_data_type(-5.0, DataType::Char), (0, DataType::Char));
    assert_eq!(reduce_data_type(200.0, DataType::UChar), (0, DataType::UChar));

    assert_eq!(reduce_data_type(-128.0, DataType::Short), (2, DataType::Char));
    assert_eq!(reduce_data_type(127.0, DataType::Short), (2, DataType::Char));
    assert_eq!(reduce_data_type(200.0, DataType::Short), (1, DataType::UChar));
    assert_eq!(reduce_data_type(-500.0, DataType::Short), (0, DataType::Short));

    assert_eq!(reduce_data_type(255.0, DataType::UShort), (1, DataType::UChar));
    assert_eq!(reduce_data_type(256.0, DataType::UShort), (0, DataType::UShort));

    assert_eq!(reduce_data_type(0.0, DataType::Int), (3, DataType::UChar));
    assert_eq!(reduce_data_type(-10.0, DataType::Int), (2, DataType::Short));
    assert_eq!(reduce_data_type(50_000.0, DataType::Int), (1, DataType::UShort));
    assert_eq!(reduce_data_type(-100_000.0, DataType::Int), (0, DataType::Int));

    assert_eq!(reduce_data_type(255.0, DataType::UInt), (2, DataType::UChar));
    assert_eq!(reduce_data_type(65_535.0, DataType::UInt), (1, DataType::UShort));
    assert_eq!(reduce_data_type(100_000.0, DataType::UInt), (0, DataType::UInt));

    assert_eq!(reduce_data_type(100.0, DataType::Float), (2, DataType::UChar));
    assert_eq!(reduce_data_type(-100.0, DataType::Float), (1, DataType::Short));
    assert_eq!(reduce_data_type(0.5, DataType::Float), (0, DataType::Float));
    assert_eq!(reduce_data_type(-0.0, DataType::Float), (2, DataType::UChar));
    assert_eq!(reduce_data_type(255.5, DataType::Float), (0, DataType::Float));
    assert_eq!(reduce_data_type(f64::INFINITY, DataType::Float), (0, DataType::Float));
    assert_eq!(reduce_data_type(f64::NEG_INFINITY, DataType::Float), (0, DataType::Float));
    assert_eq!(reduce_data_type(f64::NAN, DataType::Float), (0, DataType::Float));

    assert_eq!(reduce_data_type(-10.0, DataType::Double), (3, DataType::Short));
    assert_eq!(reduce_data_type(100_000.0, DataType::Double), (2, DataType::Int));
    assert_eq!(reduce_data_type(1.5, DataType::Double), (1, DataType::Float));
    assert_eq!(reduce_data_type(16_777_217.0, DataType::Double), (2, DataType::Int));
    assert_eq!(reduce_data_type(f64::from(f32::MAX), DataType::Double), (1, DataType::Float));
    assert_eq!(reduce_data_type(-f64::from(f32::MAX), DataType::Double), (1, DataType::Float));
    assert_eq!(
        reduce_data_type(f64::from(f32::MAX) * 2.0, DataType::Double),
        (0, DataType::Double)
    );
    assert_eq!(reduce_data_type(f64::INFINITY, DataType::Double), (0, DataType::Double));
    assert_eq!(reduce_data_type(f64::NEG_INFINITY, DataType::Double), (0, DataType::Double));
    assert_eq!(reduce_data_type(1.000_000_000_1, DataType::Double), (0, DataType::Double));
    assert_eq!(reduce_data_type(-0.0, DataType::Double), (3, DataType::Short));
    assert_eq!(reduce_data_type(f64::NAN, DataType::Double), (0, DataType::Double));

    for (dt, val) in [
        (DataType::Char, -12.0),
        (DataType::UChar, 222.0),
        (DataType::Short, -12_345.0),
        (DataType::UShort, 54_321.0),
        (DataType::Int, -1_234_567.0),
        (DataType::UInt, 3_234_567_890.0),
        (DataType::Float, -3.25),
        (DataType::Double, 1.000_000_000_25),
    ] {
        let mut buf = Vec::new();
        write_variable_data_type(&mut buf, val, dt).unwrap();
        assert_eq!(buf.len(), dt.size_bytes());
        assert_eq!(read_variable_data_type(&mut ByteReader::new(&buf), dt), Ok(val));
    }
}

#[test]
fn write_header_round_trips_versions_2_through_6() {
    for version in [2, 3, 4, 5, 6] {
        let mut hdr = Lerc2HeaderInfo::raw_init();
        hdr.version = version;
        hdr.n_rows = 4;
        hdr.n_cols = 5;
        hdr.n_depth = if version >= 4 { 3 } else { 1 };
        hdr.num_valid_pixel = 18;
        hdr.micro_block_size = 8;
        hdr.blob_size = 123;
        hdr.dt = DataType::Float;
        hdr.n_blobs_more = if version >= 6 { 2 } else { 0 };
        hdr.checksum = 0xDEAD_BEEF;
        hdr.pass_no_data_values = u8::from(version >= 6);
        hdr.is_int = u8::from(version >= 6);
        hdr.reserved3 = if version >= 6 { 0xAB } else { 0 };
        hdr.reserved4 = if version >= 6 { 0xCD } else { 0 };
        hdr.max_z_error = 0.25;
        hdr.z_min = -10.5;
        hdr.z_max = 99.5;
        hdr.no_data_val = if version >= 6 { -999.0 } else { 0.0 };
        hdr.no_data_val_orig = if version >= 6 { -777.0 } else { 0.0 };

        let mut buf = Vec::new();
        write_header(&mut buf, &hdr).unwrap();
        assert_eq!(buf.len(), Lerc2HeaderInfo::header_size(version));
        let parsed = read_header(&mut ByteReader::new(&buf)).unwrap();
        hdr.checksum = 0;
        assert_eq!(parsed, hdr);
    }

    let mut bad = Lerc2HeaderInfo::raw_init();
    bad.version = 1;
    assert_eq!(write_header(&mut Vec::new(), &bad), Err(ErrCode::Failed));
    bad.version = 7;
    assert_eq!(write_header(&mut Vec::new(), &bad), Err(ErrCode::Failed));
}
