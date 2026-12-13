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

use super::*;
use crate::fpl::esri_huffman::{decode_packbits, encode_huffman};

#[test]
fn predictor_roundtrip_and_limits() {
    assert_eq!(PredictorType::from_u8(0), Ok(PredictorType::None));
    assert_eq!(PredictorType::from_u8(1), Ok(PredictorType::Delta1));
    assert_eq!(PredictorType::from_u8(2), Ok(PredictorType::RowsCols));
    assert_eq!(PredictorType::from_u8(3), Err(ErrCode::Failed));

    assert_eq!(PredictorType::None.max_byte_delta(), 5);
    assert_eq!(PredictorType::Delta1.max_byte_delta(), 4);
    assert_eq!(PredictorType::RowsCols.max_byte_delta(), 3);
}

#[test]
fn unit_transforms_and_derivatives_roundtrip_float_and_double() {
    // 4x3 float grid
    let orig_f32: [f32; 12] =
        [1.25, -2.5, 3.75, 4.0, 5.5, -6.25, 7.125, 8.5, -9.0, 10.25, 11.5, 12.75];
    let orig_bytes: Vec<u8> = orig_f32.iter().flat_map(|v| v.to_le_bytes()).collect();

    for predictor in [PredictorType::None, PredictorType::Delta1, PredictorType::RowsCols] {
        let mut buf = orig_bytes.clone();
        do_float_transform(&mut buf).unwrap();
        match predictor {
            PredictorType::None => {}
            PredictorType::Delta1 => {
                set_row_delta1(UnitType::Float, &mut buf, 4, 3).unwrap();
                restore_row_delta1(UnitType::Float, &mut buf, 4, 3).unwrap();
            }
            PredictorType::RowsCols => {
                set_row_delta1(UnitType::Float, &mut buf, 4, 3).unwrap();
                set_col_delta1(UnitType::Float, &mut buf, 4, 3).unwrap();
                restore_col_delta1(UnitType::Float, &mut buf, 4, 3).unwrap();
                restore_row_delta1(UnitType::Float, &mut buf, 4, 3).unwrap();
            }
        }
        undo_float_transform(&mut buf).unwrap();
        assert_eq!(buf, orig_bytes, "predictor={predictor:?}");
    }

    // 4x3 double grid
    let orig_f64: [f64; 12] =
        [1.25, -2.5, 3.75, 4.0, 5.5, -6.25, 7.125, 8.5, -9.0, 10.25, 11.5, 12.75];
    let orig_dbytes: Vec<u8> = orig_f64.iter().flat_map(|v| v.to_le_bytes()).collect();

    for predictor in [PredictorType::None, PredictorType::Delta1, PredictorType::RowsCols] {
        let mut buf = orig_dbytes.clone();
        match predictor {
            PredictorType::None => {}
            PredictorType::Delta1 => {
                set_row_delta1(UnitType::Double, &mut buf, 4, 3).unwrap();
                restore_row_delta1(UnitType::Double, &mut buf, 4, 3).unwrap();
            }
            PredictorType::RowsCols => {
                set_row_delta1(UnitType::Double, &mut buf, 4, 3).unwrap();
                set_col_delta1(UnitType::Double, &mut buf, 4, 3).unwrap();
                restore_col_delta1(UnitType::Double, &mut buf, 4, 3).unwrap();
                restore_row_delta1(UnitType::Double, &mut buf, 4, 3).unwrap();
            }
        }
        assert_eq!(buf, orig_dbytes, "double predictor={predictor:?}");
    }
}

#[test]
fn esri_huffman_modes_roundtrip_and_reject_corrupt_streams() {
    // Mode 1: RLE (single byte value)
    let rle_in = vec![0x5Au8; 64];
    let rle_enc = compress_buffer(&rle_in).unwrap();
    assert_eq!(rle_enc[0], 1);
    assert_eq!(extract_buffer(&rle_enc, rle_in.len()).unwrap(), rle_in);

    // Mode 3: PackBits (mixed runs & literals, cheaper than Huffman)
    let mut pb_in = Vec::new();
    for v in 0..8u8 {
        pb_in.extend(core::iter::repeat_n(v, 40));
    }
    let pb_enc = compress_buffer(&pb_in).unwrap();
    assert_eq!(pb_enc[0], 3);
    assert_eq!(extract_buffer(&pb_enc, pb_in.len()).unwrap(), pb_in);

    // Mode 2: NoEncoding (random-like small buffer where Huffman table exceeds payload)
    let raw_in: Vec<u8> = (0..64u8).map(|i| i.wrapping_mul(37).wrapping_add(13)).collect();
    let raw_enc = compress_buffer(&raw_in).unwrap();
    assert_eq!(raw_enc[0], 2);
    assert_eq!(extract_buffer(&raw_enc, raw_in.len()).unwrap(), raw_in);

    // Mode 0: Normal Huffman (larger skewed buffer)
    let mut norm_in = Vec::with_capacity(4096);
    for i in 0..4096usize {
        norm_in.push(if i % 5 == 0 { (i & 31) as u8 } else { 0 });
    }
    let norm_enc = compress_buffer(&norm_in).unwrap();
    assert_eq!(norm_enc[0], 0);
    assert_eq!(extract_buffer(&norm_enc, norm_in.len()).unwrap(), norm_in);

    // Reject invalid header codes, OOB PackBits, empty inputs, and length mismatches
    assert_eq!(compress_buffer(&[]), Err(ErrCode::Failed));
    assert_eq!(extract_buffer(&[], 1), Err(ErrCode::Failed));
    assert_eq!(extract_buffer(&[4, 0], 1), Err(ErrCode::Failed));
    assert_eq!(extract_buffer(&rle_enc, 63), Err(ErrCode::Failed));
    assert_eq!(extract_buffer(&pb_enc, pb_in.len() + 1), Err(ErrCode::Failed));
    assert_eq!(decode_packbits(&[5, 1, 2], 6), Err(ErrCode::Failed)); // truncated literal
    assert_eq!(decode_packbits(&[130], 4), Err(ErrCode::Failed)); // missing repeat byte
    assert_eq!(decode_packbits(&[130, 7], 3), Err(ErrCode::Failed)); // exceeds expected
}

#[test]
fn fpl_roundtrips_multilevel_float_and_multiband_double_and_rejects_bad_inputs() {
    // Large enough (> 8192 elements) to exercise `get_best_level` > 0 + `generate_list_of_test_blocks`
    let w = 64usize;
    let h = 160usize;
    let mut flt_bytes = Vec::with_capacity(w * h * 4);
    for y in 0..h {
        for x in 0..w {
            let v = ((x as f32) * 0.25) + ((y as f32) * 0.5);
            flt_bytes.extend_from_slice(&v.to_le_bytes());
        }
    }

    let mut enc = LosslessFpCompression::new();
    assert_eq!(enc.compressed_length(), Err(ErrCode::Failed));
    assert_eq!(enc.encode_huffman_flt(&mut Vec::new()), Err(ErrCode::Failed));

    enc.compute_huffman_codes_flt(&flt_bytes, false, w, h, 1).unwrap();
    let expected_len = enc.compressed_length().unwrap();
    let mut wire = Vec::new();
    enc.encode_huffman_flt(&mut wire).unwrap();
    assert_eq!(wire.len(), expected_len);

    let mut decoded = vec![0u8; flt_bytes.len()];
    let mut reader = ByteReader::new(&wire);
    LosslessFpCompression::decode_huffman_flt(&mut reader, &mut decoded, false, w, h, 1).unwrap();
    assert_eq!(reader.remaining(), 0);
    assert_eq!(decoded, flt_bytes);

    // Multi-band (depth = 2) double roundtrip + verify `compute_huffman_codes_flt` clears prior state
    let mut dbl_bytes = Vec::with_capacity(16 * 16 * 2 * 8);
    for i in 0..(16 * 16 * 2) {
        let v = (i as f64) * 0.125 - 10.0;
        dbl_bytes.extend_from_slice(&v.to_le_bytes());
    }
    enc.compute_huffman_codes_flt(&dbl_bytes, true, 16, 16, 2).unwrap();
    let mut wire_d = Vec::new();
    enc.encode_huffman_flt(&mut wire_d).unwrap();
    let mut decoded_d = vec![0u8; dbl_bytes.len()];
    let mut reader_d = ByteReader::new(&wire_d);
    LosslessFpCompression::decode_huffman_flt(&mut reader_d, &mut decoded_d, true, 16, 16, 2)
        .unwrap();
    assert_eq!(decoded_d, dbl_bytes);

    // Calling compute with invalid args clears previous planes instead of leaking them!
    assert_eq!(enc.compute_huffman_codes_flt(&[], false, 0, 4, 1), Err(ErrCode::Failed));
    assert_eq!(enc.compressed_length(), Err(ErrCode::Failed));

    // Reject bad predictor code, duplicate byte_index, out-of-range best_level, wrong dims
    let mut bad_pred = wire_d.clone();
    bad_pred[0] = 3;
    assert_eq!(
        LosslessFpCompression::decode_huffman_flt(
            &mut ByteReader::new(&bad_pred),
            &mut decoded_d,
            true,
            16,
            16,
            2,
        ),
        Err(ErrCode::Failed)
    );

    let mut dup_idx = wire_d.clone();
    // Plane 1 header starts after 1 + 2 + 4 + compressed_len_0
    let p0_len = u32::from_le_bytes(wire_d[3..7].try_into().unwrap()) as usize;
    dup_idx[1 + 6 + p0_len] = wire_d[1];
    assert_eq!(
        LosslessFpCompression::decode_huffman_flt(
            &mut ByteReader::new(&dup_idx),
            &mut decoded_d,
            true,
            16,
            16,
            2,
        ),
        Err(ErrCode::Failed)
    );

    let mut bad_level = wire_d.clone();
    bad_level[2] = 6; // > MAX_DELTA (5)
    assert_eq!(
        LosslessFpCompression::decode_huffman_flt(
            &mut ByteReader::new(&bad_level),
            &mut decoded_d,
            true,
            16,
            16,
            2,
        ),
        Err(ErrCode::Failed)
    );
}

#[test]
fn fpl_edge_and_error_paths_cover_packbits_unit_types_and_small_slices() {
    // 1. Empty slice entropy & PackBits long literal (>128 distinct bytes before repeat run).
    assert_eq!(get_entropy_size(&[]), 0);
    let mut long_pb = (0..140u8).collect::<Vec<u8>>();
    long_pb.extend(core::iter::repeat_n(0xAAu8, 400));
    let long_enc = compress_buffer(&long_pb).unwrap();
    assert_eq!(long_enc[0], 3);
    assert_eq!(extract_buffer(&long_enc, long_pb.len()).unwrap(), long_pb);

    // Literal run overflow & truncated NoEncoding.
    assert_eq!(decode_packbits(&[5, 1, 2, 3, 4, 5, 6], 4), Err(ErrCode::Failed));
    assert_eq!(extract_buffer(&[2, 1, 2], 4), Err(ErrCode::Failed));

    // 2. Unit-types alignment, dimension, and rows=1 boundary checks (Float & Double).
    for unit_type in [UnitType::Float, UnitType::Double] {
        let mut unaligned = [0u8; 3];
        assert_eq!(set_row_delta1(unit_type, &mut unaligned, 1, 1), Err(ErrCode::Failed));
        assert_eq!(set_col_delta1(unit_type, &mut unaligned, 1, 1), Err(ErrCode::Failed));
        assert_eq!(restore_row_delta1(unit_type, &mut unaligned, 1, 1), Err(ErrCode::Failed));
        assert_eq!(restore_col_delta1(unit_type, &mut unaligned, 1, 1), Err(ErrCode::Failed));

        let mut single_row = vec![0u8; 4 * unit_type.byte_size()];
        assert_eq!(set_row_delta1(unit_type, &mut single_row, 0, 1), Err(ErrCode::Failed));
        assert_eq!(set_col_delta1(unit_type, &mut single_row, 0, 1), Err(ErrCode::Failed));
        assert_eq!(restore_row_delta1(unit_type, &mut single_row, 0, 1), Err(ErrCode::Failed));
        assert_eq!(restore_col_delta1(unit_type, &mut single_row, 0, 1), Err(ErrCode::Failed));
        // Wrong byte length for declared dims.
        assert_eq!(set_col_delta1(unit_type, &mut single_row, 2, 1), Err(ErrCode::Failed));
        assert_eq!(restore_col_delta1(unit_type, &mut single_row, 2, 1), Err(ErrCode::Failed));
        // `rows == 1` early exit in `restore_col_delta1`.
        restore_col_delta1(unit_type, &mut single_row, 4, 1).unwrap();
    }
    assert_eq!(do_float_transform(&mut [0u8; 3]), Err(ErrCode::Failed));
    assert_eq!(undo_float_transform(&mut [0u8; 3]), Err(ErrCode::Failed));

    // Wide & short image (`4096 x 5`): triggers `count * block_height > height` count clamp.
    let mut wide_short = Vec::with_capacity(4096 * 5 * 4);
    for i in 0..(4096 * 5) {
        wide_short.extend_from_slice(&((i as f32) * 0.5).to_le_bytes());
    }
    let mut wide_enc = LosslessFpCompression::new();
    wide_enc.compute_huffman_codes_flt(&wide_short, false, 4096, 5, 1).unwrap();
    let mut wide_wire = Vec::new();
    wide_enc.encode_huffman_flt(&mut wide_wire).unwrap();
    let mut wide_dec = vec![0u8; wide_short.len()];
    LosslessFpCompression::decode_huffman_flt(
        &mut ByteReader::new(&wide_wire),
        &mut wide_dec,
        false,
        4096,
        5,
        1,
    )
    .unwrap();
    assert_eq!(wide_dec, wide_short);

    // 3. 1x1 FPL roundtrip (hits short `len < 2` paths in `set_derivative_prime`/`get_best_level`).
    let one_f32 = 3.5f32.to_le_bytes();
    let mut enc = LosslessFpCompression::new();
    enc.compute_huffman_codes_flt(&one_f32, false, 1, 1, 1).unwrap();
    let mut wire = Vec::new();
    enc.encode_huffman_flt(&mut wire).unwrap();
    let mut out = [0u8; 4];
    LosslessFpCompression::decode_huffman_flt(
        &mut ByteReader::new(&wire),
        &mut out,
        false,
        1,
        1,
        1,
    )
    .unwrap();
    assert_eq!(out, one_f32);

    // 4. `copy_byte_plane` / `compute` / `decode_huffman_flt` dimension & buffer guards.
    let mut dst_small = [0u8; 4];
    assert_eq!(copy_byte_plane(&[0u8; 4], 4, 4, &mut dst_small[..1]), Err(ErrCode::Failed));
    assert_eq!(enc.compute_huffman_codes_flt(&one_f32, false, 2, 2, 1), Err(ErrCode::Failed));
    assert_eq!(
        LosslessFpCompression::decode_huffman_flt(
            &mut ByteReader::new(&wire),
            &mut out,
            false,
            0,
            1,
            1
        ),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        LosslessFpCompression::decode_huffman_flt(
            &mut ByteReader::new(&wire),
            &mut out,
            false,
            1 << 16,
            1 << 16,
            2,
        ),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        LosslessFpCompression::decode_huffman_flt(
            &mut ByteReader::new(&wire),
            &mut [0u8; 8],
            false,
            1,
            1,
            1,
        ),
        Err(ErrCode::Failed)
    );

    // 5. `get_best_level` zero max order, deteriorating derivative, and short slice edge cases.
    let mut mixed_16k = Vec::with_capacity(16_384);
    for i in 0..16_384usize {
        mixed_16k.push(if i % 2 == 0 { 10 } else { 240 });
    }
    assert_eq!(get_best_level(&mixed_16k, 3).unwrap(), 0);
    assert_eq!(get_best_level(&[1, 2], 0).unwrap(), 0);
    assert!(generate_list_of_test_blocks(0, 1).is_err());
    set_derivative_prime(&mut []);
    let mut tiny = [5u8, 9u8];
    set_derivative(&mut tiny, 4);
    restore_sequence(&mut tiny, 4);
    assert_eq!(tiny, [5u8, 9u8]);
    assert_eq!(
        enc.compute_huffman_codes_flt(&one_f32, false, 1 << 16, 1 << 16, 2),
        Err(ErrCode::Failed)
    );
}

#[test]
fn fpl_rejects_oom_amplification_symbol_overflow_and_handles_reordered_special_planes() {
    // 1. Pre-allocation expansion bounds reject huge `expected` counts without large allocs.
    assert_eq!(decode_packbits(&[3, 0xFF], 100_000_000), Err(ErrCode::Failed));
    // Construct a minimal 2-symbol Normal table, truncate payload before bitstream, ask for 100MB.
    let mut tiny_norm = vec![0u8, 1, 2, 100, 100];
    let norm_enc = encode_huffman(&tiny_norm, false).unwrap();
    tiny_norm.clear();
    let norm_table_only = &norm_enc[..norm_enc.len().saturating_sub(4)];
    assert_eq!(extract_buffer(norm_table_only, 100_000_000), Err(ErrCode::Failed));

    // 2. Fable MINOR-3 witness: reject malformed Huffman code table emitting symbol >= 256.
    let mut sym_src = Vec::with_capacity(4096);
    for i in 0..4096usize {
        let mut b = match i % 7 {
            0 => 255u8,
            1 | 2 => 1,
            _ => 0,
        };
        if i % 3 == 0 {
            b = if b == 0 { 255 } else { 0 };
        }
        sym_src.push(b);
    }
    let mut sym_plane = compress_buffer(&sym_src).unwrap();
    assert_eq!(sym_plane[0], 0);
    sym_plane[5..9].copy_from_slice(&300i32.to_le_bytes()); // table size 256 -> 300
    assert_eq!(extract_buffer(&sym_plane, 4096), Err(ErrCode::Failed));

    // 3. Reordered `byte_index` `[3, 2, 1, 0]` decode + NaN/±Inf/-0.0/subnormal preservation.
    let special_f32: [f32; 8] = [
        f32::from_bits(0x7fc0_1234),
        -0.0,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::from_bits(1),
        f32::MIN_POSITIVE,
        -42.5,
        0.0,
    ];
    let special_bytes: Vec<u8> = special_f32.iter().flat_map(|v| v.to_le_bytes()).collect();
    let mut enc = LosslessFpCompression::new();
    enc.compute_huffman_codes_flt(&special_bytes, false, 4, 2, 1).unwrap();
    let mut wire = Vec::new();
    enc.encode_huffman_flt(&mut wire).unwrap();

    // Reverse the 4 encoded planes in `wire` so byte_index order is [3, 2, 1, 0].
    let mut plane_slices = Vec::new();
    let mut pos = 1usize;
    for _ in 0..4 {
        let comp_len = u32::from_le_bytes(wire[pos + 2..pos + 6].try_into().unwrap()) as usize;
        let end = pos + 6 + comp_len;
        plane_slices.push(&wire[pos..end]);
        pos = end;
    }
    let mut rev_wire = vec![wire[0]];
    for s in plane_slices.into_iter().rev() {
        rev_wire.extend_from_slice(s);
    }
    let mut decoded_special = vec![0u8; special_bytes.len()];
    LosslessFpCompression::decode_huffman_flt(
        &mut ByteReader::new(&rev_wire),
        &mut decoded_special,
        false,
        4,
        2,
        1,
    )
    .unwrap();
    assert_eq!(decoded_special, special_bytes);

    // 4. PackBits 128/129 run-length boundary roundtrip + generic `unit_size == 2` plane copy.
    let mut dst2 = [0u8; 2];
    copy_byte_plane(&[10, 20, 30, 40], 1, 2, &mut dst2).unwrap();
    assert_eq!(dst2, [20, 40]);

    let mut pb_bound = vec![7u8; 128];
    pb_bound.extend(core::iter::repeat_n(9u8, 129));
    pb_bound.extend(core::iter::repeat_n(11u8, 130));
    let pb_w = compress_buffer(&pb_bound).unwrap();
    assert_eq!(pb_w[0], 3);
    assert_eq!(extract_buffer(&pb_w, pb_bound.len()).unwrap(), pb_bound);
}
