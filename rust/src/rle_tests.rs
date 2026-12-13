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

#[test]
fn rle_round_trip_min_num_even_and_repeat_to_literal_oracle() {
    // 5 equal bytes at the very end do NOT trigger repeat mode (`cntTotal + 5 < numBytes` fails).
    let raw_5_tail = [1u8, 2, 3, 9, 9, 9, 9, 9];
    let enc_tail = compress(&raw_5_tail).unwrap();
    assert_eq!(enc_tail.len(), 12);
    assert_eq!(decompress_alloc(&enc_tail, 64).unwrap(), raw_5_tail);

    // 6 equal bytes at end (or 5 equal bytes followed by 1 different byte) DOES trigger repeat.
    let raw_6_repeat = [1u8, 2, 9, 9, 9, 9, 9, 9];
    let enc_repeat = compress(&raw_6_repeat).unwrap();
    assert_eq!(enc_repeat, [2, 0, 1, 2, 0xFA, 0xFF, 9, 0x00, 0x80]);
    assert_eq!(decompress_alloc(&enc_repeat, 64).unwrap(), raw_6_repeat);

    // Repeat-to-literal transitions verified against C++ `RLE::compress` oracle.
    let run_then_diff = [0u8, 0, 0, 0, 0, 0, 1, 0];
    assert_eq!(
        compress(&run_then_diff).unwrap(),
        [0xFA, 0xFF, 0x00, 0x02, 0x00, 0x01, 0x00, 0x00, 0x80]
    );
    assert_eq!(decompress_alloc(&compress(&run_then_diff).unwrap(), 16).unwrap(), run_then_diff);

    let lit_run_lit = [0u8, 1, 1, 1, 1, 1, 1, 0];
    assert_eq!(
        compress(&lit_run_lit).unwrap(),
        [0x01, 0x00, 0x00, 0xFA, 0xFF, 0x01, 0x01, 0x00, 0x00, 0x00, 0x80]
    );
    assert_eq!(decompress_alloc(&compress(&lit_run_lit).unwrap(), 16).unwrap(), lit_run_lit);

    // Mixed alternating transitions: repeat -> literal -> repeat -> literal.
    let mixed = [5u8, 5, 5, 5, 5, 5, 1, 2, 3, 3, 3, 3, 3, 3, 4];
    let enc_mixed = compress(&mixed).unwrap();
    assert_eq!(decompress_alloc(&enc_mixed, 32).unwrap(), mixed);

    // Single-byte input -> [1i16, b, -32768i16] = 5 bytes.
    let enc_one = compress(&[0x55]).unwrap();
    assert_eq!(enc_one, [1, 0, 0x55, 0x00, 0x80]);
    assert_eq!(decompress_alloc(&enc_one, 8).unwrap(), [0x55]);
}

#[test]
fn rle_matches_cpp_fixture_long_mask() {
    // `lerc2_v6_rle_long_mask_32x16.lerc`: v6 header is 90 bytes, `numBytesMask` at 90..94.
    let blob = include_bytes!("../testdata/valid/lerc2_v6_rle_long_mask_32x16.lerc");
    let num_bytes_mask = i32::from_le_bytes(blob[90..94].try_into().unwrap()) as usize;
    let rle_mask = &blob[94..94 + num_bytes_mask];
    let unpacked = decompress_alloc(rle_mask, 64).unwrap();
    assert_eq!(unpacked.len(), (32 * 16) / 8);
    assert_eq!(compress(&unpacked).unwrap(), rle_mask);
}

#[test]
fn rle_splits_runs_over_32767_preserving_repeat_mode() {
    let raw = vec![0xAAu8; 32_768];
    let enc = compress(&raw).unwrap();
    // Stays in repeat mode across 32,767 split (`RLE.cpp:209-215`).
    let expected_hdr_1 = (-32_767i16).to_le_bytes();
    let expected_hdr_2 = (-1i16).to_le_bytes();
    let eof = (-32_768i16).to_le_bytes();
    assert_eq!(
        enc,
        vec![
            expected_hdr_1[0],
            expected_hdr_1[1],
            0xAA,
            expected_hdr_2[0],
            expected_hdr_2[1],
            0xAA,
            eof[0],
            eof[1],
        ]
    );
    assert_eq!(decompress_alloc(&enc, 40_000).unwrap(), raw);

    // Alternating literal bytes > 32767 bytes -> two literal chunks: 32767 and 2.
    let odd_raw: Vec<u8> = (0..32_769).map(|i| (i & 1) as u8).collect();
    let enc_odd = compress(&odd_raw).unwrap();
    assert_eq!(decompress_alloc(&enc_odd, 40_000).unwrap(), odd_raw);
}

#[test]
fn rle_rejects_corrupt_and_handles_zero_count_per_cpp() {
    assert_eq!(compute_num_bytes_rle(&[]), Err(ErrCode::Failed));
    assert_eq!(compress(&[]), Err(ErrCode::Failed));
    assert_eq!(decompress_into(&[], &mut [0u8; 4]), Err(ErrCode::Failed));
    assert_eq!(decompress_into(&[1], &mut [0u8; 4]), Err(ErrCode::Failed));
    assert_eq!(decompress_alloc(&[1], 4), Err(ErrCode::Failed));
    assert_eq!(decompress_alloc(&[1, 0, 0x11], 4), Err(ErrCode::Failed));

    // Missing EOF marker.
    assert_eq!(decompress_into(&[1, 0, 0x11], &mut [0u8; 4]), Err(ErrCode::Failed));
    // Destination overflow.
    let enc = compress(&[1, 2, 3, 4]).unwrap();
    assert_eq!(decompress_into(&enc, &mut [0u8; 3]), Err(ErrCode::Failed));
    assert_eq!(decompress_alloc(&enc, 3), Err(ErrCode::Failed));

    // `cnt == 0` consumes 1 byte and outputs 0 bytes without error (`RLE.cpp:315-329`).
    let zero_cnt_valid = [0x00, 0x00, 0x55, 0x01, 0x00, 0x77, 0x00, 0x80];
    let mut dst = [0u8; 1];
    assert_eq!(decompress_into(&zero_cnt_valid, &mut dst), Ok(1));
    assert_eq!(dst, [0x77]);

    // Truncated `cnt == 0` fails.
    let zero_cnt_trunc = [0x00, 0x00, 0x55, 0x00];
    assert_eq!(decompress_into(&zero_cnt_trunc, &mut dst), Err(ErrCode::Failed));

    // Empty stream (`-32768` only) returns 0 for `decompress_into`, Failed for `decompress_alloc`.
    let eof_only = (-32_768i16).to_le_bytes();
    assert_eq!(decompress_into(&eof_only, &mut dst), Ok(0));
    assert_eq!(decompress_alloc(&eof_only, 4), Err(ErrCode::Failed));
}

#[test]
fn compute_num_bytes_rle_matches_compress_across_all_transitions() {
    let long_lit: Vec<u8> = (0..32_769).map(|i| (i & 1) as u8).collect();
    let long_rep = vec![0xAAu8; 32_768];
    let samples: [&[u8]; 7] = [
        &[1u8, 2, 3, 9, 9, 9, 9, 9],
        &[1u8, 2, 9, 9, 9, 9, 9, 9],
        &[0u8, 0, 0, 0, 0, 0, 1, 0],
        &[5u8, 5, 5, 5, 5, 5, 1, 2, 3, 3, 3, 3, 3, 3, 4],
        &long_rep,
        &long_lit,
        &[0x55],
    ];
    for inp in samples {
        assert_eq!(compute_num_bytes_rle(inp).unwrap(), compress(inp).unwrap().len());
    }
}
