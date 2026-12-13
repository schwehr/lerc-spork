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
fn simple_and_lut_match_cpp_oracle_golden_vectors() {
    // `[3, 1, 1]` -> C++ `BitStuffer2::EncodeSimple` for v2 and v3+.
    let mut v2 = Vec::new();
    encode_simple(&mut v2, &[3, 1, 1], 2).unwrap();
    assert_eq!(v2, [0x82, 0x03, 0xD4]);
    let mut r = ByteReader::new(&v2);
    assert_eq!(decode(&mut r, 3, 2).unwrap(), [3, 1, 1]);

    let mut v6 = Vec::new();
    encode_simple(&mut v6, &[3, 1, 1], 6).unwrap();
    assert_eq!(v6, [0x82, 0x03, 0x17]);
    let mut r = ByteReader::new(&v6);
    assert_eq!(decode(&mut r, 3, 6).unwrap(), [3, 1, 1]);

    // C++ `EncodeLut` golden vector (v3+).
    let sorted = [(0, 0), (0, 2), (1_828_579, 4), (1_828_579, 5), (3_357_240, 1), (3_357_240, 3)];
    let (needed, do_lut) = compute_num_bytes_needed_lut(&sorted).unwrap();
    assert!(do_lut);
    assert_eq!(needed, 11);

    let mut lut_out = Vec::new();
    encode_lut(&mut lut_out, &sorted, 6).unwrap();
    assert_eq!(lut_out, [0xB6, 0x06, 0x03, 0xE3, 0xE6, 0x1B, 0x8E, 0xCE, 0x0C, 0x88, 0x05]);
    let mut r = ByteReader::new(&lut_out);
    assert_eq!(decode(&mut r, 6, 6).unwrap(), [0, 3_357_240, 0, 3_357_240, 1_828_579, 1_828_579]);
}

#[test]
fn simple_round_trip_all_bit_widths_v2_and_v6() {
    let mut buf = Vec::new();
    for &version in &[2i32, 3, 6] {
        for num_bits in 0..=31usize {
            let max_val = if num_bits == 0 {
                0
            } else if num_bits == 31 {
                i32::MAX as u32
            } else {
                (1u32 << num_bits) - 1
            };
            // Include len=256 and len=65536 on bit widths <= 2 so num_bytes_uint 2B and 4B paths
            // are exercised cleanly.
            let lens: &[usize] = if num_bits == 1 {
                &[1, 3, 7, 17, 64, 65, 256, 65_536]
            } else {
                &[1, 3, 7, 17, 64, 65]
            };
            for &len in lens {
                let mut data = Vec::with_capacity(len);
                for idx in 0..len {
                    let val = if idx == 0 {
                        max_val
                    } else if num_bits == 0 {
                        0
                    } else {
                        ((idx as u32).wrapping_mul(2654435761) ^ 0x5555_5555) & max_val
                    };
                    data.push(val);
                }
                buf.clear();
                encode_simple(&mut buf, &data, version).unwrap();
                assert_eq!(
                    buf.len(),
                    compute_num_bytes_needed_simple(len as u32, max_val).unwrap(),
                    "len={len} num_bits={num_bits}"
                );
                let mut r = ByteReader::new(&buf);
                let decoded = decode(&mut r, len, version).unwrap();
                assert_eq!(decoded, data, "version={version} num_bits={num_bits} len={len}");
                assert_eq!(r.remaining(), 0);
            }
        }
    }
}

#[test]
fn bit_stuff_large_tail_and_empty_guards() {
    assert_eq!(bit_stuff(&mut Vec::new(), &[], 5), Ok(()));
    assert_eq!(bit_stuff(&mut Vec::new(), &[1], 0), Ok(()));

    // 300 * 7 bits = 2100 bits = 263 bytes (> 256 heap path) with non-zero trailing `bit_pos = 20`.
    let data = vec![0x55_u32; 300];
    let mut out = Vec::new();
    bit_stuff(&mut out, &data, 7).unwrap();
    assert_eq!(out.len(), 263);
    let mut dec = vec![0_u32; 300];
    unstuff_lsb(&out, 7, &mut dec);
    assert_eq!(dec, data);

    unstuff_lsb(&[], 0, &mut [0_u32; 2]);
    unstuff_lsb(&[], 5, &mut []);
}

#[test]
fn lut_mode_round_trip_v2_and_v6() {
    let mut raw = Vec::new();
    for i in 0..100u32 {
        let v = match i % 5 {
            0 => 0,
            1 => 10_000,
            2 => 0,
            3 => 500_000,
            _ => 0,
        };
        raw.push(v);
    }
    let mut sorted: Vec<(u32, u32)> = raw.iter().enumerate().map(|(i, &v)| (v, i as u32)).collect();
    sorted.sort_unstable();

    let (expected_len, do_lut) = compute_num_bytes_needed_lut(&sorted).unwrap();
    assert!(do_lut);

    for &version in &[2i32, 6] {
        let mut buf = Vec::new();
        encode_lut(&mut buf, &sorted, version).unwrap();
        assert_eq!(buf.len(), expected_len);
        let mut r = ByteReader::new(&buf);
        let decoded = decode(&mut r, raw.len(), version).unwrap();
        assert_eq!(decoded, raw);
        assert_eq!(r.remaining(), 0);
    }
}

#[test]
fn decode_and_encode_reject_corrupt_and_boundary_inputs() {
    // Public const helper must never overflow on arbitrary `num_bits`.
    assert_eq!(tail_bytes_unused(u32::MAX, usize::MAX), 3);

    // `!do_lut && numBits == 0`, count = 4 (`bits67=2 -> nb=1` -> `0x80`).
    let mut r = ByteReader::new(&[0x80u8, 4]);
    assert_eq!(decode(&mut r, 4, 4).unwrap(), vec![0, 0, 0, 0]);

    // `bits67 == 3` (`nb == 0`, invalid), `doLut == 1 && numBits == 0`, `nLutByte < 2`.
    assert_eq!(decode(&mut ByteReader::new(&[0xC4u8, 1]), 10, 6), Err(ErrCode::Failed));
    assert_eq!(decode(&mut ByteReader::new(&[0xA0u8, 4, 2, 0]), 10, 6), Err(ErrCode::Failed));
    assert_eq!(decode(&mut ByteReader::new(&[0xA1u8, 4, 1, 0]), 10, 6), Err(ErrCode::Failed));
    assert_eq!(decode(&mut ByteReader::new(&[0x80u8, 5]), 4, 6), Err(ErrCode::Failed));

    // `numElements == 0 && numBits > 0` rejected for both v2 and v6.
    assert_eq!(decode(&mut ByteReader::new(&[0x81u8, 0]), 4, 2), Err(ErrCode::Failed));
    assert_eq!(decode(&mut ByteReader::new(&[0x81u8, 0]), 4, 6), Err(ErrCode::Failed));

    // Truncated payload in `read_stuffed_words`.
    assert_eq!(decode(&mut ByteReader::new(&[0x88u8, 2, 0x11]), 4, 6), Err(ErrCode::Failed));

    // Positive LUT baseline with `n_lut = 2` (`nLutByte = 3`): valid indices 0..=2 -> `[0, 1]`.
    let valid_lut = [0xA1u8, 2, 3, 0x03, 0x04];
    assert_eq!(decode(&mut ByteReader::new(&valid_lut), 4, 6).unwrap(), vec![0, 1]);

    // Corrupt LUT index out of range (`n_lut = 2`, encoded elem0 index = 3 > 2).
    assert_eq!(
        decode(&mut ByteReader::new(&[0xA1u8, 2, 3, 0x03, 0x03]), 4, 6),
        Err(ErrCode::Failed)
    );

    // Encoder error paths.
    let mut out = Vec::new();
    assert_eq!(encode_simple(&mut out, &[], 6), Err(ErrCode::Failed));
    assert_eq!(encode_simple(&mut out, &[0x8000_0000], 6), Err(ErrCode::Failed));
    assert_eq!(compute_num_bytes_needed_lut(&[]), Err(ErrCode::Failed));
    assert_eq!(compute_num_bytes_needed_lut(&[(2, 0), (1, 1)]), Err(ErrCode::Failed));
    assert_eq!(encode_lut(&mut out, &[], 6), Err(ErrCode::Failed));
    assert_eq!(encode_lut(&mut out, &[(1, 0)], 6), Err(ErrCode::Failed));
    assert_eq!(encode_lut(&mut out, &[(0, 0), (0, 1)], 6), Err(ErrCode::Failed));
    assert_eq!(encode_lut(&mut out, &[(0, 0), (2, 1), (1, 2)], 6), Err(ErrCode::Failed));
    assert_eq!(encode_lut(&mut out, &[(0, 0), (0x8000_0000, 1)], 6), Err(ErrCode::Failed));
    assert_eq!(encode_lut(&mut out, &[(0, 0), (1, 5)], 6), Err(ErrCode::Failed));

    // `n_lut == 255` rejected by `encode_lut` and `compute_num_bytes_needed_lut` sets `do_lut=false`.
    let too_many: Vec<(u32, u32)> = (0..256u32).map(|i| (i, i)).collect();
    assert!(!compute_num_bytes_needed_lut(&too_many).unwrap().1);
    assert_eq!(encode_lut(&mut out, &too_many, 6), Err(ErrCode::Failed));
}

#[test]
fn bitstuffer2_throughput_sanity_check() {
    let data: Vec<u32> = (0..65_536u32).map(|i| i & 0x1FFF).collect();
    let mut buf = Vec::with_capacity(120_000);
    encode_simple(&mut buf, &data, 6).unwrap();
    let mut r = ByteReader::new(&buf);
    let out = decode(&mut r, data.len(), 6).unwrap();
    assert_eq!(out, data);

    // `decode_into` clears stale nonzero contents when `!do_lut && num_bits == 0`.
    let mut dirty = vec![999u32; 8];
    decode_into(&mut ByteReader::new(&[0x80u8, 3]), &mut dirty, 8, 4).unwrap();
    assert_eq!(dirty, [0, 0, 0]);
}
