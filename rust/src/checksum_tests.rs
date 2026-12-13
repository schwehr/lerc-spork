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
fn fletcher32_empty_and_odd_straggler() {
    assert_eq!(compute_checksum_fletcher32(&[]), 0xffff_ffff);
    // Single byte `0x42`: sum1 = (0xffff + 0x4200) -> 0x4200; sum2 = (0xffff + 0x141ff) -> 0x4200.
    assert_eq!(compute_checksum_fletcher32(&[0x42]), 0x4200_4200);
}

#[test]
fn fletcher32_matches_real_v3_v6_fixtures() {
    let fixtures: &[&[u8]] = &[
        include_bytes!("../testdata/valid/lerc2_v3_short_masked_3x2.lerc"),
        include_bytes!("../testdata/valid/lerc2_v4_double_lossless_8x8.lerc"),
        include_bytes!("../testdata/valid/lerc2_v5_ushort_lut_8x8.lerc"),
        include_bytes!("../testdata/valid/lerc2_v6_1x1_single_pixel.lerc"),
        include_bytes!("../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc"),
        include_bytes!("../testdata/valid/lerc2_v6_fpl_float_multilevel_64x128.lerc"),
    ];

    for blob in fixtures {
        let header_checksum = u32::from_le_bytes(blob[10..14].try_into().unwrap());
        let computed = compute_checksum_fletcher32(&blob[14..]);
        assert_eq!(computed, header_checksum);
    }

    // Trailing-bytes fixture: checksum covers blob[14..blob_size], excluding trailing garbage.
    let trailing = include_bytes!("../testdata/valid/lerc2_v6_trailing_bytes_4x4.lerc");
    let header_checksum = u32::from_le_bytes(trailing[10..14].try_into().unwrap());
    let blob_size = i32::from_le_bytes(trailing[34..38].try_into().unwrap()) as usize;
    assert_eq!(compute_checksum_fletcher32(&trailing[14..blob_size]), header_checksum);
}

#[test]
fn fletcher32_multi_chunk_and_max_0xff_boundary() {
    let mut payloads = vec![(0..2001).map(|i| ((i * 37) & 0xff) as u8).collect::<Vec<u8>>()];
    // Exact 359-pair chunk boundaries (718, 719, 720) with all 0xFF stresses max accumulation.
    payloads.push(vec![0xFFu8; 718]);
    payloads.push(vec![0xFFu8; 719]);
    payloads.push(vec![0xFFu8; 720]);

    for payload in &payloads {
        let mut s1: u64 = 0xffff;
        let mut s2: u64 = 0xffff;
        let mut i = 0;
        while i + 1 < payload.len() {
            let word = ((payload[i] as u64) << 8) + (payload[i + 1] as u64);
            s1 += word;
            s2 += s1;
            if (i / 2 + 1) % 359 == 0 {
                s1 = (s1 & 0xffff) + (s1 >> 16);
                s2 = (s2 & 0xffff) + (s2 >> 16);
            }
            i += 2;
        }
        if i < payload.len() {
            s1 += (payload[i] as u64) << 8;
            s2 += s1;
        }
        s1 = (s1 & 0xffff) + (s1 >> 16);
        s2 = (s2 & 0xffff) + (s2 >> 16);
        assert_eq!(compute_checksum_fletcher32(payload), ((s2 as u32) << 16) | (s1 as u32));
    }
}
