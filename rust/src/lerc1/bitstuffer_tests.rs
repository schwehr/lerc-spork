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

fn encode_lerc1_bitstuffer(values: &[u32], num_bits: usize, count_bytes: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let bits67: u8 = if count_bytes == 4 { 0 } else { (3 - count_bytes) as u8 };
    out.push((bits67 << 6) | (num_bits as u8));
    let n = values.len() as u32;
    match count_bytes {
        1 => out.push(n as u8),
        2 => out.extend_from_slice(&(n as u16).to_le_bytes()),
        4 => out.extend_from_slice(&n.to_le_bytes()),
        _ => unreachable!(),
    }

    let total_bits = values.len() * num_bits;
    if total_bits == 0 {
        return out;
    }

    let num_uints = total_bits.div_ceil(32);
    let mut words = vec![0u32; num_uints];
    let mut word_idx = 0usize;
    let mut bit_pos = 0usize;

    for &val in values {
        if 32 - bit_pos >= num_bits {
            words[word_idx] |= val << (32 - bit_pos - num_bits);
            bit_pos += num_bits;
            if bit_pos == 32 {
                bit_pos = 0;
                word_idx += 1;
            }
        } else {
            let rem = 32 - bit_pos;
            words[word_idx] |= val >> (num_bits - rem);
            word_idx += 1;
            bit_pos = num_bits - rem;
            words[word_idx] |= val << (32 - bit_pos);
        }
    }

    // Match C++ LERC1 `BitStuffer::write`: right-shift last word by `numTailBytesNotNeeded * 8`.
    let num_bytes = total_bits.div_ceil(8);
    let tail_bytes = if (num_bytes & 3) == 0 { 0 } else { 4 - (num_bytes & 3) };
    words[num_uints - 1] >>= tail_bytes * 8;

    for (i, w) in words.iter().enumerate() {
        let raw = w.to_le_bytes();
        if i == num_uints - 1 && tail_bytes > 0 {
            out.extend_from_slice(&raw[..4 - tail_bytes]);
        } else {
            out.extend_from_slice(&raw);
        }
    }
    out
}

#[test]
fn lerc1_bitstuffer_decodes_counts_tail_lengths_and_word_straddles() {
    for (count_bytes, n) in [(1, 3), (2, 260), (4, 17)] {
        for num_bits in [1, 8, 9, 16, 31] {
            let mask = (1u32 << num_bits) - 1;
            let values: Vec<u32> =
                (0..n).map(|i| ((i as u32).wrapping_mul(37) + 5) & mask).collect();
            let blob = encode_lerc1_bitstuffer(&values, num_bits, count_bytes);
            let mut reader = ByteReader::new(&blob);
            let decoded = read(&mut reader, values.len()).unwrap();
            assert_eq!(decoded, values, "count_bytes={count_bytes}, num_bits={num_bits}");
            assert_eq!(reader.remaining(), 0);
        }
    }

    // Exact 32-bit boundary (`bit_pos == 32` refill) with `tail_bytes == 0`.
    let exact = [0xAAu32, 0x55, 0xCC, 0x33];
    let blob_exact = encode_lerc1_bitstuffer(&exact, 8, 1);
    let mut r_exact = ByteReader::new(&blob_exact);
    assert_eq!(read(&mut r_exact, 4).unwrap(), exact);
    assert_eq!(r_exact.remaining(), 0);
}

#[test]
fn lerc1_bitstuffer_clears_stale_vec_and_rejects_corrupt_headers() {
    // Empty input, short header, `bits67 == 3`, `num_bits >= 32`, `num_elements > max`, truncated.
    assert_eq!(read(&mut ByteReader::new(&[]), 10), Err(ErrCode::Failed));
    assert_eq!(read(&mut ByteReader::new(&[0xC1, 0x01]), 10), Err(ErrCode::Failed));
    assert_eq!(read(&mut ByteReader::new(&[32, 0x01, 0, 0, 0]), 10), Err(ErrCode::Failed));
    assert_eq!(read(&mut ByteReader::new(&[0x81, 11]), 10), Err(ErrCode::Failed));
    assert_eq!(read(&mut ByteReader::new(&[0x84, 4, 0xAA]), 10), Err(ErrCode::Failed));

    // `num_bits == 0` and `num_elements == 0` clear stale elements from `data_vec`.
    let mut scratch = vec![123u32, 456, 789];
    read_into(&mut ByteReader::new(&[0x80, 2]), &mut scratch, 4).unwrap();
    assert_eq!(scratch, [0, 0]);

    let mut scratch_zero = vec![7u32; 3];
    read_into(&mut ByteReader::new(&[0x81, 0]), &mut scratch_zero, 4).unwrap();
    assert!(scratch_zero.is_empty());
}
