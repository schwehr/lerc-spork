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

//! Fletcher-32 checksum matching `Lerc2::ComputeChecksumFletcher32`.

#![forbid(unsafe_code)]

/// Maximum number of 16-bit pairs summed before folding to keep sums within `u32`.
const FLETCHER_CHUNK_PAIRS: usize = 359;

/// Computes LERC2's modified byte-wise Fletcher-32 checksum over `bytes` (`Lerc2.cpp:1037-1064`).
///
/// Adjacent bytes `(b0, b1)` are combined big-endian as `(b0 << 8) + b1`, with any trailing odd
/// byte treated as `(b << 8)`. Empty slices return `0xffff_ffff`.
#[must_use]
pub fn compute_checksum_fletcher32(bytes: &[u8]) -> u32 {
    let mut sum1: u32 = 0xffff;
    let mut sum2: u32 = 0xffff;

    let (pairs, tail) = bytes.as_chunks::<2>();
    for chunk in pairs.chunks(FLETCHER_CHUNK_PAIRS) {
        let (blocks8, rem) = chunk.as_chunks::<8>();
        for &[[a0, a1], [b0, b1], [c0, c1], [d0, d1], [e0, e1], [f0, f1], [g0, g1], [h0, h1]] in
            blocks8
        {
            let w0 = (u32::from(a0) << 8) | u32::from(a1);
            let w1 = (u32::from(b0) << 8) | u32::from(b1);
            let w2 = (u32::from(c0) << 8) | u32::from(c1);
            let w3 = (u32::from(d0) << 8) | u32::from(d1);
            let w4 = (u32::from(e0) << 8) | u32::from(e1);
            let w5 = (u32::from(f0) << 8) | u32::from(f1);
            let w6 = (u32::from(g0) << 8) | u32::from(g1);
            let w7 = (u32::from(h0) << 8) | u32::from(h1);
            let s_words = ((w0.wrapping_add(w1)).wrapping_add(w2.wrapping_add(w3)))
                .wrapping_add((w4.wrapping_add(w5)).wrapping_add(w6.wrapping_add(w7)));
            let s_weighted = (w0.wrapping_mul(8).wrapping_add(w1.wrapping_mul(7)))
                .wrapping_add(w2.wrapping_mul(6).wrapping_add(w3.wrapping_mul(5)))
                .wrapping_add(
                    (w4.wrapping_mul(4).wrapping_add(w5.wrapping_mul(3)))
                        .wrapping_add(w6.wrapping_mul(2).wrapping_add(w7)),
                );
            sum2 = sum2.wrapping_add(sum1.wrapping_mul(8)).wrapping_add(s_weighted);
            sum1 = sum1.wrapping_add(s_words);
        }
        for &[b0, b1] in rem {
            sum1 = sum1.wrapping_add(u32::from(b0) << 8).wrapping_add(u32::from(b1));
            sum2 = sum2.wrapping_add(sum1);
        }
        sum1 = (sum1 & 0xffff).wrapping_add(sum1 >> 16);
        sum2 = (sum2 & 0xffff).wrapping_add(sum2 >> 16);
    }

    if let Some(&b) = tail.first() {
        sum1 = sum1.wrapping_add(u32::from(b) << 8);
        sum2 = sum2.wrapping_add(sum1);
    }

    sum1 = (sum1 & 0xffff).wrapping_add(sum1 >> 16);
    sum2 = (sum2 & 0xffff).wrapping_add(sum2 >> 16);

    (sum2 << 16) | sum1
}

#[cfg(test)]
#[path = "checksum_tests.rs"]
mod tests;
