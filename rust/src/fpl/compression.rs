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

//! Fast entropy estimation and byte-plane compression wrappers (`fpl_Compression.{h,cpp}`).

#![forbid(unsafe_code)]

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::error::LercResult;
use crate::fpl::esri_huffman::{decode_huffman, encode_huffman};
use crate::limits::log2_f64;

/// Stride used for fast sampling entropy estimates (`PRIME_MULT`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PRIME_MULT: usize = 7;

#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
const LOG2_INT_TABLE: [f64; 65] = [
    0.0,
    0.0,
    1.0,
    1.584962500721156,
    2.0,
    2.321928094887362,
    2.584962500721156,
    2.807354922057604,
    3.0,
    3.169925001442312,
    core::f64::consts::LOG2_10,
    3.4594316186372973,
    3.584962500721156,
    3.700439718141092,
    3.807354922057604,
    3.9068905956085187,
    4.0,
    4.087462841250339,
    4.169925001442312,
    4.247927513443585,
    4.321928094887363,
    4.392317422778761,
    4.459431618637297,
    4.523561956057013,
    4.584962500721156,
    4.643856189774724,
    4.700439718141092,
    4.754887502163468,
    4.807354922057604,
    4.857980995127572,
    4.906890595608519,
    4.954196310386875,
    5.0,
    5.044394119358453,
    5.087462841250339,
    5.129283016944966,
    5.169925001442312,
    5.20945336562895,
    5.247927513443585,
    5.285402218862249,
    5.321928094887363,
    5.357552004618084,
    5.392317422778761,
    5.426264754702098,
    5.459431618637297,
    5.491853096329675,
    5.523561956057013,
    5.554588851677638,
    5.584962500721156,
    5.614709844115208,
    5.643856189774724,
    5.672425341971495,
    5.700439718141092,
    5.727920454563199,
    5.754887502163468,
    5.78135971352466,
    5.807354922057604,
    5.832890014164741,
    5.857980995127572,
    5.882643049361842,
    5.906890595608519,
    5.930737337562887,
    5.954196310386875,
    5.977279923499917,
    6.0,
];

/// Computes sampled Shannon entropy byte-size estimate matching `fpl_Compression::getEntropySize`.
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        data@.len() == 0 ==> ret == 0,
))]
pub fn get_entropy_size(data: &[u8]) -> usize {
    let mut table = [0u64; 256];
    let mut total_count = 0u64;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            data@.len() == 0 ==> total_count == 0,
    ))]
    for chunk in data.chunks(PRIME_MULT) {
        if let Some(&byte) = chunk.first() {
            total_count = total_count.wrapping_add(1);
            if let Some(slot) = table.get_mut(usize::from(byte)) {
                *slot = slot.wrapping_add(1);
            }
        }
    }

    if total_count == 0 {
        return 0;
    }

    let total_f64 = total_count as f64;
    let log2_total = log2_f64(total_f64);
    let mut total_bits = 0.0_f64;
    for &count in &table {
        if count == 0 {
            continue;
        }
        let count_f64 = count as f64;
        let log2_cnt = match LOG2_INT_TABLE.get(count as usize) {
            Some(&v) => v,
            None => log2_f64(count_f64),
        };
        total_bits += (log2_total - log2_cnt) * count_f64;
    }

    ((total_bits + 7.0) / 8.0) as usize
}

/// Compresses a single byte plane using Esri FPL Huffman/RLE/PackBits (`compress_buffer`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compress_buffer(data: &[u8]) -> LercResult<Vec<u8>> {
    encode_huffman(data, true)
}

/// Decompresses a single byte plane into `uncompressed_size` bytes (`extract_buffer`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Ok(v) => v@.len() == uncompressed_size,
            Err(_) => true,
        }
))]
pub fn extract_buffer(data: &[u8], uncompressed_size: usize) -> LercResult<Vec<u8>> {
    decode_huffman(data, uncompressed_size)
}
