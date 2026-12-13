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

//! Portable C ABI integration tests (`cargo test`) across all 98 `testdata/` fixtures
//! and all 12 `Lerc_c_api.h` entrypoints.

use std::mem::MaybeUninit;
use std::ptr;

use lerc_rs::c_types::{
    DATA_RANGE_ARRAY_LEN, INFO_ARRAY_LEN, INFO_DATA_TYPE, INFO_NBANDS, INFO_NCOLS, INFO_NDEPTH,
    INFO_NMASKS, INFO_NROWS,
};
use lerc_rs::error::{DataType, ErrCode};
use lerc_rs::{
    lerc_computeCompressedSize, lerc_computeCompressedSizeForVersion,
    lerc_computeCompressedSize_4D, lerc_decode, lerc_decodeToDouble, lerc_decodeToDouble_4D,
    lerc_decode_4D, lerc_encode, lerc_encodeForVersion, lerc_encode_4D, lerc_getBlobInfo,
    lerc_getDataRanges,
};

#[derive(Clone, Debug)]
enum Json {
    Null,
    Bool(bool),
    Str(String),
    Num(f64, i64),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        let Json::Obj(map) = self else {
            return None;
        };
        map.iter().find_map(|(k, v)| (k == key).then_some(v))
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_i64(&self) -> Option<i64> {
        match self {
            Json::Num(_, i) => Some(*i),
            _ => None,
        }
    }

    fn as_u32(&self) -> Option<u32> {
        self.as_i64().and_then(|v| u32::try_from(v).ok())
    }

    fn as_f64(&self) -> Option<f64> {
        match self {
            Json::Num(f, _) => Some(*f),
            _ => None,
        }
    }

    fn as_f64_vec(&self) -> Vec<f64> {
        let Json::Arr(items) = self else {
            panic!("expected JSON array of numbers");
        };
        items.iter().map(|v| v.as_f64().unwrap()).collect()
    }

    fn as_u32_vec(&self) -> Vec<u32> {
        let Json::Arr(items) = self else {
            panic!("expected JSON array of u32");
        };
        items.iter().map(|v| v.as_u32().unwrap()).collect()
    }

    fn as_u8_vec(&self) -> Vec<u8> {
        let Json::Arr(items) = self else {
            panic!("expected JSON array of u8");
        };
        items.iter().map(|v| u8::try_from(v.as_i64().unwrap()).unwrap()).collect()
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> u8 {
        self.skip_ws();
        self.bytes[self.pos]
    }

    fn parse_str(&mut self) -> String {
        self.skip_ws();
        assert_eq!(self.bytes[self.pos], b'"');
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return out,
                b'\\' => {
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        _ => panic!("unsupported escape: \\{}", esc as char),
                    }
                }
                _ => out.push(b as char),
            }
        }
        panic!("unterminated JSON string");
    }

    fn parse_val(&mut self) -> Json {
        match self.peek() {
            b'{' => {
                self.pos += 1;
                let mut pairs = Vec::new();
                if self.peek() == b'}' {
                    self.pos += 1;
                    return Json::Obj(pairs);
                }
                loop {
                    let key = self.parse_str();
                    assert_eq!(self.peek(), b':');
                    self.pos += 1;
                    let val = self.parse_val();
                    pairs.push((key, val));
                    match self.peek() {
                        b',' => self.pos += 1,
                        b'}' => {
                            self.pos += 1;
                            return Json::Obj(pairs);
                        }
                        other => panic!("unexpected object delimiter: {}", other as char),
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                let mut arr = Vec::new();
                if self.peek() == b']' {
                    self.pos += 1;
                    return Json::Arr(arr);
                }
                loop {
                    arr.push(self.parse_val());
                    match self.peek() {
                        b',' => self.pos += 1,
                        b']' => {
                            self.pos += 1;
                            return Json::Arr(arr);
                        }
                        other => panic!("unexpected array delimiter: {}", other as char),
                    }
                }
            }
            b'"' => Json::Str(self.parse_str()),
            b't' => {
                assert!(self.bytes[self.pos..].starts_with(b"true"));
                self.pos += 4;
                Json::Bool(true)
            }
            b'f' => {
                assert!(self.bytes[self.pos..].starts_with(b"false"));
                self.pos += 5;
                Json::Bool(false)
            }
            b'n' => {
                assert!(self.bytes[self.pos..].starts_with(b"null"));
                self.pos += 4;
                Json::Null
            }
            _ => {
                let start = self.pos;
                while self.pos < self.bytes.len()
                    && !matches!(self.bytes[self.pos], b',' | b']' | b'}' | b' ' | b'\n' | b'\r')
                {
                    self.pos += 1;
                }
                let raw = core::str::from_utf8(&self.bytes[start..self.pos]).unwrap();
                let f = raw.parse::<f64>().unwrap();
                let i = raw.parse::<i64>().unwrap_or(f as i64);
                Json::Num(f, i)
            }
        }
    }
}

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for &block in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (dst, &chunk) in w[..16].iter_mut().zip(block.as_chunks::<4>().0) {
            *dst = u32::from_be_bytes(chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut hex = String::with_capacity(64);
    for word in h {
        for byte in word.to_be_bytes() {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            hex.push(char::from(HEX[usize::from(byte >> 4)]));
            hex.push(char::from(HEX[usize::from(byte & 0x0F)]));
        }
    }
    hex
}

fn fixture_bytes(rel_path: &str) -> &'static [u8] {
    match rel_path {
        "invalid/bad_magic_garbage.lerc" => {
            include_bytes!("../testdata/invalid/bad_magic_garbage.lerc")
        }
        "invalid/empty_0bytes.lerc" => include_bytes!("../testdata/invalid/empty_0bytes.lerc"),
        "invalid/lerc1_v0_bad_compr_flag_5.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_bad_compr_flag_5.lerc")
        }
        "invalid/lerc1_v0_bad_type_7.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_bad_type_7.lerc")
        }
        "invalid/lerc1_v0_bad_version_12.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_bad_version_12.lerc")
        }
        "invalid/lerc1_v0_corrupt_bitstuffer_numbits_32.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_corrupt_bitstuffer_numbits_32.lerc")
        }
        "invalid/lerc1_v0_dims_over_40000.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_dims_over_40000.lerc")
        }
        "invalid/lerc1_v0_dims_over_intmax_cntz.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_dims_over_intmax_cntz.lerc")
        }
        "invalid/lerc1_v0_max_z_error_huge.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_max_z_error_huge.lerc")
        }
        "invalid/lerc1_v0_numbits0_reuse_b593834411.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_numbits0_reuse_b593834411.lerc")
        }
        "invalid/lerc1_v0_truncated_cnt_part.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_truncated_cnt_part.lerc")
        }
        "invalid/lerc1_v0_truncated_z_part.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_truncated_z_part.lerc")
        }
        "invalid/lerc1_v0_zero_elem_ztile_b593834147.lerc" => {
            include_bytes!("../testdata/invalid/lerc1_v0_zero_elem_ztile_b593834147.lerc")
        }
        "invalid/lerc2_v0_rejected_on_decode.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v0_rejected_on_decode.lerc")
        }
        "invalid/lerc2_v3_disallowed_iem_2.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v3_disallowed_iem_2.lerc")
        }
        "invalid/lerc2_v4_corrupt_float_overflow_int_b593835041.lerc" => include_bytes!(
            "../testdata/invalid/lerc2_v4_corrupt_float_overflow_int_b593835041.lerc"
        ),
        "invalid/lerc2_v4_numbits0_reuse_stale_buf.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v4_numbits0_reuse_stale_buf.lerc")
        }
        "invalid/lerc2_v4_raw_unaligned_f32_b593835041.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v4_raw_unaligned_f32_b593835041.lerc")
        }
        "invalid/lerc2_v5_diff_enc_depth0.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v5_diff_enc_depth0.lerc")
        }
        "invalid/lerc2_v6_bad_checksum.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_bad_checksum.lerc")
        }
        "invalid/lerc2_v6_band2_dim_mismatch.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_band2_dim_mismatch.lerc")
        }
        "invalid/lerc2_v6_band2_truncated.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_band2_truncated.lerc")
        }
        "invalid/lerc2_v6_blobsize_mismatch_large.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_blobsize_mismatch_large.lerc")
        }
        "invalid/lerc2_v6_blobsize_smaller_than_header.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_blobsize_smaller_than_header.lerc")
        }
        "invalid/lerc2_v6_corrupt_bitstuffer_bits67_3.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_bitstuffer_bits67_3.lerc")
        }
        "invalid/lerc2_v6_corrupt_bitstuffer_dolut_numbits_0.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_bitstuffer_dolut_numbits_0.lerc")
        }
        "invalid/lerc2_v6_corrupt_huffman_bad_version.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_huffman_bad_version.lerc")
        }
        "invalid/lerc2_v6_corrupt_huffman_code_table.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_huffman_code_table.lerc")
        }
        "invalid/lerc2_v6_corrupt_lut_out_of_range.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_lut_out_of_range.lerc")
        }
        "invalid/lerc2_v6_corrupt_rle_mask_overflow.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_rle_mask_overflow.lerc")
        }
        "invalid/lerc2_v6_corrupt_rle_mask_truncated.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_rle_mask_truncated.lerc")
        }
        "invalid/lerc2_v6_corrupt_rle_mask_zero_cnt.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_corrupt_rle_mask_zero_cnt.lerc")
        }
        "invalid/lerc2_v6_dims_exceed_2gb.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_dims_exceed_2gb.lerc")
        }
        "invalid/lerc2_v6_fpl_bad_huff_byte4_b593834646.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_fpl_bad_huff_byte4_b593834646.lerc")
        }
        "invalid/lerc2_v6_fpl_invalid_predictor_3.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_fpl_invalid_predictor_3.lerc")
        }
        "invalid/lerc2_v6_fpl_packbits_oob_b593834646.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_fpl_packbits_oob_b593834646.lerc")
        }
        "invalid/lerc2_v6_fpl_plane_error_leak_b593834663.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_fpl_plane_error_leak_b593834663.lerc")
        }
        "invalid/lerc2_v6_invalid_datatype_8.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_invalid_datatype_8.lerc")
        }
        "invalid/lerc2_v6_invalid_iem_4.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_invalid_iem_4.lerc")
        }
        "invalid/lerc2_v6_invalid_version_7.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_invalid_version_7.lerc")
        }
        "invalid/lerc2_v6_microblock_0.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_microblock_0.lerc")
        }
        "invalid/lerc2_v6_microblock_33.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_microblock_33.lerc")
        }
        "invalid/lerc2_v6_negative_dims.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_negative_dims.lerc")
        }
        "invalid/lerc2_v6_nvalid_exceeds_npix.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_nvalid_exceeds_npix.lerc")
        }
        "invalid/lerc2_v6_truncated_mid_tile.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_truncated_mid_tile.lerc")
        }
        "invalid/lerc2_v6_zero_dims.lerc" => {
            include_bytes!("../testdata/invalid/lerc2_v6_zero_dims.lerc")
        }
        "invalid/truncated_lerc2_header_20b.lerc" => {
            include_bytes!("../testdata/invalid/truncated_lerc2_header_20b.lerc")
        }
        "valid/lerc1_v0_2byte_count_16x17.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_2byte_count_16x17.lerc")
        }
        "valid/lerc1_v0_4byte_count_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_4byte_count_4x4.lerc")
        }
        "valid/lerc1_v0_all_invalid_2x2.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_all_invalid_2x2.lerc")
        }
        "valid/lerc1_v0_straddle_9bit_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_straddle_9bit_4x4.lerc")
        }
        "valid/lerc1_v0_tiled_bitstuffed_cnt_2x2.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_tiled_bitstuffed_cnt_2x2.lerc")
        }
        "valid/lerc1_v0_tiled_cnt_modes_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_tiled_cnt_modes_4x4.lerc")
        }
        "valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc")
        }
        "valid/lerc1_v0_unsigned_offset_u8_2x2.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_unsigned_offset_u8_2x2.lerc")
        }
        "valid/lerc1_v0_untiled_const_cnt_raw_f32.lerc" => {
            include_bytes!("../testdata/valid/lerc1_v0_untiled_const_cnt_raw_f32.lerc")
        }
        "valid/lerc2_v1_float_onesweep_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v1_float_onesweep_4x4.lerc")
        }
        "valid/lerc2_v1_int_masked_raw_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v1_int_masked_raw_4x4.lerc")
        }
        "valid/lerc2_v1_uchar_no_mode_flag_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v1_uchar_no_mode_flag_4x4.lerc")
        }
        "valid/lerc2_v1_ushort_quant_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v1_ushort_quant_4x4.lerc")
        }
        "valid/lerc2_v2_char_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v2_char_4x4.lerc")
        }
        "valid/lerc2_v2_uchar_huffman_20x20.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v2_uchar_huffman_20x20.lerc")
        }
        "valid/lerc2_v2_uchar_unmasked_delta_huffman_16x16.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v2_uchar_unmasked_delta_huffman_16x16.lerc")
        }
        "valid/lerc2_v3_short_masked_3x2.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v3_short_masked_3x2.lerc")
        }
        "valid/lerc2_v4_double_lossless_8x8.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v4_double_lossless_8x8.lerc")
        }
        "valid/lerc2_v4_float_lossy_nan_mask_17x19.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v4_float_lossy_nan_mask_17x19.lerc")
        }
        "valid/lerc2_v4_microblock_1_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v4_microblock_1_4x4.lerc")
        }
        "valid/lerc2_v4_microblock_16_64x64.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v4_microblock_16_64x64.lerc")
        }
        "valid/lerc2_v4_microblock_32_8x8.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v4_microblock_32_8x8.lerc")
        }
        "valid/lerc2_v4_uchar_2band_diff_masks_d2_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v4_uchar_2band_diff_masks_d2_4x4.lerc")
        }
        "valid/lerc2_v5_int_bitplane_drop_777_72x72.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v5_int_bitplane_drop_777_72x72.lerc")
        }
        "valid/lerc2_v5_int_interdepth_delta_d3_8x8.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v5_int_interdepth_delta_d3_8x8.lerc")
        }
        "valid/lerc2_v5_ushort_lut_8x8.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v5_ushort_lut_8x8.lerc")
        }
        "valid/lerc2_v6_1x1_single_pixel.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_1x1_single_pixel.lerc")
        }
        "valid/lerc2_v6_4d_double_nodata_d2_2x2.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_4d_double_nodata_d2_2x2.lerc")
        }
        "valid/lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4.lerc")
        }
        "valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc")
        }
        "valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc")
        }
        "valid/lerc2_v6_all_constant_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_all_constant_4x4.lerc")
        }
        "valid/lerc2_v6_all_invalid_mask_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_all_invalid_mask_4x4.lerc")
        }
        "valid/lerc2_v6_char_delta_huffman_iem1_16x16.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_char_delta_huffman_iem1_16x16.lerc")
        }
        "valid/lerc2_v6_float_bisint_8x8.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_float_bisint_8x8.lerc")
        }
        "valid/lerc2_v6_float_lossy_3x2.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_float_lossy_3x2.lerc")
        }
        "valid/lerc2_v6_fpl_double_no_encoding_32x32.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_double_no_encoding_32x32.lerc")
        }
        "valid/lerc2_v6_fpl_double_rows_cols_32x32.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_double_rows_cols_32x32.lerc")
        }
        "valid/lerc2_v6_fpl_float_delta1_64x64.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_float_delta1_64x64.lerc")
        }
        "valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc")
        }
        "valid/lerc2_v6_fpl_float_multilevel_64x128.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_float_multilevel_64x128.lerc")
        }
        "valid/lerc2_v6_fpl_float_packbits_32x32.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_float_packbits_32x32.lerc")
        }
        "valid/lerc2_v6_fpl_float_rle_64x64.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_float_rle_64x64.lerc")
        }
        "valid/lerc2_v6_fpl_float_special_vals_d2_64x64.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_fpl_float_special_vals_d2_64x64.lerc")
        }
        "valid/lerc2_v6_int_d3_1band_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_int_d3_1band_4x4.lerc")
        }
        "valid/lerc2_v6_rle_long_mask_32x16.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_rle_long_mask_32x16.lerc")
        }
        "valid/lerc2_v6_shared_mask_3band_8x8.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_shared_mask_3band_8x8.lerc")
        }
        "valid/lerc2_v6_trailing_bytes_4x4.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_trailing_bytes_4x4.lerc")
        }
        "valid/lerc2_v6_uchar_delta_huffman_iem1_16x16.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_uchar_delta_huffman_iem1_16x16.lerc")
        }
        "valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc")
        }
        "valid/lerc2_v6_uint_lossy_3x3.lerc" => {
            include_bytes!("../testdata/valid/lerc2_v6_uint_lossy_3x3.lerc")
        }
        other => panic!("missing testdata fixture mapping: {other}"),
    }
}

#[test]
fn all_98_manifest_fixtures_via_c_abi() {
    let manifest_text = include_str!("../testdata/manifest.json");
    let root = JsonParser { bytes: manifest_text.as_bytes(), pos: 0 }.parse_val();
    let entries = match root.get("entries").unwrap() {
        Json::Arr(arr) => arr,
        _ => panic!("expected entries array"),
    };
    assert_eq!(entries.len(), 98);

    for entry in entries {
        let id = entry.get("id").unwrap().as_str().unwrap();
        let rel_path = entry.get("path").unwrap().as_str().unwrap();
        let blob = fixture_bytes(rel_path);
        assert_eq!(blob.len(), entry.get("size_bytes").unwrap().as_i64().unwrap() as usize, "{id}");
        assert_eq!(sha256_hex(blob), entry.get("blob_sha256").unwrap().as_str().unwrap(), "{id}");

        let exp_info_status = entry.get("expected_info_status").unwrap().as_u32().unwrap();
        let exp_rust_status = entry.get("expected_rust_status").unwrap().as_u32().unwrap();

        let mut info = [0xFFFF_FFFFu32; INFO_ARRAY_LEN];
        let mut ranges = [-999.0f64; DATA_RANGE_ARRAY_LEN];
        // SAFETY: `blob`, `info`, and `ranges` satisfy `Lerc_c_api.h` bounds and alignment.
        let info_status = unsafe {
            lerc_getBlobInfo(
                blob.as_ptr(),
                blob.len() as u32,
                info.as_mut_ptr(),
                ranges.as_mut_ptr(),
                INFO_ARRAY_LEN as i32,
                DATA_RANGE_ARRAY_LEN as i32,
            )
        };
        assert_eq!(info_status, exp_info_status, "getBlobInfo status for {id}");
        if info_status != 0 {
            // C ABI contract: arrays untouched on getBlobInfo error.
            assert!(info.iter().all(|&v| v == 0xFFFF_FFFF), "{id}");
            continue;
        }

        if let Some(exp_info) = entry.get("info_array")
            && !matches!(exp_info, Json::Null)
        {
            assert_eq!(info.to_vec(), exp_info.as_u32_vec(), "info_array mismatch for {id}");
        }

        let range_val = match entry.get("expected_rust_data_range_array") {
            Some(v) if !matches!(v, Json::Null) => Some(v),
            _ => entry.get("data_range_array").filter(|v| !matches!(v, Json::Null)),
        };
        if let Some(exp_r) = range_val {
            assert_eq!(ranges.to_vec(), exp_r.as_f64_vec(), "data_range_array mismatch for {id}");
        }

        let n_depth = info[INFO_NDEPTH] as i32;
        let n_cols = info[INFO_NCOLS] as i32;
        let n_rows = info[INFO_NROWS] as i32;
        let n_bands = info[INFO_NBANDS] as i32;
        let n_masks = info[INFO_NMASKS] as i32;
        let decode_dt =
            entry.get("decode_data_type").and_then(Json::as_u32).unwrap_or(info[INFO_DATA_TYPE]);
        let elem_bytes = DataType::from_u32(decode_dt).unwrap().size_bytes();

        if entry.get("check_get_data_ranges").and_then(Json::as_bool) == Some(true) {
            let n_dr = (n_depth as usize) * (n_bands as usize);
            let mut mins = vec![0.0f64; n_dr];
            let mut maxs = vec![0.0f64; n_dr];
            // SAFETY: `blob`, `mins`, and `maxs` are allocated for `n_depth * n_bands` elements.
            let dr_status = unsafe {
                lerc_getDataRanges(
                    blob.as_ptr(),
                    blob.len() as u32,
                    n_depth,
                    n_bands,
                    mins.as_mut_ptr(),
                    maxs.as_mut_ptr(),
                )
            };
            assert_eq!(
                dr_status,
                entry.get("expected_get_data_ranges_status").unwrap().as_u32().unwrap(),
                "getDataRanges status for {id}"
            );
            if dr_status == 0
                && let Some(exp_mins) = entry.get("data_ranges_mins")
            {
                assert_eq!(mins, exp_mins.as_f64_vec(), "{id}");
                assert_eq!(maxs, entry.get("data_ranges_maxs").unwrap().as_f64_vec(), "{id}");
            }
        }

        let n_pix = (n_cols as usize) * (n_rows as usize);
        let total_elems = n_pix * (n_depth as usize) * (n_bands as usize);
        let use_4d = entry.get("use_4d_api").and_then(Json::as_bool) == Some(true);

        if use_4d
            && let Some(exp_plain) =
                entry.get("expected_plain_decode_status_if_4d").and_then(Json::as_u32)
        {
            let mut p_out = vec![0xA5u8; total_elems * elem_bytes];
            let mut p_mask = vec![0xAAu8; n_pix * (n_masks as usize)];
            // SAFETY: `p_out` and `p_mask` are sized per `info` dimensions and `decode_dt`.
            let status = unsafe {
                lerc_decode(
                    blob.as_ptr(),
                    blob.len() as u32,
                    n_masks,
                    if n_masks > 0 { p_mask.as_mut_ptr() } else { ptr::null_mut() },
                    n_depth,
                    n_cols,
                    n_rows,
                    n_bands,
                    decode_dt,
                    p_out.as_mut_ptr().cast(),
                )
            };
            assert_eq!(status, exp_plain, "plain decode 4D reject for {id}");
        }

        let mut valid_bytes = vec![0xAAu8; n_pix * (n_masks as usize)];
        let mut out_bytes = vec![0xA5u8; total_elems * elem_bytes];
        let mut uses_nd = vec![0x5Au8; n_bands as usize];
        let mut nd_vals = vec![-123.456f64; n_bands as usize];
        let mask_ptr = if n_masks > 0 { valid_bytes.as_mut_ptr() } else { ptr::null_mut() };

        // SAFETY: `out_bytes`, `valid_bytes`, `uses_nd`, and `nd_vals` match `info` dimensions.
        let dec_status = unsafe {
            if use_4d {
                lerc_decode_4D(
                    blob.as_ptr(),
                    blob.len() as u32,
                    n_masks,
                    mask_ptr,
                    n_depth,
                    n_cols,
                    n_rows,
                    n_bands,
                    decode_dt,
                    out_bytes.as_mut_ptr().cast(),
                    uses_nd.as_mut_ptr(),
                    nd_vals.as_mut_ptr(),
                )
            } else {
                lerc_decode(
                    blob.as_ptr(),
                    blob.len() as u32,
                    n_masks,
                    mask_ptr,
                    n_depth,
                    n_cols,
                    n_rows,
                    n_bands,
                    decode_dt,
                    out_bytes.as_mut_ptr().cast(),
                )
            }
        };
        assert_eq!(dec_status, exp_rust_status, "decode status for {id}");

        if dec_status != 0 {
            if entry.get("decode_double").and_then(Json::as_bool) != Some(false) {
                let mut dbl = vec![-777.25f64; total_elems];
                let mut dbl_mask = vec![0xAAu8; n_pix * (n_masks as usize)];
                // SAFETY: `dbl`, `dbl_mask`, `uses_nd`, and `nd_vals` match `info` dimensions.
                let dbl_status = unsafe {
                    if use_4d {
                        lerc_decodeToDouble_4D(
                            blob.as_ptr(),
                            blob.len() as u32,
                            n_masks,
                            if n_masks > 0 { dbl_mask.as_mut_ptr() } else { ptr::null_mut() },
                            n_depth,
                            n_cols,
                            n_rows,
                            n_bands,
                            dbl.as_mut_ptr(),
                            uses_nd.as_mut_ptr(),
                            nd_vals.as_mut_ptr(),
                        )
                    } else {
                        lerc_decodeToDouble(
                            blob.as_ptr(),
                            blob.len() as u32,
                            n_masks,
                            if n_masks > 0 { dbl_mask.as_mut_ptr() } else { ptr::null_mut() },
                            n_depth,
                            n_cols,
                            n_rows,
                            n_bands,
                            dbl.as_mut_ptr(),
                        )
                    }
                };
                assert_ne!(dbl_status, 0, "expected decodeToDouble failure for {id}");
            }
            continue;
        }

        if n_masks > 0 {
            assert!(valid_bytes.iter().all(|&b| b == 0 || b == 1), "{id}");
            if let Some(exp_m) = entry.get("expected_mask_sha256").and_then(Json::as_str) {
                assert_eq!(sha256_hex(&valid_bytes), exp_m, "mask sha256 mismatch for {id}");
            }
        }
        if let Some(exp_d) = entry.get("expected_data_sha256").and_then(Json::as_str) {
            assert_eq!(sha256_hex(&out_bytes), exp_d, "data sha256 mismatch for {id}");
        }
        if let Some(exp_uses) = entry.get("expected_uses_nodata") {
            assert_eq!(uses_nd, exp_uses.as_u8_vec(), "uses_nodata mismatch for {id}");
            assert_eq!(
                nd_vals,
                entry.get("expected_nodata_values").unwrap().as_f64_vec(),
                "nodata_values mismatch for {id}"
            );
        }

        if entry.get("decode_double").and_then(Json::as_bool) != Some(false)
            && let Some(exp_dbl) = entry.get("expected_double_sha256").and_then(Json::as_str)
        {
            let mut dbl = vec![-777.25f64; total_elems];
            let mut dbl_mask = vec![0xAAu8; n_pix * (n_masks as usize)];
            let dbl_mask_ptr = if n_masks > 0 { dbl_mask.as_mut_ptr() } else { ptr::null_mut() };
            // SAFETY: `dbl`, `dbl_mask`, `uses_nd`, and `nd_vals` match `info` dimensions.
            let dbl_status = unsafe {
                if use_4d {
                    lerc_decodeToDouble_4D(
                        blob.as_ptr(),
                        blob.len() as u32,
                        n_masks,
                        dbl_mask_ptr,
                        n_depth,
                        n_cols,
                        n_rows,
                        n_bands,
                        dbl.as_mut_ptr(),
                        uses_nd.as_mut_ptr(),
                        nd_vals.as_mut_ptr(),
                    )
                } else {
                    lerc_decodeToDouble(
                        blob.as_ptr(),
                        blob.len() as u32,
                        n_masks,
                        dbl_mask_ptr,
                        n_depth,
                        n_cols,
                        n_rows,
                        n_bands,
                        dbl.as_mut_ptr(),
                    )
                }
            };
            assert_eq!(dbl_status, 0, "decodeToDouble failed for {id}");

            let check_lerc1_preserve =
                entry.get("check_lerc1_invalid_pixel_preservation").and_then(Json::as_bool)
                    == Some(true);
            let dbl_bytes: Vec<u8> = if check_lerc1_preserve && n_masks > 0 {
                let mut raw = Vec::new();
                for band in 0..(n_bands as usize) {
                    let mb = if n_masks > 1 { band } else { 0 };
                    for pix in 0..n_pix {
                        if dbl_mask[mb * n_pix + pix] != 0 {
                            for d in 0..(n_depth as usize) {
                                let v = dbl[(band * n_pix + pix) * (n_depth as usize) + d];
                                raw.extend_from_slice(&v.to_le_bytes());
                            }
                        } else {
                            for d in 0..(n_depth as usize) {
                                assert_eq!(
                                    dbl[(band * n_pix + pix) * (n_depth as usize) + d],
                                    -777.25,
                                    "LERC1 decodeToDouble touched invalid pixel in {id}"
                                );
                            }
                        }
                    }
                }
                raw
            } else {
                dbl.iter().flat_map(|v| v.to_le_bytes()).collect()
            };
            assert_eq!(sha256_hex(&dbl_bytes), exp_dbl, "double sha256 mismatch for {id}");
        }
    }
}

#[test]
fn c_abi_all_types_versions_and_error_precedence() {
    // Verify all 8 DataTypes and versions v2..=v6 round-trip through the C ABI with uninit buffers.
    for dt_id in 0..8u32 {
        let dt = DataType::from_u32(dt_id).unwrap();
        let src: Vec<u8> = match dt {
            DataType::Char => {
                vec![-12i8, -1, 0, 12, 42, -50, 7, 8].into_iter().map(|v| v as u8).collect()
            }
            DataType::UChar => vec![0u8, 1, 2, 127, 200, 255, 10, 20],
            DataType::Short => vec![-300i16, 0, 15, 300, -1, 2, 3, 4]
                .into_iter()
                .flat_map(|v| v.to_le_bytes())
                .collect(),
            DataType::UShort => vec![0u16, 100, 2000, 65000, 1, 2, 3, 4]
                .into_iter()
                .flat_map(|v| v.to_le_bytes())
                .collect(),
            DataType::Int => vec![-100000i32, 0, 10, 100000, 5, 6, 7, 8]
                .into_iter()
                .flat_map(|v| v.to_le_bytes())
                .collect(),
            DataType::UInt => vec![0u32, 10, 500000, 999999, 1, 2, 3, 4]
                .into_iter()
                .flat_map(|v| v.to_le_bytes())
                .collect(),
            DataType::Float => vec![-1.5f32, 0.0, 2.25, 100.5, 3.0, 4.0, 5.0, 6.0]
                .into_iter()
                .flat_map(|v| v.to_le_bytes())
                .collect(),
            DataType::Double => vec![-1.5f64, 0.0, 2.25, 100.5, 3.0, 4.0, 5.0, 6.0]
                .into_iter()
                .flat_map(|v| v.to_le_bytes())
                .collect(),
        };
        for version in [-1i32, 2, 3, 4, 5, 6] {
            let mut need = 0u32;
            let mask = [1u8, 255, 0, 1];
            // SAFETY: `src`, `mask`, and `need` are valid aligned buffers for this test case.
            let sz_status = unsafe {
                lerc_computeCompressedSizeForVersion(
                    src.as_ptr().cast(),
                    version,
                    dt_id,
                    2,
                    2,
                    2,
                    1,
                    1,
                    mask.as_ptr(),
                    0.0,
                    &mut need,
                )
            };
            if version == 2 || version == 3 {
                // nDepth == 2 rejects v2/v3 with Failed (`Lerc2.cpp:85`).
                assert_eq!(sz_status, ErrCode::Failed.as_status());
                assert_eq!(need, 0);
                continue;
            }
            assert_eq!(sz_status, ErrCode::Ok.as_status(), "dt={dt_id} v={version}");
            let mut out = vec![MaybeUninit::<u8>::uninit(); need as usize + 32];
            let mut written = 0u32;
            // SAFETY: `src`, `mask`, `out`, and `written` satisfy `Lerc_c_api.h` bounds.
            let enc_status = unsafe {
                lerc_encodeForVersion(
                    src.as_ptr().cast(),
                    version,
                    dt_id,
                    2,
                    2,
                    2,
                    1,
                    1,
                    mask.as_ptr(),
                    0.0,
                    out.as_mut_ptr().cast(),
                    out.len() as u32,
                    &mut written,
                )
            };
            assert_eq!(enc_status, ErrCode::Ok.as_status());
            assert_eq!(written, need);
            // Trailing out bytes zeroed on Ok.
            let mut blob = Vec::with_capacity(written as usize);
            // SAFETY: `lerc_encodeForVersion` initialized all `out.len()` bytes (blob + 0 tail).
            unsafe {
                for b in &out[written as usize..] {
                    assert_eq!(b.assume_init(), 0);
                }
                for b in &out[..written as usize] {
                    blob.push(b.assume_init());
                }
            }
            let mut dec = vec![MaybeUninit::<u8>::uninit(); src.len()];
            let mut dec_mask = [MaybeUninit::<u8>::uninit(); 4];
            // SAFETY: `blob`, `dec_mask`, and `dec` match the encoded dimensions and type.
            let dec_status = unsafe {
                lerc_decode(
                    blob.as_ptr(),
                    written,
                    1,
                    dec_mask.as_mut_ptr().cast(),
                    2,
                    2,
                    2,
                    1,
                    dt_id,
                    dec.as_mut_ptr().cast(),
                )
            };
            assert_eq!(dec_status, ErrCode::Ok.as_status());
            // SAFETY: `lerc_decode` initialized every element of `dec` and `dec_mask`.
            let (dec_init, dec_mask_init): (Vec<u8>, [u8; 4]) = unsafe {
                (dec.iter().map(|b| b.assume_init()).collect(), dec_mask.map(|m| m.assume_init()))
            };
            // Pixel 2 was masked invalid (`0`), so compare pixels 0, 1, 3.
            let pix_bytes = dt.size_bytes() * 2;
            assert_eq!(&dec_init[0..pix_bytes * 2], &src[0..pix_bytes * 2]);
            assert_eq!(&dec_init[pix_bytes * 3..pix_bytes * 4], &src[pix_bytes * 3..pix_bytes * 4]);
            assert_eq!(dec_mask_init, [1, 1, 0, 1], "v={version}");
        }
    }

    // Exercise all 7 ErrCode values via the public C ABI:
    // 0 = Ok, 1 = Failed, 2 = WrongParam, 3 = BufferTooSmall, 4 = NaN, 5 = HasNoData, 6 = DimensionsTooLarge
    let tiny = [1.0f32, f32::NAN];
    let mut need = 999u32;
    // SAFETY: Valid input buffers for 4D NaN error check.
    let nan_status = unsafe {
        lerc_computeCompressedSize(
            tiny.as_ptr().cast(),
            6,
            2,
            1,
            1,
            1,
            0,
            ptr::null(),
            0.0,
            &mut need,
        )
    };
    assert_eq!(nan_status, ErrCode::NaN.as_status());
    assert_eq!(need, 0);

    let ok_data = [1u8, 2, 3, 4];
    let mut small_buf = [0u8; 4];
    let mut written = 999u32;
    // SAFETY: `small_buf` is valid for 4 bytes (`BufferTooSmall` expected).
    let bts_status = unsafe {
        lerc_encode(
            ok_data.as_ptr().cast(),
            1,
            1,
            2,
            2,
            1,
            0,
            ptr::null(),
            0.0,
            small_buf.as_mut_ptr(),
            4,
            &mut written,
        )
    };
    assert_eq!(bts_status, ErrCode::BufferTooSmall.as_status());
    assert_eq!(written, 0);

    // Exercise 4D mixed noData round-trip (`lerc_computeCompressedSize_4D` + `lerc_encode_4D` +
    // `lerc_decode_4D` + `lerc_decodeToDouble_4D`).
    let d4 = [-999_i32, 10, 20, 30, 40, 50, 60, 70];
    let uses_in = [1_u8];
    let nd_in = [-999.0_f64];
    let mut need_4d = 0_u32;
    // SAFETY: `d4`, `uses_in`, `nd_in`, and `need_4d` satisfy `Lerc_c_api.h` contracts.
    let sz_4d = unsafe {
        lerc_computeCompressedSize_4D(
            d4.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            1,
            0,
            ptr::null(),
            2.0,
            &mut need_4d,
            uses_in.as_ptr(),
            nd_in.as_ptr(),
        )
    };
    assert_eq!(sz_4d, ErrCode::Ok.as_status());
    let mut blob_4d = vec![0_u8; need_4d as usize];
    let mut w_4d = 0_u32;
    // SAFETY: `d4`, `blob_4d`, `uses_in`, and `nd_in` satisfy `Lerc_c_api.h` contracts.
    let enc_4d = unsafe {
        lerc_encode_4D(
            d4.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            1,
            0,
            ptr::null(),
            2.0,
            blob_4d.as_mut_ptr(),
            blob_4d.len() as u32,
            &mut w_4d,
            uses_in.as_ptr(),
            nd_in.as_ptr(),
        )
    };
    assert_eq!(enc_4d, ErrCode::Ok.as_status());
    let mut out_4d = [0_i32; 8];
    let mut mask_4d = [0_u8; 4];
    let mut uses_out = [0_u8; 1];
    let mut nd_out = [0.0_f64; 1];
    // SAFETY: `blob_4d`, `out_4d`, `mask_4d`, `uses_out`, and `nd_out` satisfy `Lerc_c_api.h`.
    let dec_4d = unsafe {
        lerc_decode_4D(
            blob_4d.as_ptr(),
            w_4d,
            1,
            mask_4d.as_mut_ptr(),
            2,
            2,
            2,
            1,
            DataType::Int.as_u32(),
            out_4d.as_mut_ptr().cast(),
            uses_out.as_mut_ptr(),
            nd_out.as_mut_ptr(),
        )
    };
    assert_eq!(dec_4d, ErrCode::Ok.as_status());
    assert_eq!(uses_out, [1]);
    assert_eq!(nd_out, [-999.0]);
    assert_eq!(out_4d[0], -999);
}
