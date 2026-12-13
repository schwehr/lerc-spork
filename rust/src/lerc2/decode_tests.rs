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

use alloc::vec;
use alloc::vec::Vec;

use super::*;
use crate::checksum::compute_checksum_fletcher32;
use crate::lerc2::header::{peek_header_info, LERC2_MAGIC};
use crate::lerc2::ranges::get_blob_info;
use crate::test_util::sha256_hex;

struct Lerc2ValidGolden<'a> {
    name: &'a str,
    blob: &'a [u8],
    exp_data_sha: &'a str,
    exp_mask_sha: Option<&'a str>,
}

type DecodedBlob = (Vec<u8>, Vec<u8>, Vec<(u8, f64)>);

struct NodataCheck<'a> {
    name: &'a str,
    blob: &'a [u8],
    expected: &'a [(u8, f64)],
}

fn decode_full_blob(blob: &[u8], expected_dt: Option<DataType>) -> LercResult<DecodedBlob> {
    let info = get_blob_info(blob, None)?;
    let dt = expected_dt.unwrap_or(info.dt);
    let n_pix = (info.n_cols as usize) * (info.n_rows as usize);
    let n_bands = info.n_bands as usize;
    let band_bytes = n_pix * (info.n_depth as usize) * dt.size_bytes();

    let mut dst = vec![0xA5_u8; band_bytes * n_bands];
    let mut masks = vec![0xAA_u8; n_pix * (info.n_masks as usize)];
    let mut nodata_meta = Vec::with_capacity(n_bands);
    let mut decoder = Lerc2Decoder::new();

    let mut offset = 0usize;
    for band in 0..n_bands {
        let slice = blob.get(offset..).ok_or(ErrCode::Failed)?;
        let mut reader = ByteReader::new(slice);
        let dst_band = &mut dst[band * band_bytes..(band + 1) * band_bytes];
        let mask_slice = if info.n_masks == 0 {
            None
        } else if info.n_masks == 1 {
            if band == 0 {
                Some(&mut masks[..n_pix])
            } else {
                None
            }
        } else {
            Some(&mut masks[band * n_pix..(band + 1) * n_pix])
        };

        let hdr = decoder.decode_band_bytes(&mut reader, dt, dst_band, mask_slice)?;
        let consumed = slice.len() - reader.remaining();
        assert!(
            consumed <= (hdr.blob_size as usize),
            "decoded beyond declared blob_size: {consumed} > {}",
            hdr.blob_size
        );
        let nd_orig = if hdr.pass_no_data_values != 0 {
            remap_no_data_bytes(dst_band, decoder.bit_mask(), &hdr)?;
            hdr.no_data_val_orig
        } else {
            0.0
        };
        nodata_meta.push((hdr.pass_no_data_values, nd_orig));
        offset += hdr.blob_size as usize;
    }

    Ok((dst, masks, nodata_meta))
}

#[test]
fn lerc2_all_42_valid_fixtures_match_manifest_sha256() {
    let goldens = [
        Lerc2ValidGolden {
            name: "lerc2_v1_float_onesweep_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_float_onesweep_4x4.lerc"),
            exp_data_sha: "0218052fe9048afaf0e7aec7908f5f61763d2477a5a690c22e4712d23bc747b9",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v1_int_masked_raw_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_int_masked_raw_4x4.lerc"),
            exp_data_sha: "2ebe001f5bc974bfdfd3c11f715c3e82ac6b466c83e5269c6f80fb3fd17fc593",
            exp_mask_sha: Some("4825572dbb45d2b8905beca985d8e2a5bebfec095121ed0fae2b9a93fc0a3579"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v1_uchar_no_mode_flag_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_uchar_no_mode_flag_4x4.lerc"),
            exp_data_sha: "9d5e9d386107fe7e4e44b351163b362c3f588ca91737bc26b55fa03288d08b91",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v1_ushort_quant_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_ushort_quant_4x4.lerc"),
            exp_data_sha: "c113dd600133e84eff1c4249adddd9987442b9fce0e12a89cc17a544f3568a1d",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v2_char_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v2_char_4x4.lerc"),
            exp_data_sha: "99ebe9fbb5b2c935bb4e607394ffbce172557f24a59add23fd60ea75f3752e61",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v2_uchar_huffman_20x20",
            blob: include_bytes!("../../testdata/valid/lerc2_v2_uchar_huffman_20x20.lerc"),
            exp_data_sha: "631e4f6c24f2a7f18c7f34c6a8963c4f05598d4bdd10fbb33f1e9542297d85f7",
            exp_mask_sha: Some("5325a99c8f952e3044b27627980719271364bb7a09b5de4c9d2532b489acbd1a"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v2_uchar_unmasked_delta_huffman_16x16",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v2_uchar_unmasked_delta_huffman_16x16.lerc"
            ),
            exp_data_sha: "fd1e61000073c2a925d6430a236ba0625382d994a2e893f6ff59e861d55f9f45",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v3_short_masked_3x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v3_short_masked_3x2.lerc"),
            exp_data_sha: "f68dc7851cd1f56b5015d37deae346cbd6d590920d1a834c2c5e499562828e5c",
            exp_mask_sha: Some("5a2aec1266df5b7b66343c7dc10304e805800c27a24c03cf3b600920bea6e80c"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v4_double_lossless_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_double_lossless_8x8.lerc"),
            exp_data_sha: "b908f47b9e19745577ca2b5d858757604a6f2882799c9e1f2a61948a3ec7cfac",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v4_float_lossy_nan_mask_17x19",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_float_lossy_nan_mask_17x19.lerc"),
            exp_data_sha: "f032f05925ad1eeb6f8c629b69c913aecc040cbfac2cfba1d092d932561fee5d",
            exp_mask_sha: Some("73c8063970ca436028fdea7d2d40dc51f0d4248099a2c786153703ce4f091a23"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v4_microblock_16_64x64",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_microblock_16_64x64.lerc"),
            exp_data_sha: "d10a364fa1116a410b4699a8f25bc403539411c545a7826528a77d57f8cfb5c5",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v4_microblock_1_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_microblock_1_4x4.lerc"),
            exp_data_sha: "9774afe2116a2ba0eccc78b8ed2589a639eba303f216317713332642beeb7c5e",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v4_microblock_32_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_microblock_32_8x8.lerc"),
            exp_data_sha: "1d49aa7e3575de33582eaa8aac9fe697f3109e755ddb609556677b779b47e64c",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v4_uchar_2band_diff_masks_d2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v4_uchar_2band_diff_masks_d2_4x4.lerc"
            ),
            exp_data_sha: "889c491122e0ea0b26c51e0fda37a46488d89544eadfb8a3f131d0942988e208",
            exp_mask_sha: Some("be0074e55d0d7672bee996d090ddab997397180601c3219c3da311375bfbd823"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v5_int_bitplane_drop_777_72x72",
            blob: include_bytes!("../../testdata/valid/lerc2_v5_int_bitplane_drop_777_72x72.lerc"),
            exp_data_sha: "b35259fd9da00108779dc3a20748a1dd412e6d1a7ade6f67d83228bcbf826c8c",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v5_int_interdepth_delta_d3_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v5_int_interdepth_delta_d3_8x8.lerc"),
            exp_data_sha: "d2237a7ad1f73edf4000c704b326d48a21f06976668baca1287cc21341971bc6",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v5_ushort_lut_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v5_ushort_lut_8x8.lerc"),
            exp_data_sha: "9eec2ad5e735c6536ee04f5b06a2e99de8ddf92ffd99e430e850fa96cf3a19f3",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_1x1_single_pixel",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_1x1_single_pixel.lerc"),
            exp_data_sha: "367da4259c7beab7a7ce59235298dd373143ba8100b46498843f0a3fdb821e85",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_4d_double_nodata_d2_2x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_4d_double_nodata_d2_2x2.lerc"),
            exp_data_sha: "84fd68c07670ea5e3ad150fd813199fa6ec363cf1867d04a165c88660088935d",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4.lerc"
            ),
            exp_data_sha: "aa6a38250fd3fd1330c73f2ac3bc18c293b087ac4570e7d87a239fd262267f80",
            exp_mask_sha: Some("8578f835fa474cae51c9d84ba1bd81a430e2012c47bfd06d9e3f2ec45308a042"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_4d_int_mixed_nodata_d2_2x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc"),
            exp_data_sha: "e015f90bcbbed038aac75497769d3302753034ffe302a3926a5b773572cc121c",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc"
            ),
            exp_data_sha: "46d0058001ed1aee531bdd57c2546621e2765e9c84f68878ad78f23e5b319915",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_all_constant_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_all_constant_4x4.lerc"),
            exp_data_sha: "65a87d7edb508eeebec71c4d5a0db68e32006dc647d8b471ee638b6f0d788c2e",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_all_invalid_mask_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_all_invalid_mask_4x4.lerc"),
            exp_data_sha: "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b",
            exp_mask_sha: Some("374708fff7719dd5979ec875d56cd2286f6d3cf7ec317a3b25632aab28ec37bb"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_char_delta_huffman_iem1_16x16",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_char_delta_huffman_iem1_16x16.lerc"
            ),
            exp_data_sha: "b65d1c384f90d37ab1081b6070be4d52f09990e25b232cabc053471d891cfdf5",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_float_bisint_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_float_bisint_8x8.lerc"),
            exp_data_sha: "249c66e19c80ac4589203a7cf15b0b79ed410780923b138defdde7811e1a90bf",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_float_lossy_3x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_float_lossy_3x2.lerc"),
            exp_data_sha: "4415e6cb30a5057ba6e70bd0df26ddc0a1b15f27bed5d2e8573d69aef9505c7d",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_int_d3_1band_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_int_d3_1band_4x4.lerc"),
            exp_data_sha: "6dc2dba15d4bb1963ddb0f64af8f7e3e226501e7ffcd521d3cf5ccfc32961a7d",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_rle_long_mask_32x16",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_rle_long_mask_32x16.lerc"),
            exp_data_sha: "b9506ba46a4f12f893e751cfcf302d108be76c2a09479f9f9ef39301cb03a227",
            exp_mask_sha: Some("ab7e1f2eadd59113e3d44d91919c3e7c1905bf3627862166d10608c89cfad197"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_shared_mask_3band_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_shared_mask_3band_8x8.lerc"),
            exp_data_sha: "0be95dcceb8c05b0f6b08b0cd1c3c1f9e864f29441682de211e75ebb325f1329",
            exp_mask_sha: Some("e2515e707683f85d1744f801e8e92ab887d5b9c7ef7c03a57bdbab30ce638917"),
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_trailing_bytes_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_trailing_bytes_4x4.lerc"),
            exp_data_sha: "14a151a09d10eb084c374d31cce79418433b89eb05a5e74b882dd2c81453aa87",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_uchar_delta_huffman_iem1_16x16",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_uchar_delta_huffman_iem1_16x16.lerc"
            ),
            exp_data_sha: "9a854084a017ffc42811b458c9ab7936857954c984a66dea934a5e3843760bd5",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_uchar_huffman_iem2_16x16",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc"),
            exp_data_sha: "644a1f0379321551ed9b6b526f164185af9832e4903757288689a83cd2ae5a20",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_uint_lossy_3x3",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_uint_lossy_3x3.lerc"),
            exp_data_sha: "fc92d40c51535b0633fd3f41bf7d32ccf3bd9ae72003c683f585580f0ea3b025",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_double_no_encoding_32x32",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_double_no_encoding_32x32.lerc"),
            exp_data_sha: "ca61cf29ce7c72d9d40fe6a4077792e0c27a2a1860606ca9e03b1d9af24489ae",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_double_rows_cols_32x32",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_double_rows_cols_32x32.lerc"),
            exp_data_sha: "4bd02c04bd614c2cbcbba6448658a11c3d1a9fda5eb9dc118ed731e281ac2597",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_float_delta1_64x64",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_delta1_64x64.lerc"),
            exp_data_sha: "82e1af39dd9b54e43f2da89227247d09bac6235153f5afa202c8506b1259cb10",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_float_huffman_normal_64x64",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc"
            ),
            exp_data_sha: "75f4663c00230cb18f4b337c7fb0a0df753eca1e298b5dc4ec75c3a047703ada",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_float_multilevel_64x128",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_multilevel_64x128.lerc"),
            exp_data_sha: "0e3a4ae3f7b8c6b7f876d0ab29da1117bc58c8d8238795d0b826ff700038a696",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_float_packbits_32x32",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_packbits_32x32.lerc"),
            exp_data_sha: "1c71333634c7b1059ec92069b2c9e994d54bcb422881d7c97ec18f6bcf3c55ab",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_float_rle_64x64",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_rle_64x64.lerc"),
            exp_data_sha: "254b6da52a97d04ed10f865d42745ba98a97e3ab497a785a866b579e1839c3a6",
            exp_mask_sha: None,
        },
        Lerc2ValidGolden {
            name: "lerc2_v6_fpl_float_special_vals_d2_64x64",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_fpl_float_special_vals_d2_64x64.lerc"
            ),
            exp_data_sha: "bc9629554ca621de4f9840a854ce9f534ee5aacff7d8c1c874b3c286c482bf8a",
            exp_mask_sha: None,
        },
    ];

    for g in &goldens {
        let (dst, masks, _) = decode_full_blob(g.blob, None).expect(g.name);
        assert_eq!(sha256_hex(&dst), g.exp_data_sha, "data sha mismatch for {}", g.name);
        if let Some(exp_m) = g.exp_mask_sha {
            assert_eq!(sha256_hex(&masks), exp_m, "mask sha mismatch for {}", g.name);
        }
    }

    // Verify per-band 4D noData flags and original sentinel values against manifest.
    let nodata_checks = [
        NodataCheck {
            name: "lerc2_v6_4d_double_nodata_d2_2x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_4d_double_nodata_d2_2x2.lerc"),
            expected: &[(1, -9999.5)],
        },
        NodataCheck {
            name: "lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4.lerc"
            ),
            expected: &[(1, -999.0)],
        },
        NodataCheck {
            name: "lerc2_v6_4d_int_mixed_nodata_d2_2x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc"),
            expected: &[(1, -9999.0)],
        },
        NodataCheck {
            name: "lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc"
            ),
            expected: &[(1, -777.0), (0, 0.0)],
        },
    ];
    for chk in nodata_checks {
        let (_, _, meta) = decode_full_blob(chk.blob, None).expect(chk.name);
        assert_eq!(meta, chk.expected, "nodata metadata mismatch for {}", chk.name);
    }
}

#[test]
fn lerc2_all_34_invalid_fixtures_match_rust_status() {
    // Three invalid-category fixtures succeed deterministically in Rust (safe saturation / unaligned
    // float read / zeroed stale tile buffer reuse).
    let (overflow_dst, _, _) = decode_full_blob(
        include_bytes!(
            "../../testdata/invalid/lerc2_v4_corrupt_float_overflow_int_b593835041.lerc"
        ),
        None,
    )
    .unwrap();
    assert_eq!(
        sha256_hex(&overflow_dst),
        "c66856d3622ef1af1acca8762554ca873b9ea946fc38967d2d42caba297dc8d7"
    );

    let (unaligned_dst, unaligned_mask, _) = decode_full_blob(
        include_bytes!("../../testdata/invalid/lerc2_v4_raw_unaligned_f32_b593835041.lerc"),
        None,
    )
    .unwrap();
    assert_eq!(
        sha256_hex(&unaligned_dst),
        "2d98aeb86bf2cf20fd60a9a2d5aa7f223422e2716d0d3edb47f643b95988cec9"
    );
    assert_eq!(
        sha256_hex(&unaligned_mask),
        "23e3afc91aba47e85a7f049b4a198554937d895760d796400f9182f859207c48"
    );

    // Dirty `Lerc2Decoder::tile_buf` first with a real quantized tile decode, then decode
    // `lerc2_v4_numbits0_reuse_stale_buf.lerc` on the same decoder to verify zeroing of stale data.
    let mut decoder = Lerc2Decoder::new();
    let mut warmup_dst = vec![0u8; 3 * 3 * 4];
    decoder
        .decode_band_bytes(
            &mut ByteReader::new(include_bytes!(
                "../../testdata/valid/lerc2_v6_uint_lossy_3x3.lerc"
            )),
            DataType::UInt,
            &mut warmup_dst,
            None,
        )
        .unwrap();
    let stale_blob =
        include_bytes!("../../testdata/invalid/lerc2_v4_numbits0_reuse_stale_buf.lerc");
    let mut stale_dst = vec![0xFF_u8; 16 * 4];
    decoder
        .decode_band_bytes(&mut ByteReader::new(stale_blob), DataType::Int, &mut stale_dst, None)
        .unwrap();
    assert_eq!(
        sha256_hex(&stale_dst),
        "5884bf3802fed4f4c3f09ac92338d0e48aa06e2aeb3832aaf4727f63d086b2d7"
    );

    // Remaining 27 non-FPL invalid + 4 FPL invalid fixtures must fail cleanly.
    let failing_blobs: [(&str, &[u8]); 31] = [
        (
            "lerc2_v0_rejected_on_decode",
            include_bytes!("../../testdata/invalid/lerc2_v0_rejected_on_decode.lerc"),
        ),
        (
            "lerc2_v3_disallowed_iem_2",
            include_bytes!("../../testdata/invalid/lerc2_v3_disallowed_iem_2.lerc"),
        ),
        (
            "lerc2_v5_diff_enc_depth0",
            include_bytes!("../../testdata/invalid/lerc2_v5_diff_enc_depth0.lerc"),
        ),
        (
            "lerc2_v6_bad_checksum",
            include_bytes!("../../testdata/invalid/lerc2_v6_bad_checksum.lerc"),
        ),
        (
            "lerc2_v6_band2_dim_mismatch",
            include_bytes!("../../testdata/invalid/lerc2_v6_band2_dim_mismatch.lerc"),
        ),
        (
            "lerc2_v6_band2_truncated",
            include_bytes!("../../testdata/invalid/lerc2_v6_band2_truncated.lerc"),
        ),
        (
            "lerc2_v6_blobsize_mismatch_large",
            include_bytes!("../../testdata/invalid/lerc2_v6_blobsize_mismatch_large.lerc"),
        ),
        (
            "lerc2_v6_blobsize_smaller_than_header",
            include_bytes!("../../testdata/invalid/lerc2_v6_blobsize_smaller_than_header.lerc"),
        ),
        (
            "lerc2_v6_corrupt_bitstuffer_bits67_3",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_bitstuffer_bits67_3.lerc"),
        ),
        (
            "lerc2_v6_corrupt_bitstuffer_dolut_numbits_0",
            include_bytes!(
                "../../testdata/invalid/lerc2_v6_corrupt_bitstuffer_dolut_numbits_0.lerc"
            ),
        ),
        (
            "lerc2_v6_corrupt_huffman_bad_version",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_huffman_bad_version.lerc"),
        ),
        (
            "lerc2_v6_corrupt_huffman_code_table",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_huffman_code_table.lerc"),
        ),
        (
            "lerc2_v6_corrupt_lut_out_of_range",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_lut_out_of_range.lerc"),
        ),
        (
            "lerc2_v6_corrupt_rle_mask_overflow",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_rle_mask_overflow.lerc"),
        ),
        (
            "lerc2_v6_corrupt_rle_mask_truncated",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_rle_mask_truncated.lerc"),
        ),
        (
            "lerc2_v6_corrupt_rle_mask_zero_cnt",
            include_bytes!("../../testdata/invalid/lerc2_v6_corrupt_rle_mask_zero_cnt.lerc"),
        ),
        (
            "lerc2_v6_dims_exceed_2gb",
            include_bytes!("../../testdata/invalid/lerc2_v6_dims_exceed_2gb.lerc"),
        ),
        (
            "lerc2_v6_fpl_bad_huff_byte4_b593834646",
            include_bytes!("../../testdata/invalid/lerc2_v6_fpl_bad_huff_byte4_b593834646.lerc"),
        ),
        (
            "lerc2_v6_fpl_invalid_predictor_3",
            include_bytes!("../../testdata/invalid/lerc2_v6_fpl_invalid_predictor_3.lerc"),
        ),
        (
            "lerc2_v6_fpl_packbits_oob_b593834646",
            include_bytes!("../../testdata/invalid/lerc2_v6_fpl_packbits_oob_b593834646.lerc"),
        ),
        (
            "lerc2_v6_fpl_plane_error_leak_b593834663",
            include_bytes!("../../testdata/invalid/lerc2_v6_fpl_plane_error_leak_b593834663.lerc"),
        ),
        (
            "lerc2_v6_invalid_datatype_8",
            include_bytes!("../../testdata/invalid/lerc2_v6_invalid_datatype_8.lerc"),
        ),
        (
            "lerc2_v6_invalid_iem_4",
            include_bytes!("../../testdata/invalid/lerc2_v6_invalid_iem_4.lerc"),
        ),
        (
            "lerc2_v6_invalid_version_7",
            include_bytes!("../../testdata/invalid/lerc2_v6_invalid_version_7.lerc"),
        ),
        (
            "lerc2_v6_microblock_0",
            include_bytes!("../../testdata/invalid/lerc2_v6_microblock_0.lerc"),
        ),
        (
            "lerc2_v6_microblock_33",
            include_bytes!("../../testdata/invalid/lerc2_v6_microblock_33.lerc"),
        ),
        (
            "lerc2_v6_negative_dims",
            include_bytes!("../../testdata/invalid/lerc2_v6_negative_dims.lerc"),
        ),
        (
            "lerc2_v6_nvalid_exceeds_npix",
            include_bytes!("../../testdata/invalid/lerc2_v6_nvalid_exceeds_npix.lerc"),
        ),
        (
            "lerc2_v6_truncated_mid_tile",
            include_bytes!("../../testdata/invalid/lerc2_v6_truncated_mid_tile.lerc"),
        ),
        ("lerc2_v6_zero_dims", include_bytes!("../../testdata/invalid/lerc2_v6_zero_dims.lerc")),
        (
            "truncated_lerc2_header_20b",
            include_bytes!("../../testdata/invalid/truncated_lerc2_header_20b.lerc"),
        ),
    ];

    for (name, blob) in failing_blobs {
        let mut dec = Lerc2Decoder::new();
        let res = if let Ok(info) = get_blob_info(blob, None) {
            decode_full_blob(blob, Some(info.dt)).map(|_| ())
        } else if let Ok((hdr, _)) = peek_header_info(blob) {
            let mut offset = 0usize;
            let band_len = (hdr.n_cols as usize)
                .checked_mul(hdr.n_rows as usize)
                .and_then(|p| p.checked_mul(hdr.n_depth as usize))
                .and_then(|v| v.checked_mul(hdr.dt.size_bytes()))
                .unwrap_or(0);
            let mut dst = vec![0u8; band_len];
            let mut band_res = Ok(());
            while offset < blob.len() {
                match dec.decode_band_bytes(
                    &mut ByteReader::new(&blob[offset..]),
                    hdr.dt,
                    &mut dst,
                    None,
                ) {
                    Ok(h) => offset += h.blob_size as usize,
                    Err(e) => {
                        band_res = Err(e);
                        break;
                    }
                }
            }
            band_res
        } else {
            let mut dummy = [0u8; 64];
            dec.decode_band_bytes(&mut ByteReader::new(blob), DataType::UChar, &mut dummy, None)
                .map(|_| ())
        };
        assert_eq!(res, Err(ErrCode::Failed), "expected failure for {name}");
    }
}

#[test]
fn lerc2_decoder_error_and_edge_branches() {
    let uint_blob = include_bytes!("../../testdata/valid/lerc2_v6_uint_lossy_3x3.lerc");
    let mut dec = Lerc2Decoder::new();
    let mut dst = vec![0u8; 9];
    assert_eq!(
        dec.decode_band_bytes(&mut ByteReader::new(uint_blob), DataType::UChar, &mut dst, None),
        Err(ErrCode::WrongParam)
    );
    let mut bad_len_dst = vec![0u8; 8];
    assert_eq!(
        dec.decode_band_bytes(
            &mut ByteReader::new(uint_blob),
            DataType::UInt,
            &mut bad_len_dst,
            None
        ),
        Err(ErrCode::Failed)
    );

    // Build synthetic v5 blob to exercise i_depth == 0 diff_enc, mode_byte > 2 on v5, and
    // per-depth z_min == z_max const blocks + remap_no_data edge checks.
    fn make_v5(dt: DataType, dims: [i32; 3], bounds: [f64; 3], tail: &[u8]) -> Vec<u8> {
        let [n_cols, n_rows, n_depth] = dims;
        let [max_z_error, z_min, z_max] = bounds;
        let mut b = Vec::new();
        b.extend_from_slice(LERC2_MAGIC);
        let total = 66 + tail.len() as i32;
        for v in [5_i32, 0, n_rows, n_cols, n_depth, n_rows * n_cols, 8, total, dt as i32] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        for v in [max_z_error, z_min, z_max] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend_from_slice(tail);
        let sum = compute_checksum_fletcher32(&b[14..]);
        b[10..14].copy_from_slice(&sum.to_le_bytes());
        b
    }

    // Truncated oneSweep payload fails cleanly (past zMin/zMax ranges).
    let mut os_tail = vec![0u8; 4]; // mask len = 0
    os_tail.extend_from_slice(&1_i32.to_le_bytes()); // zMin = 1
    os_tail.extend_from_slice(&2_i32.to_le_bytes()); // zMax = 2
    os_tail.push(1); // readDataOneSweep = 1
    os_tail.push(99); // truncated raw pixels
    let os_blob = make_v5(DataType::Int, [2, 1, 1], [0.5, 1.0, 2.0], &os_tail);
    let mut os_dst = vec![0u8; 8];
    assert_eq!(
        dec.decode_band_bytes(&mut ByteReader::new(&os_blob), DataType::Int, &mut os_dst, None),
        Err(ErrCode::Failed)
    );

    // mode_byte > 2 on v5 fails.
    let mut mode3_tail = vec![0, 0, 0, 0, 1, 2, 0, 3]; // mask=0, zmin=1, zmax=2, oneSweep=0, mode=3
    mode3_tail.push(0);
    let m3_blob = make_v5(DataType::UChar, [2, 1, 1], [0.5, 1.0, 2.0], &mode3_tail);
    let mut m3_dst = vec![0u8; 2];
    assert_eq!(
        dec.decode_band_bytes(&mut ByteReader::new(&m3_blob), DataType::UChar, &mut m3_dst, None),
        Err(ErrCode::Failed)
    );

    // Partial-valid const image (n_depth == 1) leaves masked pixels 0.
    let partial_mask_rle = crate::rle::compress(&[0x80]).unwrap();
    let mut partial_const_tail = Vec::new();
    partial_const_tail.extend_from_slice(&(partial_mask_rle.len() as i32).to_le_bytes());
    partial_const_tail.extend_from_slice(&partial_mask_rle); // valid pixel 0, invalid pixel 1
    let mut pc_blob = Vec::new();
    pc_blob.extend_from_slice(LERC2_MAGIC);
    let pc_total = 66 + partial_const_tail.len() as i32;
    for v in [5_i32, 0, 1, 2, 1, 1, 8, pc_total, DataType::UChar as i32] {
        pc_blob.extend_from_slice(&v.to_le_bytes());
    }
    for v in [0.5_f64, 42.0, 42.0] {
        pc_blob.extend_from_slice(&v.to_le_bytes());
    }
    pc_blob.extend_from_slice(&partial_const_tail);
    let sum = compute_checksum_fletcher32(&pc_blob[14..]);
    pc_blob[10..14].copy_from_slice(&sum.to_le_bytes());
    let mut pc_dst = vec![0xFF_u8; 2];
    dec.decode_band_bytes(&mut ByteReader::new(&pc_blob), DataType::UChar, &mut pc_dst, None)
        .unwrap();
    assert_eq!(pc_dst, [42, 0]);

    // Multi-depth const via global z_min == z_max and via per-depth z_min_vec == z_max_vec.
    let d2_const_tail = [0_u8; 4]; // mask=0
    let d2_const_blob = make_v5(DataType::UChar, [2, 1, 2], [0.5, 7.0, 7.0], &d2_const_tail);
    let mut d2_const_dst = vec![0u8; 4];
    dec.decode_band_bytes(
        &mut ByteReader::new(&d2_const_blob),
        DataType::UChar,
        &mut d2_const_dst,
        None,
    )
    .unwrap();
    assert_eq!(d2_const_dst, [7, 7, 7, 7]);

    let mut d2_per_depth_tail = vec![0_u8; 4];
    d2_per_depth_tail.extend_from_slice(&[2, 9, 2, 9]); // zMin=[2, 9], zMax=[2, 9]
    let d2_pd_blob = make_v5(DataType::UChar, [1, 1, 2], [0.5, 2.0, 9.0], &d2_per_depth_tail);
    let mut d2_pd_dst = vec![0u8; 2];
    dec.decode_band_bytes(&mut ByteReader::new(&d2_pd_blob), DataType::UChar, &mut d2_pd_dst, None)
        .unwrap();
    assert_eq!(d2_pd_dst, [2, 9]);

    // Tiling edge cases: bad compr_flag nibble, mode==2 (zero / diff), mode==0 + b_diff_enc error,
    // mode==3 const non-diff, and f32/f64 b_diff_enc.
    let bad_nibble_tail = [0, 0, 0, 0, 1, 2, 0, 0, 0x08]; // mode=Tiling, compr_flag=0x08 != j0==0
    let bad_nibble_blob = make_v5(DataType::UChar, [1, 1, 1], [0.5, 1.0, 2.0], &bad_nibble_tail);
    assert_eq!(
        dec.decode_band_bytes(
            &mut ByteReader::new(&bad_nibble_blob),
            DataType::UChar,
            &mut [0; 1],
            None
        ),
        Err(ErrCode::Failed)
    );

    // 1x1 depth=2: depth 0 mode==3 (non-diff const=5), depth 1 mode==2 with b_diff_enc (copies 5).
    let mut tiles_tail = vec![0, 0, 0, 0]; // mask=0
    tiles_tail.extend_from_slice(&[5, 5, 10, 10]); // zMin=[5,5], zMax=[10,10]
    tiles_tail.push(0); // oneSweep=0
    tiles_tail.push(0); // ImageEncodeMode::Tiling (required for v2+ UChar maxZError==0.5)
    tiles_tail.push(3); // depth 0: bits67=0, diff=0, mode=3 (const=offset)
    tiles_tail.push(5); // offset = 5 (UChar)
    tiles_tail.push(6); // depth 1: diff=1 (bit 2), mode=2 (0-diff -> copy prev depth)
    let tiles_blob = make_v5(DataType::UChar, [1, 1, 2], [0.5, 5.0, 10.0], &tiles_tail);
    let mut tiles_dst = vec![0u8; 2];
    dec.decode_band_bytes(&mut ByteReader::new(&tiles_blob), DataType::UChar, &mut tiles_dst, None)
        .unwrap();
    assert_eq!(tiles_dst, [5, 5]);

    // 1x1 depth=2 for f32 and f64: depth 0 mode==3 const, depth 1 mode==3 b_diff_enc (`to_f64`).
    let mut f32_tail = vec![0, 0, 0, 0];
    for v in [1.5_f32, 0.0, 4.0, 4.0] {
        f32_tail.extend_from_slice(&v.to_le_bytes());
    }
    f32_tail.push(0); // oneSweep=0
    f32_tail.push(3); // depth 0 const float = 1.5
    f32_tail.extend_from_slice(&1.5_f32.to_le_bytes());
    f32_tail.push(7); // depth 1: diff=1, mode=3 (offset 2.0 + prev 1.5 = 3.5 -> reads f32::to_f64)
    f32_tail.extend_from_slice(&2.0_f32.to_le_bytes());
    let f32_blob = make_v5(DataType::Float, [1, 1, 2], [0.01, 0.0, 4.0], &f32_tail);
    let mut f32_dst = vec![0u8; 8];
    dec.decode_band_bytes(&mut ByteReader::new(&f32_blob), DataType::Float, &mut f32_dst, None)
        .unwrap();
    assert_eq!(&f32_dst[..4], &1.5_f32.to_le_bytes());
    assert_eq!(&f32_dst[4..8], &3.5_f32.to_le_bytes());

    let mut f64_tail = vec![0, 0, 0, 0];
    for v in [1.5_f64, 0.0, 4.0, 4.0] {
        f64_tail.extend_from_slice(&v.to_le_bytes());
    }
    f64_tail.push(0);
    f64_tail.push(3);
    f64_tail.extend_from_slice(&1.5_f64.to_le_bytes());
    f64_tail.push(7); // depth 1: diff=1, mode=3 -> reads f64::to_f64
    f64_tail.extend_from_slice(&2.0_f64.to_le_bytes());
    let f64_blob = make_v5(DataType::Double, [1, 1, 2], [0.01, 0.0, 4.0], &f64_tail);
    let mut f64_dst = vec![0u8; 16];
    dec.decode_band_bytes(&mut ByteReader::new(&f64_blob), DataType::Double, &mut f64_dst, None)
        .unwrap();
    assert_eq!(&f64_dst[..8], &1.5_f64.to_le_bytes());

    // v6 UChar with mode_byte=3 (`DeltaDeltaHuffman` when `!try_huffman_flt()`) must fail cleanly.
    let mut bad_iem3 =
        include_bytes!("../../testdata/valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc").to_vec();
    bad_iem3[97] = ImageEncodeMode::DeltaDeltaHuffman as u8;
    let sum3 = compute_checksum_fletcher32(&bad_iem3[14..]);
    bad_iem3[10..14].copy_from_slice(&sum3.to_le_bytes());
    let mut iem3_dst = vec![0u8; 256];
    assert_eq!(
        dec.decode_band_bytes(
            &mut ByteReader::new(&bad_iem3),
            DataType::UChar,
            &mut iem3_dst,
            None
        ),
        Err(ErrCode::Failed)
    );
    assert_eq!(&f64_dst[8..16], &3.5_f64.to_le_bytes());

    // Depth 1 mode==0 with b_diff_enc=1 fails (`flag = 0x04`).
    let m0_diff_tail = [0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 2, 4]; // depth0 mode=2 (0), depth1 mode=0 diff=1
    let m0_diff_blob = make_v5(DataType::UChar, [1, 1, 2], [0.5, 1.0, 2.0], &m0_diff_tail);
    assert_eq!(
        dec.decode_band_bytes(
            &mut ByteReader::new(&m0_diff_blob),
            DataType::UChar,
            &mut [0; 2],
            None
        ),
        Err(ErrCode::Failed)
    );

    // Depth 0 mode==2 (all-zero tile without b_diff_enc).
    let m2_zero_tail = [0, 0, 0, 0, 1, 2, 0, 0, 2];
    let m2_zero_blob = make_v5(DataType::UChar, [1, 1, 1], [0.5, 1.0, 2.0], &m2_zero_tail);
    let mut m2_dst = [0xFF_u8; 1];
    dec.decode_band_bytes(&mut ByteReader::new(&m2_zero_blob), DataType::UChar, &mut m2_dst, None)
        .unwrap();
    assert_eq!(m2_dst, [0]);

    // v6 Float max_z_error=0.0 with mode_byte=1 (DeltaHuffman) hits non-8bit Huffman guard.
    let mut fh_body = vec![0_u8; 4];
    fh_body.extend_from_slice(&1.0_f32.to_le_bytes());
    fh_body.extend_from_slice(&2.0_f32.to_le_bytes());
    fh_body.push(0);
    fh_body.push(1);
    let mut fh2 = Vec::new();
    fh2.extend_from_slice(LERC2_MAGIC);
    for v in [6_i32, 0, 1, 1, 1, 1, 4, (90 + fh_body.len()) as i32, DataType::Float as i32, 0] {
        fh2.extend_from_slice(&v.to_le_bytes());
    }
    fh2.extend_from_slice(&[0; 4]);
    for v in [0.0_f64, 1.0, 2.0, 0.0, 0.0] {
        fh2.extend_from_slice(&v.to_le_bytes());
    }
    fh2.extend_from_slice(&fh_body);
    let fh_sum = compute_checksum_fletcher32(&fh2[14..]);
    fh2[10..14].copy_from_slice(&fh_sum.to_le_bytes());
    assert_eq!(
        dec.decode_band_bytes(&mut ByteReader::new(&fh2), DataType::Float, &mut [0; 4], None),
        Err(ErrCode::Failed)
    );

    // Partial-valid ImageEncodeMode::Huffman on v6 (masks out pixel 255).
    let huff_orig = include_bytes!("../../testdata/valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc");
    let mut raw_mask = [0xFF_u8; 32];
    raw_mask[31] = 0xFE;
    let mask_rle = crate::rle::compress(&raw_mask).unwrap();
    let mut rebuilt = huff_orig[..90].to_vec();
    rebuilt[26..30].copy_from_slice(&255_i32.to_le_bytes());
    let new_bsz = (90 + 4 + mask_rle.len() + (huff_orig.len() - 94)) as i32;
    rebuilt[34..38].copy_from_slice(&new_bsz.to_le_bytes());
    rebuilt.extend_from_slice(&(mask_rle.len() as i32).to_le_bytes());
    rebuilt.extend_from_slice(&mask_rle);
    rebuilt.extend_from_slice(&huff_orig[94..]);
    let hm_sum = compute_checksum_fletcher32(&rebuilt[14..]);
    rebuilt[10..14].copy_from_slice(&hm_sum.to_le_bytes());
    let mut hm_dst = vec![0u8; 256];
    dec.decode_band_bytes(&mut ByteReader::new(&rebuilt), DataType::UChar, &mut hm_dst, None)
        .unwrap();
    assert_eq!(hm_dst[255], 0);

    // remap_no_data_bytes validates dims/len, early-returns on equal non-NaN sentinels, preserves
    // invalid pixels, handles NaN/-0.0 edges, and remaps `5 -> 9` across all 8 DataTypes.
    let hdr_nodata = read_header(&mut ByteReader::new(include_bytes!(
        "../../testdata/valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc"
    )))
    .unwrap();
    assert_eq!(
        remap_no_data_bytes(&mut [0u8; 4], &BitMask::empty(), &hdr_nodata),
        Err(ErrCode::Failed)
    );
    let mut bad_dims_hdr = hdr_nodata;
    bad_dims_hdr.n_cols = -1;
    assert_eq!(
        remap_no_data_bytes(&mut [], &BitMask::empty(), &bad_dims_hdr),
        Err(ErrCode::Failed)
    );
    bad_dims_hdr.n_cols = 0;
    assert_eq!(
        remap_no_data_bytes(&mut [], &BitMask::empty(), &bad_dims_hdr),
        Err(ErrCode::Failed)
    );

    let mut same_nd_hdr = hdr_nodata;
    same_nd_hdr.no_data_val_orig = same_nd_hdr.no_data_val;
    let mut buf_nd = vec![0u8; 2 * 2 * 2 * 4];
    assert!(remap_no_data_bytes(&mut buf_nd, &BitMask::empty(), &same_nd_hdr).is_ok());

    let cases_5_to_9: [(DataType, Vec<u8>, Vec<u8>); 8] = [
        (DataType::Char, vec![5_i8 as u8, 2], vec![9_i8 as u8, 2]),
        (DataType::UChar, vec![5_u8, 2], vec![9_u8, 2]),
        (
            DataType::Short,
            [5_i16, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
            [9_i16, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
        ),
        (
            DataType::UShort,
            [5_u16, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
            [9_u16, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
        ),
        (
            DataType::Int,
            [5_i32, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
            [9_i32, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
        ),
        (
            DataType::UInt,
            [5_u32, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
            [9_u32, 2].iter().flat_map(|v| v.to_le_bytes()).collect(),
        ),
        (
            DataType::Float,
            [5.0_f32, 2.0].iter().flat_map(|v| v.to_le_bytes()).collect(),
            [9.0_f32, 2.0].iter().flat_map(|v| v.to_le_bytes()).collect(),
        ),
        (
            DataType::Double,
            [5.0_f64, 2.0].iter().flat_map(|v| v.to_le_bytes()).collect(),
            [9.0_f64, 2.0].iter().flat_map(|v| v.to_le_bytes()).collect(),
        ),
    ];
    for (dt, mut buf, exp) in cases_5_to_9 {
        let mut h = hdr_nodata;
        h.dt = dt;
        h.n_cols = 2;
        h.n_rows = 1;
        h.n_depth = 1;
        h.no_data_val = 5.0;
        h.no_data_val_orig = 9.0;
        remap_no_data_bytes(&mut buf, &BitMask::empty(), &h).unwrap();
        assert_eq!(buf, exp, "remap_no_data mismatch for {dt:?}");
    }

    // Masked invalid pixel stays untouched (pixel 1 is invalid even though value == 5).
    let mut masked_bm = BitMask::try_new_zeroed(2, 1).unwrap();
    masked_bm.set_valid(0);
    let mut masked_buf = [5_u8, 5];
    let mut h_mask = hdr_nodata;
    h_mask.dt = DataType::UChar;
    h_mask.n_cols = 2;
    h_mask.n_rows = 1;
    h_mask.n_depth = 1;
    h_mask.no_data_val = 5.0;
    h_mask.no_data_val_orig = 9.0;
    remap_no_data_bytes(&mut masked_buf, &masked_bm, &h_mask).unwrap();
    assert_eq!(masked_buf, [9, 5]);

    // NaN sentinels and `-0.0` vs `+0.0` equality in `remap_no_data_bytes`.
    let mut nan_orig_buf = 5.0_f64.to_le_bytes();
    let mut h_nan_orig = h_mask;
    h_nan_orig.dt = DataType::Double;
    h_nan_orig.n_cols = 1;
    h_nan_orig.no_data_val = 5.0;
    h_nan_orig.no_data_val_orig = f64::NAN;
    remap_no_data_bytes(&mut nan_orig_buf, &BitMask::empty(), &h_nan_orig).unwrap();
    assert!(f64::from_le_bytes(nan_orig_buf).is_nan());

    let neg_zero_bytes = (-0.0_f64).to_le_bytes();
    let mut neg_zero_buf = neg_zero_bytes;
    let mut h_neg_zero = h_nan_orig;
    h_neg_zero.no_data_val = -0.0;
    h_neg_zero.no_data_val_orig = f64::NAN;
    remap_no_data_bytes(&mut neg_zero_buf, &BitMask::empty(), &h_neg_zero).unwrap();
    assert!(f64::from_le_bytes(neg_zero_buf).is_nan());

    let mut both_nan_buf = f64::NAN.to_le_bytes();
    h_nan_orig.no_data_val = f64::NAN;
    remap_no_data_bytes(&mut both_nan_buf, &BitMask::empty(), &h_nan_orig).unwrap();
    assert!(f64::from_le_bytes(both_nan_buf).is_nan());

    // `Lerc2Decoder::reset` prevents leaking an earlier blob's shared mask across blobs.
    let mut leaky_dec = Lerc2Decoder::new();
    let masked_v3 = include_bytes!("../../testdata/valid/lerc2_v3_short_masked_3x2.lerc");
    let mut m3 = vec![0u8; 6 * 2];
    leaky_dec
        .decode_band_bytes(&mut ByteReader::new(masked_v3), DataType::Short, &mut m3, None)
        .unwrap();
    assert_eq!(leaky_dec.bit_mask().count_valid_bits(), 4);
    leaky_dec.reset();
    assert_eq!(leaky_dec.bit_mask().width(), 0);
    // Synthetic v3 3x2 partial valid (`num_valid=4`) with `num_bytes_mask == 0` starts all-invalid.
    let mut v3_band0_shared = Vec::new();
    v3_band0_shared.extend_from_slice(LERC2_MAGIC);
    for v in [3_i32, 0, 2, 3, 4, 4, 62 + 4 + 1, DataType::UChar as i32] {
        v3_band0_shared.extend_from_slice(&v.to_le_bytes());
    }
    for v in [0.5_f64, 1.0, 2.0] {
        v3_band0_shared.extend_from_slice(&v.to_le_bytes());
    }
    v3_band0_shared.extend_from_slice(&[0, 0, 0, 0, 1]); // mask=0, oneSweep=1 (0 valid -> reads 0)
    let v3s = compute_checksum_fletcher32(&v3_band0_shared[14..]);
    v3_band0_shared[10..14].copy_from_slice(&v3s.to_le_bytes());
    let mut zeroed_shared = [0xAA_u8; 6];
    leaky_dec
        .decode_band_bytes(
            &mut ByteReader::new(&v3_band0_shared),
            DataType::UChar,
            &mut zeroed_shared,
            None,
        )
        .unwrap();
    assert_eq!(zeroed_shared, [0; 6]);

    // Int `b_diff_enc` with `UChar` (`base_dt = DataType::Int` -> `bits67 = 2 -> Short` negative delta).
    let mut uc_diff_tail = vec![0, 0, 0, 0, 10, 0, 10, 10, 0, 0]; // mask=0, min=[10,0], max=[10,10], oneSweep=0, IEM=Tiling
    uc_diff_tail.push(3); // depth 0 const = 10
    uc_diff_tail.push(10);
    uc_diff_tail.push((2 << 6) | 4 | 3); // depth 1: bits67=2 (Int->Short i16!), diff=1, mode=3 (const offset)
    uc_diff_tail.extend_from_slice(&(-3_i16).to_le_bytes());
    let uc_diff_blob = make_v5(DataType::UChar, [1, 1, 2], [0.5, 0.0, 10.0], &uc_diff_tail);
    let mut uc_diff_dst = [0u8; 2];
    dec.decode_band_bytes(
        &mut ByteReader::new(&uc_diff_blob),
        DataType::UChar,
        &mut uc_diff_dst,
        None,
    )
    .unwrap();
    assert_eq!(uc_diff_dst, [10, 7]);

    // Partial-valid coverage checks: `n_depth>1` const, `mode==2`, `mode==3`, and `mode==1` shortfall/diff.
    let mask_1_of_2 = crate::rle::compress(&[0x80]).unwrap();
    let mut pd_mask_tail = Vec::new();
    pd_mask_tail.extend_from_slice(&(mask_1_of_2.len() as i32).to_le_bytes());
    pd_mask_tail.extend_from_slice(&mask_1_of_2);

    let mut d2_masked_const = Vec::new();
    d2_masked_const.extend_from_slice(LERC2_MAGIC);
    for v in [5_i32, 0, 1, 2, 2, 1, 4, (66 + pd_mask_tail.len()) as i32, DataType::UChar as i32] {
        d2_masked_const.extend_from_slice(&v.to_le_bytes());
    }
    for v in [0.5_f64, 9.0, 9.0] {
        d2_masked_const.extend_from_slice(&v.to_le_bytes());
    }
    d2_masked_const.extend_from_slice(&pd_mask_tail);
    let s1 = compute_checksum_fletcher32(&d2_masked_const[14..]);
    d2_masked_const[10..14].copy_from_slice(&s1.to_le_bytes());
    let mut d2_m_dst = [0xFF_u8; 4];
    dec.decode_band_bytes(
        &mut ByteReader::new(&d2_masked_const),
        DataType::UChar,
        &mut d2_m_dst,
        None,
    )
    .unwrap();
    assert_eq!(d2_m_dst, [9, 9, 0, 0]);

    // Masked tile mode==2 (zero) and mode==3 (const) skip invalid pixel 1 cleanly.
    let mut m23_tail = pd_mask_tail.clone();
    m23_tail.extend_from_slice(&[0, 5, 0, 5, 0, 0, 2, 3, 4]); // min=[0,5], max=[0,5]? wait max=[5,5] so not const!
    m23_tail[pd_mask_tail.len() + 2] = 6; // max=[6, 6]
    m23_tail[pd_mask_tail.len() + 3] = 6;
    let mut m23_blob = Vec::new();
    m23_blob.extend_from_slice(LERC2_MAGIC);
    for v in [5_i32, 0, 1, 2, 2, 1, 4, (66 + m23_tail.len()) as i32, DataType::UChar as i32] {
        m23_blob.extend_from_slice(&v.to_le_bytes());
    }
    for v in [0.5_f64, 0.0, 6.0] {
        m23_blob.extend_from_slice(&v.to_le_bytes());
    }
    m23_blob.extend_from_slice(&m23_tail);
    let s2 = compute_checksum_fletcher32(&m23_blob[14..]);
    m23_blob[10..14].copy_from_slice(&s2.to_le_bytes());
    let mut m23_dst = [0xFF_u8; 4];
    dec.decode_band_bytes(&mut ByteReader::new(&m23_blob), DataType::UChar, &mut m23_dst, None)
        .unwrap();
    assert_eq!(m23_dst, [0, 4, 0, 0]);

    // Partial-valid `mode == 1` (`BitStuffer2`) shortfall (only 1 code in tile when mask has 2 valid pixels).
    let mask_2_of_3 = crate::rle::compress(&[0xC0]).unwrap();
    let mut m1_short = Vec::new();
    m1_short.extend_from_slice(LERC2_MAGIC);
    let mut m1_tail = Vec::new();
    m1_tail.extend_from_slice(&(mask_2_of_3.len() as i32).to_le_bytes());
    m1_tail.extend_from_slice(&mask_2_of_3);
    m1_tail.extend_from_slice(&[0, 10, 0, 0, 1]); // min=0, max=10, oneSweep=0, IEM=Tiling, flag=mode 1 bits67=0
    m1_tail.push(0); // offset = 0
    m1_tail.push((2 << 6) | 1); // bitstuffer2 v5 header: n=1 byte (`bits67=2`), num_bits=1
    m1_tail.push(1); // num_elements = 1 (< 2 valid pixels!)
    m1_tail.push(0); // 1 packed tail byte
    for v in [5_i32, 0, 1, 3, 1, 2, 4, (66 + m1_tail.len()) as i32, DataType::UChar as i32] {
        m1_short.extend_from_slice(&v.to_le_bytes());
    }
    for v in [0.5_f64, 0.0, 10.0] {
        m1_short.extend_from_slice(&v.to_le_bytes());
    }
    m1_short.extend_from_slice(&m1_tail);
    let s3 = compute_checksum_fletcher32(&m1_short[14..]);
    m1_short[10..14].copy_from_slice(&s3.to_le_bytes());
    assert_eq!(
        dec.decode_band_bytes(&mut ByteReader::new(&m1_short), DataType::UChar, &mut [0; 3], None),
        Err(ErrCode::Failed)
    );
}

#[test]
fn lerc2_decode_throughput_sanity_check() {
    let blob = include_bytes!("../../testdata/valid/lerc2_v5_int_bitplane_drop_777_72x72.lerc");
    let info = get_blob_info(blob, None).unwrap();
    let mut dst = vec![0u8; (info.n_cols as usize) * (info.n_rows as usize) * info.dt.size_bytes()];
    let mut dec = Lerc2Decoder::new();

    for _ in 0..100 {
        let _ = dec.decode_band_bytes(&mut ByteReader::new(blob), info.dt, &mut dst, None).unwrap();
    }
    assert_eq!(
        sha256_hex(&dst),
        "b35259fd9da00108779dc3a20748a1dd412e6d1a7ade6f67d83228bcbf826c8c"
    );
}

#[test]
fn lerc2_z_max_below_type_min_saturates_not_wraps() {
    let mut tail = Vec::new();
    tail.extend_from_slice(&0_i32.to_le_bytes()); // mask_len = 0 (all valid)
    tail.extend_from_slice(&[0_u8, 10_u8]); // v5 per-depth [z_min, z_max] UChar
    tail.push(0); // write_data_one_sweep = 0
    tail.push(0); // image_encode_mode = Tiling
    tail.push(1); // tile header: bits67=0 (UChar offset), mode=1 (BitStufferSimple)
    tail.push(10); // offset = 10 (>= UChar::MIN)
    tail.push((2 << 6) | 1); // bitstuffer2 v5: 1-byte count, num_bits = 1
    tail.push(4); // num_elements = 4
    tail.push(0x05); // codes = [1, 0, 1, 0] -> 10 + code * 1 >= 10, clamped to z_max = -5 -> 0

    let mut blob = Vec::new();
    blob.extend_from_slice(LERC2_MAGIC);
    for v in [5_i32, 0, 2, 2, 1, 4, 8, (66 + tail.len()) as i32, DataType::UChar as i32] {
        blob.extend_from_slice(&v.to_le_bytes());
    }
    for v in [0.5_f64, -10.0, -5.0] {
        blob.extend_from_slice(&v.to_le_bytes());
    }
    blob.extend_from_slice(&tail);
    let csum = compute_checksum_fletcher32(&blob[14..]);
    blob[10..14].copy_from_slice(&csum.to_le_bytes());

    let mut dst = [0xAA_u8; 4];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&blob), DataType::UChar, &mut dst, None)
        .unwrap();
    assert_eq!(dst, [0, 0, 0, 0]);
}

#[test]
fn lerc2_decode_char_depth2_delta_huffman_and_float_scalar_helpers() {
    assert_eq!(<f32 as Lerc2Scalar>::from_i64_clamped(5), 5.0);
    assert_eq!(<f32 as Lerc2Scalar>::from_i64_trunc(-3), -3.0);
    assert_eq!(<f64 as Lerc2Scalar>::from_i64_clamped(5), 5.0);
    assert_eq!(<f64 as Lerc2Scalar>::from_i64_trunc(-3), -3.0);

    // Build a 64x64x2 Char raster covering all 256 byte values with narrow deltas (+1 mostly)
    // so v6 picks ImageEncodeMode::DeltaHuffman (mode byte = 2) on `n_depth == 2` (`all_valid`).
    let mut raw = Vec::with_capacity(64 * 64 * 2);
    for r in 0..64usize {
        for c in 0..64usize {
            let d0 = ((r * 3 + c) as u8).wrapping_add(if (r + c) % 17 == 0 { 20 } else { 0 });
            let d1 = ((r * 5 + c) as u8).wrapping_add(if (r + 2 * c) % 19 == 0 { 30 } else { 0 });
            raw.push(d0);
            raw.push(d1);
        }
    }
    let mut enc = crate::lerc2::encode::Lerc2Encoder::new();
    enc.set(2, 64, 64, None).unwrap();
    let needed = enc.compute_num_bytes_needed_to_write(&raw, DataType::Char, 0.5, true).unwrap();
    let mut blob = Vec::new();
    assert_eq!(enc.encode(&raw, DataType::Char, &mut blob).unwrap(), needed);
    // v6 header (90B) + mask_len=0 (4B) + per-depth z_min/z_max (4B) + one_sweep=0 (1B) + mode.
    assert_eq!(blob[99], crate::lerc2::header::ImageEncodeMode::DeltaHuffman as u8);

    let mut dec = vec![0u8; raw.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&blob), DataType::Char, &mut dec, None)
        .unwrap();
    assert_eq!(dec, raw);
}
