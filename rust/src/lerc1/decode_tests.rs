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

use core::mem::MaybeUninit;

use super::*;
use crate::lerc1::cntz_image::{LERC1_MAGIC, LERC1_TYPE_CNTZ, LERC1_VERSION};
use crate::limits::{floor_f64, try_push_i32_le};
use crate::test_util::sha256_hex;

struct Lerc1Golden<'a> {
    blob: &'a [u8],
    width: i32,
    height: i32,
    n_bands: i32,
    num_valid_pixel: i32,
    blob_size: usize,
    n_masks: i32,
    z_min: f64,
    z_max: f64,
    max_z_error: f64,
    decode_dt: DataType,
    exp_data_sha: &'a str,
    exp_double_sha: &'a str,
    exp_mask_sha: Option<&'a str>,
    check_preserve_invalid: bool,
}

fn check_valid_lerc1_fixture(g: &Lerc1Golden<'_>) {
    let info = get_blob_info(g.blob, None).unwrap();
    assert_eq!(info.width, g.width);
    assert_eq!(info.height, g.height);
    assert_eq!(info.n_bands, g.n_bands);
    assert_eq!(info.num_valid_pixel, g.num_valid_pixel);
    assert_eq!(info.blob_size, g.blob_size);
    assert_eq!(info.n_masks, g.n_masks);
    assert_eq!(info.z_min, g.z_min);
    assert_eq!(info.z_max, g.z_max);
    assert_eq!(info.max_z_error, g.max_z_error);

    let n_pix = (info.width as usize) * (info.height as usize);
    let n_bands = info.n_bands as usize;
    let n_masks = info.n_masks;

    let mut out = vec![0xA5u8; n_pix * n_bands * g.decode_dt.size_bytes()];
    let mut mask = vec![0xAAu8; n_pix * (n_masks as usize)];
    let mask_opt = if n_masks > 0 { Some(mask.as_mut_slice()) } else { None };
    decode_bands(
        g.blob,
        info.width,
        info.height,
        info.n_bands,
        n_masks,
        g.decode_dt,
        &mut out,
        mask_opt,
    )
    .unwrap();

    if let Some(exp_m) = g.exp_mask_sha {
        assert_eq!(sha256_hex(&mask), exp_m);
        if g.check_preserve_invalid {
            let elem_bytes = g.decode_dt.size_bytes();
            for band in 0..n_bands {
                let mb = if n_masks > 1 { band } else { 0 };
                for pix in 0..n_pix {
                    if mask[mb * n_pix + pix] == 0 {
                        let off = (band * n_pix + pix) * elem_bytes;
                        assert!(out[off..off + elem_bytes].iter().all(|&b| b == 0xA5));
                    }
                }
            }
        }
    }
    assert_eq!(sha256_hex(&out), g.exp_data_sha);

    let mut dbl_bytes = Vec::with_capacity(n_pix * n_bands * 8);
    for _ in 0..n_pix * n_bands {
        dbl_bytes.extend_from_slice(&(-777.25_f64).to_le_bytes());
    }
    let mut dbl_mask = vec![0xAAu8; n_pix * (n_masks as usize)];
    let dbl_mask_opt = if n_masks > 0 { Some(dbl_mask.as_mut_slice()) } else { None };
    decode_bands(
        g.blob,
        info.width,
        info.height,
        info.n_bands,
        n_masks,
        DataType::Double,
        &mut dbl_bytes,
        dbl_mask_opt,
    )
    .unwrap();

    let mut valid_only_dbl = Vec::new();
    for band in 0..n_bands {
        let mb = if n_masks > 1 { band } else { 0 };
        for pix in 0..n_pix {
            let off = (band * n_pix + pix) * 8;
            if g.check_preserve_invalid && n_masks > 0 {
                if dbl_mask[mb * n_pix + pix] != 0 {
                    valid_only_dbl.extend_from_slice(&dbl_bytes[off..off + 8]);
                } else {
                    assert_eq!(&dbl_bytes[off..off + 8], &(-777.25_f64).to_le_bytes());
                }
            } else {
                valid_only_dbl.extend_from_slice(&dbl_bytes[off..off + 8]);
            }
        }
    }
    assert_eq!(sha256_hex(&valid_only_dbl), g.exp_double_sha);
}

#[test]
fn lerc1_valid_golden_fixtures_match_cpp_manifest() {
    let goldens = [
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_2byte_count_16x17.lerc"),
            width: 16,
            height: 17,
            n_bands: 1,
            num_valid_pixel: 272,
            blob_size: 343,
            n_masks: 0,
            z_min: 5.0,
            z_max: 260.0,
            max_z_error: 0.5,
            decode_dt: DataType::Float,
            exp_data_sha: "7ea2bc8ec893671aac49f232adc109a1dfee736e776ff9cc46180323efa8dae4",
            exp_double_sha: "dc6888b06edd082cef6afa0120a3f31150d375d3b041c25773a01f840ca5500d",
            exp_mask_sha: None,
            check_preserve_invalid: false,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_4byte_count_4x4.lerc"),
            width: 4,
            height: 4,
            n_bands: 1,
            num_valid_pixel: 16,
            blob_size: 77,
            n_masks: 0,
            z_min: 12.0,
            z_max: 12.0,
            max_z_error: 0.5,
            decode_dt: DataType::Float,
            exp_data_sha: "eb3fc244aa7601d93346a50d34a2d8b780af207991de6df9c9639c9149a20596",
            exp_double_sha: "fcb5a61abb8359a6bb6b9f43ea092ff621888a993d8e8bde51ba77d4d4244464",
            exp_mask_sha: None,
            check_preserve_invalid: false,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_all_invalid_2x2.lerc"),
            width: 2,
            height: 2,
            n_bands: 1,
            num_valid_pixel: 0,
            blob_size: 67,
            n_masks: 1,
            z_min: f64::from(f32::MAX),
            z_max: f64::from(-f32::MAX),
            max_z_error: 0.25,
            decode_dt: DataType::Float,
            exp_data_sha: "57f52e8a0c54a7f08350c602fa6852ff59e4e246fbe38aa369bdd7b7e89e013f",
            exp_double_sha: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            exp_mask_sha: Some("df3f619804a92fdb4057192dc43dd748ea778adc52bc498ce80524c014b81119"),
            check_preserve_invalid: true,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_straddle_9bit_4x4.lerc"),
            width: 4,
            height: 4,
            n_bands: 1,
            num_valid_pixel: 16,
            blob_size: 88,
            n_masks: 0,
            z_min: 10.0,
            z_max: 310.0,
            max_z_error: 0.5,
            decode_dt: DataType::Float,
            exp_data_sha: "4c24a195865aeaed9d6983aa34be72964bc22204f684dcecde2ed4bfa9af8318",
            exp_double_sha: "bf7f1aa848f552ee1597d2ed42331a4ae7cac5876ba792b972218efcfbfe7495",
            exp_mask_sha: None,
            check_preserve_invalid: false,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_tiled_bitstuffed_cnt_2x2.lerc"),
            width: 2,
            height: 2,
            n_bands: 1,
            num_valid_pixel: 3,
            blob_size: 84,
            n_masks: 1,
            z_min: 4.5,
            z_max: 9.0,
            max_z_error: 0.5,
            decode_dt: DataType::Float,
            exp_data_sha: "98f38e08ea4a39e3a0da89dd96631552fef9f471ff492a0ad03fd02378c1d057",
            exp_double_sha: "30972cd4a53fa13fdd862dfe336ffe49c89cf739cfba7f20fe300cbe220d4470",
            exp_mask_sha: Some("52a5c4a10657220cac05c63adfa923c7771c55d868a58ee360eb3d1511985c3e"),
            check_preserve_invalid: true,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_tiled_cnt_modes_4x4.lerc"),
            width: 4,
            height: 4,
            n_bands: 1,
            num_valid_pixel: 6,
            blob_size: 102,
            n_masks: 1,
            z_min: 10.5,
            z_max: 30.0,
            max_z_error: 0.5,
            decode_dt: DataType::Float,
            exp_data_sha: "144f64453c2c62487aed14e46e840a473438faa8af590a9cd5a46197e141bcb3",
            exp_double_sha: "34677461a2d51505686485aafbada837d7a9934e8a4fd7735d6743381f306b91",
            exp_mask_sha: Some("1907665b874d6d8f7872fd863b7cae00b6be4d65d3984d8e5b71d02459a44a76"),
            check_preserve_invalid: true,
        },
        Lerc1Golden {
            blob: include_bytes!(
                "../../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc"
            ),
            width: 4,
            height: 4,
            n_bands: 2,
            num_valid_pixel: 15,
            blob_size: 167,
            n_masks: 1,
            z_min: f64::from(-4.7_f32),
            z_max: 50.0,
            max_z_error: 0.25,
            decode_dt: DataType::Int,
            exp_data_sha: "662bd03da56e8c9771139158a7c3a67d3295a5cd9efae1d7a52d070d492cf075",
            exp_double_sha: "fa6e0f0dfd4c02e800541903ad9b5c4091197bc1d8c074357659b883e6d2241e",
            exp_mask_sha: Some("4825572dbb45d2b8905beca985d8e2a5bebfec095121ed0fae2b9a93fc0a3579"),
            check_preserve_invalid: true,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_unsigned_offset_u8_2x2.lerc"),
            width: 2,
            height: 2,
            n_bands: 1,
            num_valid_pixel: 4,
            blob_size: 72,
            n_masks: 0,
            z_min: 200.0,
            z_max: 203.0,
            max_z_error: 0.25,
            decode_dt: DataType::Float,
            exp_data_sha: "d8b5eb896324a5648fc8fd484239576a16ab371577729dd15543d92442e67fca",
            exp_double_sha: "8a385e200241f9a02701ed7f6e8d82617fda50cad9d59eca25bad08ec3024787",
            exp_mask_sha: None,
            check_preserve_invalid: false,
        },
        Lerc1Golden {
            blob: include_bytes!("../../testdata/valid/lerc1_v0_untiled_const_cnt_raw_f32.lerc"),
            width: 2,
            height: 2,
            n_bands: 1,
            num_valid_pixel: 4,
            blob_size: 83,
            n_masks: 0,
            z_min: 10.0,
            z_max: 13.0,
            max_z_error: 0.25,
            decode_dt: DataType::Float,
            exp_data_sha: "09d9aab42396c2df9877e2aeaf7ca781e78eb50a51acac03cb150cf9974d61ba",
            exp_double_sha: "f5e6c659320f39c00ec535c5daa2aad5dc0e423674d8c6322e4e43a5dd3d72d9",
            exp_mask_sha: None,
            check_preserve_invalid: false,
        },
    ];
    for g in &goldens {
        check_valid_lerc1_fixture(g);
    }
}

#[test]
fn lerc1_invalid_and_b593834411_divergence_fixtures() {
    let invalid_blobs: [(&[u8], i32, i32); 10] = [
        (include_bytes!("../../testdata/invalid/lerc1_v0_bad_compr_flag_5.lerc"), 2, 2),
        (include_bytes!("../../testdata/invalid/lerc1_v0_bad_type_7.lerc"), 2, 2),
        (include_bytes!("../../testdata/invalid/lerc1_v0_bad_version_12.lerc"), 2, 2),
        (
            include_bytes!("../../testdata/invalid/lerc1_v0_corrupt_bitstuffer_numbits_32.lerc"),
            2,
            2,
        ),
        (include_bytes!("../../testdata/invalid/lerc1_v0_dims_over_40000.lerc"), 2, 40001),
        (
            include_bytes!("../../testdata/invalid/lerc1_v0_dims_over_intmax_cntz.lerc"),
            20000,
            20000,
        ),
        (include_bytes!("../../testdata/invalid/lerc1_v0_max_z_error_huge.lerc"), 2, 2),
        (include_bytes!("../../testdata/invalid/lerc1_v0_truncated_cnt_part.lerc"), 2, 2),
        (include_bytes!("../../testdata/invalid/lerc1_v0_truncated_z_part.lerc"), 2, 2),
        (include_bytes!("../../testdata/invalid/lerc1_v0_zero_elem_ztile_b593834147.lerc"), 2, 2),
    ];
    for (blob, w, h) in invalid_blobs {
        assert_eq!(get_blob_info(blob, None), Err(ErrCode::Failed));
        let mut dummy = [0u8; 64];
        assert_eq!(
            decode_bands(blob, w.min(2), h.min(2), 1, 0, DataType::Float, &mut dummy, None),
            Err(ErrCode::Failed)
        );
    }

    // Divergence fixture: tile 1 cleanly zeroes elements -> decoded `[3.5, 4.0, 2.0, 2.0]`.
    let div_blob = include_bytes!("../../testdata/invalid/lerc1_v0_numbits0_reuse_b593834411.lerc");
    let info = get_blob_info(div_blob, None).unwrap();
    assert_eq!(
        (info.width, info.height, info.z_min, info.z_max, info.max_z_error),
        (4, 1, 2.0, 4.0, 0.25)
    );
    let mut out = vec![0u8; 16];
    decode_bands(div_blob, 4, 1, 1, 0, DataType::Float, &mut out, None).unwrap();
    let decoded_f32: Vec<f32> =
        out.as_chunks::<4>().0.iter().map(|&c| f32::from_le_bytes(c)).collect();
    assert_eq!(decoded_f32, [3.5_f32, 4.0, 2.0, 2.0]);
}

#[test]
fn lerc1_integer_conversions_rounding_and_saturation_values() {
    let inputs = [
        -1.5_f32,
        -0.5001,
        -0.5,
        0.5_f32.next_down(),
        0.5,
        2.5,
        300.0,
        -1.0,
        f32::NAN,
        f32::INFINITY,
        f32::NEG_INFINITY,
        3.0e9,
    ];
    let n = inputs.len();

    // Build a 12x1 single-band untiled LERC1 blob with raw float Z values (plus 1 invalid sentinel
    // test in `convert_band`).
    let mut blob = Vec::new();
    blob.extend_from_slice(LERC1_MAGIC);
    try_push_i32_le(&mut blob, LERC1_VERSION).unwrap();
    try_push_i32_le(&mut blob, LERC1_TYPE_CNTZ).unwrap();
    try_push_i32_le(&mut blob, 1).unwrap();
    try_push_i32_le(&mut blob, n as i32).unwrap();
    blob.extend_from_slice(&0.5_f64.to_le_bytes());
    for w in [0i32, 0, 0] {
        try_push_i32_le(&mut blob, w).unwrap();
    }
    blob.extend_from_slice(&1.0_f32.to_le_bytes());
    try_push_i32_le(&mut blob, 1).unwrap();
    try_push_i32_le(&mut blob, 1).unwrap();
    try_push_i32_le(&mut blob, (1 + 4 * n) as i32).unwrap();
    blob.extend_from_slice(&3.0e9_f32.to_le_bytes());
    blob.push(0); // comprFlag = 0 (raw f32)
    for &z in &inputs {
        blob.extend_from_slice(&z.to_le_bytes());
    }

    let expected_f64: Vec<f64> = inputs.iter().map(|&z| floor_f64(f64::from(z) + 0.5)).collect();

    let mut out_char = vec![0u8; n];
    decode_bands(&blob, n as i32, 1, 1, 0, DataType::Char, &mut out_char, None).unwrap();
    let got_i8: Vec<i8> = out_char.iter().map(|&b| b as i8).collect();
    let exp_i8: Vec<i8> = expected_f64.iter().map(|&v| v as i8).collect();
    assert_eq!(got_i8, exp_i8);
    assert_eq!(got_i8, [-1, -1, 0, 0, 1, 3, 127, -1, 0, 127, -128, 127]);

    let mut out_uchar = vec![0u8; n];
    decode_bands(&blob, n as i32, 1, 1, 0, DataType::UChar, &mut out_uchar, None).unwrap();
    let exp_u8: Vec<u8> = expected_f64.iter().map(|&v| v as u8).collect();
    assert_eq!(out_uchar, exp_u8);
    assert_eq!(out_uchar, [0, 0, 0, 0, 1, 3, 255, 0, 0, 255, 0, 255]);

    let mut out_short = vec![0u8; n * 2];
    decode_bands(&blob, n as i32, 1, 1, 0, DataType::Short, &mut out_short, None).unwrap();
    let got_i16: Vec<i16> =
        out_short.as_chunks::<2>().0.iter().map(|&c| i16::from_le_bytes(c)).collect();
    let exp_i16: Vec<i16> = expected_f64.iter().map(|&v| v as i16).collect();
    assert_eq!(got_i16, exp_i16);
    assert_eq!(got_i16, [-1, -1, 0, 0, 1, 3, 300, -1, 0, 32767, -32768, 32767]);

    let mut out_ushort = vec![0u8; n * 2];
    decode_bands(&blob, n as i32, 1, 1, 0, DataType::UShort, &mut out_ushort, None).unwrap();
    let got_u16: Vec<u16> =
        out_ushort.as_chunks::<2>().0.iter().map(|&c| u16::from_le_bytes(c)).collect();
    let exp_u16: Vec<u16> = expected_f64.iter().map(|&v| v as u16).collect();
    assert_eq!(got_u16, exp_u16);
    assert_eq!(got_u16, [0, 0, 0, 0, 1, 3, 300, 0, 0, 65535, 0, 65535]);

    let mut out_int = vec![0u8; n * 4];
    decode_bands(&blob, n as i32, 1, 1, 0, DataType::Int, &mut out_int, None).unwrap();
    let got_i32: Vec<i32> =
        out_int.as_chunks::<4>().0.iter().map(|&c| i32::from_le_bytes(c)).collect();
    let exp_i32: Vec<i32> = expected_f64.iter().map(|&v| v as i32).collect();
    assert_eq!(got_i32, exp_i32);

    let mut out_uint = vec![0u8; n * 4];
    decode_bands(&blob, n as i32, 1, 1, 0, DataType::UInt, &mut out_uint, None).unwrap();
    let got_u32: Vec<u32> =
        out_uint.as_chunks::<4>().0.iter().map(|&c| u32::from_le_bytes(c)).collect();
    let exp_u32: Vec<u32> = expected_f64.iter().map(|&v| v as u32).collect();
    assert_eq!(got_u32, exp_u32);
    assert_eq!(got_u32[11], 3_000_000_000);

    // Also test `MaybeUninit<u8>` write-only buffer path on `convert_band`.
    let mut img = CntZImage::new();
    let two_band =
        include_bytes!("../../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc");
    img.read(
        &mut ByteReader::new(two_band),
        crate::lerc1::cntz_image::LERC1_MAX_Z_ERROR_LIMIT,
        crate::lerc1::cntz_image::BandPart::CntAndZ,
    )
    .unwrap();
    let mut uninit_out = vec![MaybeUninit::<u8>::uninit(); 16];
    let mut uninit_mask = vec![MaybeUninit::<u8>::uninit(); 16];
    convert_band(
        &img,
        DataType::UChar,
        &mut uninit_out,
        Some(&mut uninit_mask),
        MaskPolicy::Required,
    )
    .unwrap();
}

#[test]
fn lerc1_multiband_mask_boundaries_and_oracle_parity_edges() {
    let blob_200 = include_bytes!("../../testdata/valid/lerc1_v0_unsigned_offset_u8_2x2.lerc");
    let two_band =
        include_bytes!("../../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc");

    // 1. `get_blob_info` with `BandRanges`: ok, short buffer (`BufferTooSmall`), and trailing garbage after band 0.
    let mut mins = [0.0; 1];
    let mut maxs = [0.0; 1];
    let info =
        get_blob_info(blob_200, Some(BandRanges { mins: &mut mins, maxs: &mut maxs })).unwrap();
    assert_eq!((mins[0], maxs[0], info.n_bands), (200.0, 203.0, 1));

    let mut short_mins = [];
    let mut one_max = [0.0; 1];
    assert_eq!(
        get_blob_info(blob_200, Some(BandRanges { mins: &mut short_mins, maxs: &mut one_max })),
        Err(ErrCode::BufferTooSmall)
    );

    let mut with_tail = blob_200.to_vec();
    with_tail.extend_from_slice(&[0xFFu8; 64]);
    let info_tail = get_blob_info(&with_tail, None).unwrap();
    assert_eq!((info_tail.n_bands, info_tail.blob_size), (1, blob_200.len()));
    assert_eq!(get_blob_info(&[0u8; 66], None), Err(ErrCode::Failed));

    // 2. Exact-51-byte second band: `get_blob_info` ignores due to `<`, whereas `decode_bands(n_bands=2)` decodes it!
    let mut two_band_exact_51 = blob_200.to_vec();
    two_band_exact_51.extend_from_slice(LERC1_MAGIC);
    try_push_i32_le(&mut two_band_exact_51, LERC1_VERSION).unwrap();
    try_push_i32_le(&mut two_band_exact_51, LERC1_TYPE_CNTZ).unwrap();
    try_push_i32_le(&mut two_band_exact_51, 2).unwrap();
    try_push_i32_le(&mut two_band_exact_51, 2).unwrap();
    two_band_exact_51.extend_from_slice(&0.25_f64.to_le_bytes());
    for w in [1i32, 1, 1] {
        try_push_i32_le(&mut two_band_exact_51, w).unwrap();
    }
    two_band_exact_51.extend_from_slice(&0.0_f32.to_le_bytes());
    two_band_exact_51.push(2); // const Z = 0.0 -> exactly 51 bytes!
    assert_eq!(two_band_exact_51.len() - blob_200.len(), 51);
    assert_eq!(get_blob_info(&two_band_exact_51, None).unwrap().n_bands, 1);
    let mut two_out = vec![0u8; 2 * 4 * 4];
    decode_bands(&two_band_exact_51, 2, 2, 2, 0, DataType::Float, &mut two_out, None).unwrap();
    assert_eq!(&two_out[16..32], &[0u8; 16]);

    // 3. `decode_bands` with `n_bands == 2, n_masks == 2` verifies both band masks & invalid preservation,
    //    while `n_masks == 0` on a masked blob returns `Failed`.
    let mut out_2b = vec![0xA5u8; 2 * 16 * 4];
    let mut mask_2b = vec![0xAAu8; 2 * 16];
    decode_bands(two_band, 4, 4, 2, 2, DataType::Int, &mut out_2b, Some(&mut mask_2b)).unwrap();
    assert_eq!(&mask_2b[..16], &mask_2b[16..32]);
    assert_eq!(mask_2b[0..16].iter().filter(|&&b| b == 1).count(), 15);
    assert_eq!(
        decode_bands(two_band, 4, 4, 2, 0, DataType::Int, &mut out_2b, None),
        Err(ErrCode::Failed)
    );

    // 4. S2 parity: band 1 patched to `7x9` or `0x0` dims still reports `n_bands == 2` and decodes `Ok`.
    let mut patched_b1 = two_band.to_vec();
    patched_b1[101 + 18..101 + 22].copy_from_slice(&9i32.to_le_bytes());
    patched_b1[101 + 22..101 + 26].copy_from_slice(&7i32.to_le_bytes());
    assert_eq!(get_blob_info(&patched_b1, None).unwrap().n_bands, 2);
    decode_bands(&patched_b1, 4, 4, 2, 1, DataType::Int, &mut out_2b, Some(&mut mask_2b[..16]))
        .unwrap();

    // 5. Validation error branches for `decode_bands` and `convert_band`.
    let mut small_out = vec![0u8; 4];
    let mut full_out = vec![0u8; 64];
    let mut img = CntZImage::new();
    img.read(
        &mut ByteReader::new(two_band),
        crate::lerc1::cntz_image::LERC1_MAX_Z_ERROR_LIMIT,
        crate::lerc1::cntz_image::BandPart::CntAndZ,
    )
    .unwrap();
    assert_eq!(
        convert_band(&img, DataType::Float, &mut small_out, None, MaskPolicy::Required),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        convert_band(
            &img,
            DataType::Float,
            &mut full_out,
            Some(&mut [0u8; 2]),
            MaskPolicy::Required
        ),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        convert_band(&img, DataType::Float, &mut full_out, None, MaskPolicy::Required),
        Err(ErrCode::Failed)
    );

    assert_eq!(
        decode_bands(blob_200, 0, 2, 1, 0, DataType::Float, &mut full_out, None),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        decode_bands(blob_200, 2, 2, 1, 2, DataType::Float, &mut full_out, None),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        decode_bands(blob_200, 2, 2, 1, 0, DataType::Float, &mut small_out, None),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        decode_bands(blob_200, 3, 2, 1, 0, DataType::Float, &mut full_out, None),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        decode_bands(two_band, 4, 4, 2, 1, DataType::Float, &mut out_2b, None),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        decode_bands(two_band, 4, 4, 2, 1, DataType::Float, &mut out_2b, Some(&mut [0u8; 4])),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        decode_bands(blob_200, 2, 2, 2, 0, DataType::Float, &mut out_2b, None),
        Err(ErrCode::Failed)
    );
}
