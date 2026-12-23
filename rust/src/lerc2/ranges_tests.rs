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
use crate::lerc2::header::LERC2_MAGIC;

struct RangesGolden<'a> {
    name: &'a str,
    blob: &'a [u8],
    info: [i32; 11],
    z_min: f64,
    z_max: f64,
    max_z_error: f64,
    band_ranges: Option<(bool, &'a [f64], &'a [f64])>,
}

fn assert_info_matches(g: &RangesGolden<'_>) {
    let dt = DataType::from_i32(g.info[1]).unwrap();
    let info = get_blob_info(g.blob, None).unwrap();
    assert_eq!(info.version, g.info[0], "{}", g.name);
    assert_eq!(info.dt, dt, "{}", g.name);
    assert_eq!(info.n_depth, g.info[2], "{}", g.name);
    assert_eq!(info.n_cols, g.info[3], "{}", g.name);
    assert_eq!(info.n_rows, g.info[4], "{}", g.name);
    assert_eq!(info.n_bands, g.info[5], "{}", g.name);
    assert_eq!(info.num_valid_pixel, g.info[6], "{}", g.name);
    assert_eq!(info.blob_size, g.info[7] as usize, "{}", g.name);
    assert_eq!(info.n_masks, g.info[8], "{}", g.name);
    assert_eq!(info.n_depth, g.info[9], "{}", g.name);
    assert_eq!(info.n_uses_no_data_value, g.info[10], "{}", g.name);
    assert_eq!(info.z_min, g.z_min, "{}", g.name);
    assert_eq!(info.z_max, g.z_max, "{}", g.name);
    assert_eq!(info.max_z_error, g.max_z_error, "{}", g.name);

    if let Some((expect_ok, exp_mins, exp_maxs)) = g.band_ranges {
        let total = (info.n_depth as usize) * (info.n_bands as usize);
        let mut mins = vec![0.0_f64; total];
        let mut maxs = vec![0.0_f64; total];
        let res = get_blob_info(g.blob, Some(BandRanges { mins: &mut mins, maxs: &mut maxs }));
        if expect_ok {
            assert!(res.is_ok(), "{}", g.name);
            assert_eq!(mins, exp_mins, "{}", g.name);
            assert_eq!(maxs, exp_maxs, "{}", g.name);
        } else {
            assert_eq!(res, Err(ErrCode::HasNoData), "{}", g.name);
        }
    }
}

#[test]
fn valid_fixtures_match_manifest_blob_info_and_band_ranges() {
    let goldens = [
        RangesGolden {
            name: "lerc2_v1_float_onesweep_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_float_onesweep_4x4.lerc"),
            info: [1, 6, 1, 4, 4, 1, 16, 127, 0, 1, 0],
            z_min: 1.5,
            z_max: 16.5,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v1_int_masked_raw_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_int_masked_raw_4x4.lerc"),
            info: [1, 4, 1, 4, 4, 1, 15, 132, 1, 1, 0],
            z_min: -70.0,
            z_max: 70.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v1_uchar_no_mode_flag_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_uchar_no_mode_flag_4x4.lerc"),
            info: [1, 1, 1, 4, 4, 1, 16, 80, 0, 1, 0],
            z_min: 10.0,
            z_max: 25.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[10.0], &[25.0])),
        },
        RangesGolden {
            name: "lerc2_v1_ushort_quant_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v1_ushort_quant_4x4.lerc"),
            info: [1, 3, 1, 4, 4, 1, 16, 76, 0, 1, 0],
            z_min: 1000.0,
            z_max: 1015.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v2_char_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v2_char_4x4.lerc"),
            info: [2, 0, 1, 4, 4, 1, 16, 76, 0, 1, 0],
            z_min: -4.0,
            z_max: 4.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[-4.0], &[4.0])),
        },
        RangesGolden {
            name: "lerc2_v2_uchar_huffman_20x20",
            blob: include_bytes!("../../testdata/valid/lerc2_v2_uchar_huffman_20x20.lerc"),
            info: [2, 1, 1, 20, 20, 1, 200, 196, 1, 1, 0],
            z_min: 10.0,
            z_max: 28.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v2_uchar_unmasked_delta_huffman_16x16",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v2_uchar_unmasked_delta_huffman_16x16.lerc"
            ),
            info: [2, 1, 1, 16, 16, 1, 256, 141, 0, 1, 0],
            z_min: 0.0,
            z_max: 255.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v3_short_masked_3x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v3_short_masked_3x2.lerc"),
            info: [3, 2, 1, 3, 2, 1, 4, 80, 1, 1, 0],
            z_min: -600.0,
            z_max: 400.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[-600.0], &[400.0])),
        },
        RangesGolden {
            name: "lerc2_v4_double_lossless_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_double_lossless_8x8.lerc"),
            info: [4, 7, 1, 8, 8, 1, 64, 599, 0, 1, 0],
            z_min: 100.125,
            z_max: 123.75,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v4_float_lossy_nan_mask_17x19",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_float_lossy_nan_mask_17x19.lerc"),
            info: [4, 6, 1, 17, 19, 1, 276, 470, 1, 1, 0],
            z_min: -9.75,
            z_max: 70.25,
            max_z_error: 0.05,
            band_ranges: Some((true, &[-9.75], &[70.25])),
        },
        RangesGolden {
            name: "lerc2_v4_microblock_16_64x64",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_microblock_16_64x64.lerc"),
            info: [4, 3, 1, 64, 64, 1, 4096, 123, 0, 1, 0],
            z_min: 1000.0,
            z_max: 1015.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v4_microblock_1_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_microblock_1_4x4.lerc"),
            info: [4, 3, 1, 4, 4, 1, 16, 107, 0, 1, 0],
            z_min: 1.0,
            z_max: 16.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v4_microblock_32_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v4_microblock_32_8x8.lerc"),
            info: [4, 3, 1, 8, 8, 1, 64, 143, 0, 1, 0],
            z_min: 100.0,
            z_max: 289.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v4_uchar_2band_diff_masks_d2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v4_uchar_2band_diff_masks_d2_4x4.lerc"
            ),
            info: [4, 1, 2, 4, 4, 2, 15, 222, 2, 2, 0],
            z_min: 4.0,
            z_max: 255.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[10.0, 15.0, 4.0, 9.0], &[150.0, 155.0, 250.0, 255.0])),
        },
        RangesGolden {
            name: "lerc2_v5_int_bitplane_drop_777_72x72",
            blob: include_bytes!("../../testdata/valid/lerc2_v5_int_bitplane_drop_777_72x72.lerc"),
            info: [5, 3, 1, 72, 72, 1, 5184, 2424, 0, 1, 0],
            z_min: 505.0,
            z_max: 1639.0,
            max_z_error: 8.0,
            band_ranges: Some((true, &[505.0], &[1639.0])),
        },
        RangesGolden {
            name: "lerc2_v5_int_interdepth_delta_d3_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v5_int_interdepth_delta_d3_8x8.lerc"),
            info: [5, 4, 3, 8, 8, 1, 64, 202, 0, 3, 0],
            z_min: 1000.0,
            z_max: 1631.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[1000.0, 1000.0, 1001.0], &[1630.0, 1630.0, 1631.0])),
        },
        RangesGolden {
            name: "lerc2_v5_ushort_lut_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v5_ushort_lut_8x8.lerc"),
            info: [5, 3, 1, 8, 8, 1, 64, 100, 0, 1, 0],
            z_min: 100.0,
            z_max: 900.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_1x1_single_pixel",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_1x1_single_pixel.lerc"),
            info: [6, 6, 1, 1, 1, 1, 1, 94, 0, 1, 0],
            z_min: 123.5,
            z_max: 123.5,
            max_z_error: 0.25,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_4d_double_nodata_d2_2x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_4d_double_nodata_d2_2x2.lerc"),
            info: [6, 7, 2, 2, 2, 1, 4, 161, 0, 2, 1],
            z_min: 1.496,
            z_max: 6.5,
            max_z_error: 0.001,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4.lerc"
            ),
            info: [6, 6, 2, 4, 4, 1, 13, 168, 1, 2, 1],
            z_min: 0.46000000834465027,
            z_max: 100.0,
            max_z_error: 0.01,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_4d_int_mixed_nodata_d2_2x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc"),
            info: [6, 4, 2, 2, 2, 1, 4, 125, 0, 2, 1],
            z_min: 9.0,
            z_max: 60.0,
            max_z_error: 0.5,
            band_ranges: Some((false, &[], &[])),
        },
        RangesGolden {
            name: "lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc"
            ),
            info: [6, 4, 2, 4, 4, 2, 16, 263, 0, 2, 2],
            z_min: -1.0,
            z_max: 125.0,
            max_z_error: 0.5,
            band_ranges: Some((false, &[], &[])),
        },
        RangesGolden {
            name: "lerc2_v6_all_constant_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_all_constant_4x4.lerc"),
            info: [6, 4, 1, 4, 4, 1, 16, 94, 0, 1, 0],
            z_min: 4242.0,
            z_max: 4242.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_all_invalid_mask_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_all_invalid_mask_4x4.lerc"),
            info: [6, 4, 1, 4, 4, 1, 0, 94, 1, 1, 0],
            z_min: 0.0,
            z_max: 0.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[0.0], &[0.0])),
        },
        RangesGolden {
            name: "lerc2_v6_char_delta_huffman_iem1_16x16",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_char_delta_huffman_iem1_16x16.lerc"
            ),
            info: [6, 0, 1, 16, 16, 1, 256, 181, 0, 1, 0],
            z_min: -20.0,
            z_max: 20.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_float_bisint_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_float_bisint_8x8.lerc"),
            info: [6, 6, 1, 8, 8, 1, 64, 172, 0, 1, 0],
            z_min: -50.0,
            z_max: 139.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_float_lossy_3x2",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_float_lossy_3x2.lerc"),
            info: [6, 6, 1, 3, 2, 1, 6, 114, 0, 1, 0],
            z_min: 1.25,
            z_max: 7.5,
            max_z_error: 0.1,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_double_no_encoding_32x32",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_double_no_encoding_32x32.lerc"),
            info: [6, 7, 1, 32, 32, 1, 1024, 2826, 0, 1, 0],
            z_min: 1.0000000000002804,
            z_max: 1.0000000002327047,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_double_rows_cols_32x32",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_double_rows_cols_32x32.lerc"),
            info: [6, 7, 1, 32, 32, 1, 1024, 312, 0, 1, 0],
            z_min: 100.25,
            z_max: 107.25,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_float_delta1_64x64",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_delta1_64x64.lerc"),
            info: [6, 6, 1, 64, 64, 1, 4096, 860, 0, 1, 0],
            z_min: 100.125,
            z_max: 883.875,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_float_huffman_normal_64x64",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc"
            ),
            info: [6, 6, 1, 64, 64, 1, 4096, 3444, 0, 1, 0],
            z_min: 0.125,
            z_max: 4.125,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_float_multilevel_64x128",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_multilevel_64x128.lerc"),
            info: [6, 6, 1, 64, 128, 1, 8192, 2965, 0, 1, 0],
            z_min: 10000.0,
            z_max: 22784.125,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_float_packbits_32x32",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_packbits_32x32.lerc"),
            info: [6, 6, 1, 32, 32, 1, 1024, 237, 0, 1, 0],
            z_min: 12.25,
            z_max: 81.5,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_float_rle_64x64",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_rle_64x64.lerc"),
            info: [6, 6, 1, 64, 64, 1, 4096, 564, 0, 1, 0],
            z_min: 1000.25,
            z_max: 1255.25,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_fpl_float_special_vals_d2_64x64",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_fpl_float_special_vals_d2_64x64.lerc"
            ),
            info: [6, 6, 2, 64, 64, 1, 4096, 5390, 0, 2, 0],
            z_min: -42.5,
            z_max: 3.125,
            max_z_error: 0.0,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_int_d3_1band_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_int_d3_1band_4x4.lerc"),
            info: [6, 4, 3, 4, 4, 1, 16, 144, 0, 3, 0],
            z_min: -50.0,
            z_max: 102.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_rle_long_mask_32x16",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_rle_long_mask_32x16.lerc"),
            info: [6, 3, 1, 32, 16, 1, 319, 365, 1, 1, 0],
            z_min: 1000.0,
            z_max: 1018.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_shared_mask_3band_8x8",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_shared_mask_3band_8x8.lerc"),
            info: [6, 2, 1, 8, 8, 3, 61, 506, 1, 1, 0],
            z_min: 3.0,
            z_max: 1186.0,
            max_z_error: 0.5,
            band_ranges: Some((true, &[3.0, 503.0, 1003.0], &[186.0, 686.0, 1186.0])),
        },
        RangesGolden {
            name: "lerc2_v6_trailing_bytes_4x4",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_trailing_bytes_4x4.lerc"),
            info: [6, 4, 1, 4, 4, 1, 16, 129, 0, 1, 0],
            z_min: 0.0,
            z_max: 1500.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_uchar_delta_huffman_iem1_16x16",
            blob: include_bytes!(
                "../../testdata/valid/lerc2_v6_uchar_delta_huffman_iem1_16x16.lerc"
            ),
            info: [6, 1, 1, 16, 16, 1, 256, 163, 0, 1, 0],
            z_min: 0.0,
            z_max: 255.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_uchar_huffman_iem2_16x16",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc"),
            info: [6, 1, 1, 16, 16, 1, 256, 229, 0, 1, 0],
            z_min: 0.0,
            z_max: 255.0,
            max_z_error: 0.5,
            band_ranges: None,
        },
        RangesGolden {
            name: "lerc2_v6_uint_lossy_3x3",
            blob: include_bytes!("../../testdata/valid/lerc2_v6_uint_lossy_3x3.lerc"),
            info: [6, 5, 1, 3, 3, 1, 9, 113, 0, 1, 0],
            z_min: 10.0,
            z_max: 130.0,
            max_z_error: 2.0,
            band_ranges: None,
        },
    ];

    for g in &goldens {
        assert_info_matches(g);
    }
}

#[test]
fn ranges_error_paths_and_edge_cases() {
    for bad_info_fixture in [
        include_bytes!("../../testdata/invalid/lerc2_v6_band2_dim_mismatch.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_blobsize_mismatch_large.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_dims_exceed_2gb.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_invalid_datatype_8.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_invalid_version_7.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_microblock_0.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_microblock_33.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_negative_dims.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_nvalid_exceeds_npix.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/lerc2_v6_zero_dims.lerc").as_slice(),
        include_bytes!("../../testdata/invalid/truncated_lerc2_header_20b.lerc").as_slice(),
    ] {
        assert_eq!(get_blob_info(bad_info_fixture, None), Err(ErrCode::Failed));
    }

    // Multi-band v4 blob with truncated ranges buffer hits BufferTooSmall on band 2.
    let two_band =
        include_bytes!("../../testdata/valid/lerc2_v4_uchar_2band_diff_masks_d2_4x4.lerc");
    let mut mins_small = vec![0.0_f64; 2];
    let mut maxs_small = vec![0.0_f64; 2];
    assert_eq!(
        get_blob_info(two_band, Some(BandRanges { mins: &mut mins_small, maxs: &mut maxs_small })),
        Err(ErrCode::BufferTooSmall)
    );

    let mut bm = BitMask::empty();
    let single_const = include_bytes!("../../testdata/valid/lerc2_v6_1x1_single_pixel.lerc");
    assert_eq!(
        get_band_ranges(single_const, &mut bm, &mut [], &mut []),
        Err(ErrCode::BufferTooSmall)
    );
    let mut one_min = [0.0_f64; 1];
    let mut one_max = [0.0_f64; 1];
    let hdr_const = get_band_ranges(single_const, &mut bm, &mut one_min, &mut one_max).unwrap();
    assert_eq!(hdr_const.z_min, 123.5);
    assert_eq!(one_min, [123.5]);
    assert_eq!(one_max, [123.5]);

    // Synthetic v3 blob cannot report n_depth > 1 without failing in read_header/get_band_ranges.
    // Exercise c_min_f64/c_max_f64 and memcmp check_min_max_equal on signed zero.
    assert!(!check_min_max_equal(&[-0.0], &[0.0]));
    assert!(!check_min_max_equal(&[1.0], &[1.0, 2.0]));
    assert!(check_min_max_equal(&[1.5, -2.5], &[1.5, -2.5]));
    assert_eq!(c_min_f64(3.0, 2.0).to_bits(), 2.0_f64.to_bits());
    assert_eq!(c_min_f64(2.0, 3.0).to_bits(), 2.0_f64.to_bits());
    assert_eq!(c_max_f64(2.0, 3.0).to_bits(), 3.0_f64.to_bits());
    assert_eq!(c_max_f64(3.0, 2.0).to_bits(), 3.0_f64.to_bits());
    assert!(c_min_f64(f64::NAN, 5.0).is_nan());
    assert_eq!(c_min_f64(5.0, f64::NAN), 5.0);
    assert!(c_max_f64(f64::NAN, 5.0).is_nan());
    assert_eq!(c_max_f64(5.0, f64::NAN), 5.0);
    assert_eq!(c_min_f64(0.0, -0.0).to_bits(), 0.0_f64.to_bits());

    // read_min_max_ranges rejects truncated buffers before allocating large vecs.
    let mut dummy_v = Vec::new();
    let mut dummy_w = Vec::new();
    assert_eq!(
        read_min_max_ranges(
            &mut ByteReader::new(&[]),
            DataType::UChar,
            1_000_000,
            &mut dummy_v,
            &mut dummy_w
        ),
        Err(ErrCode::Failed)
    );
    assert!(dummy_v.is_empty() && dummy_w.is_empty());

    // Synthetic multi-band & multi-depth v6 blobs covering zero-valid/const depth>1, band2
    // noData propagation, and truncated band2 length check.
    fn make_v6_band(
        n_depth: i32,
        num_valid_pixel: i32,
        blob_size: i32,
        n_blobs_more: i32,
        pass_no_data_values: u8,
        z_min: f64,
        z_max: f64,
    ) -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(LERC2_MAGIC);
        for v in [6_i32, 0, 2, 2, n_depth, num_valid_pixel, 4, blob_size, 1, n_blobs_more] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend_from_slice(&[pass_no_data_values, 0, 0, 0]);
        for v in [0.5_f64, z_min, z_max, 0.0, 0.0] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend_from_slice(&0_i32.to_le_bytes()); // num_bytes_mask = 0
        b
    }

    // 1. n_depth > 1 with num_valid_pixel == 0 fills 0.0.
    let zero_valid_d2 = make_v6_band(2, 0, 94, 0, 0, 5.0, 9.0);
    let mut d2_min = [1.0_f64; 2];
    let mut d2_max = [1.0_f64; 2];
    get_band_ranges(&zero_valid_d2, &mut bm, &mut d2_min, &mut d2_max).unwrap();
    assert_eq!(d2_min, [0.0, 0.0]);
    assert_eq!(d2_max, [0.0, 0.0]);

    // 2. n_depth > 1 with z_min == z_max fills constant z_min.
    let const_d2 = make_v6_band(2, 4, 94, 0, 0, 7.0, 7.0);
    get_band_ranges(&const_d2, &mut bm, &mut d2_min, &mut d2_max).unwrap();
    assert_eq!(d2_min, [7.0, 7.0]);
    assert_eq!(d2_max, [7.0, 7.0]);

    // 3. Band 1 sets pass_no_data_values = 1 after band 0 had 0 -> n_uses_no_data_value == 2.
    let mut two_band_nd = make_v6_band(1, 4, 94, 1, 0, 1.0, 2.0);
    two_band_nd.extend_from_slice(&make_v6_band(1, 4, 94, 0, 1, 3.0, 4.0));
    let nd_info = get_blob_info(&two_band_nd, None).unwrap();
    assert_eq!(nd_info.n_bands, 2);
    assert_eq!(nd_info.n_uses_no_data_value, 2);

    // 4. Band 1 header present but declared blob_size exceeds blob length -> Failed.
    let mut two_band_oob = make_v6_band(1, 4, 94, 1, 0, 1.0, 2.0);
    two_band_oob.extend_from_slice(&make_v6_band(1, 4, 200, 0, 0, 3.0, 4.0));
    assert_eq!(get_blob_info(&two_band_oob, None), Err(ErrCode::Failed));

    // 5. Missing trailing band stops loop cleanly when n_blobs_more > 0.
    let missing_band2 = make_v6_band(1, 4, 94, 1, 0, 1.0, 1.0);
    assert!(get_blob_info(&missing_band2, None).is_ok());

    // 6. BUG-003 regression: `num_valid_pixel` must track the max across all bands
    // (`Lerc.cpp:221-223`), never band 0 alone (e.g., band 0 all-invalid, band 1 valid).
    let mut multi_band_valid_max = make_v6_band(1, 0, 94, 2, 0, 0.0, 0.0);
    multi_band_valid_max.extend_from_slice(&make_v6_band(1, 3, 94, 1, 0, 1.0, 3.0));
    multi_band_valid_max.extend_from_slice(&make_v6_band(1, 1, 94, 0, 0, 2.0, 2.0));
    let mb_info = get_blob_info(&multi_band_valid_max, None).unwrap();
    assert_eq!(mb_info.n_bands, 3);
    assert_eq!(mb_info.num_valid_pixel, 3);
    assert_eq!(mb_info.n_masks, 3);
}
