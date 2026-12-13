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
use crate::test_util::sha256_hex;

fn round_trip_bytes(
    data: &[u8],
    params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
) -> Vec<u8> {
    let need = compute_compressed_size(data, params, valid_bytes, no_data).unwrap();
    let mut out = vec![0xAAu8; need as usize + 17];
    let written = encode(data, params, valid_bytes, no_data, out.as_mut_slice()).unwrap();
    assert_eq!(written, need);
    assert!(out[written as usize..].iter().all(|&b| b == 0));
    out.truncate(written as usize);
    out
}

#[test]
fn blob_info_write_arrays_and_nodata_sentinel() {
    let info = BlobInfo {
        version: 6,
        dt: DataType::Float,
        n_depth: 2,
        n_cols: 4,
        n_rows: 3,
        n_bands: 2,
        num_valid_pixel: 10,
        blob_size: 123,
        n_masks: 2,
        n_uses_no_data_value: 2,
        max_z_error: 0.25,
        z_min: -5.0,
        z_max: 42.0,
    };

    let mut short_info = [99_u32; 3];
    info.write_info_array(&mut short_info);
    assert_eq!(short_info, [6, 6, 2]);

    let mut full_info = [0_u32; crate::c_types::INFO_ARRAY_LEN];
    info.write_info_array(&mut full_info);
    assert_eq!(full_info, [6, 6, 2, 4, 3, 2, 10, 123, 2, 2, 2]);

    let mut ranges = [0.0_f64; 3];
    info.write_data_range_array(&mut ranges);
    assert_eq!(ranges, [-1.0, -1.0, 0.25]);

    let mut info_plain = info;
    info_plain.n_uses_no_data_value = 0;
    info_plain.write_data_range_array(&mut ranges);
    assert_eq!(ranges, [-5.0, 42.0, 0.25]);
}

#[test]
fn lerc1_info_ranges_decode_and_decode_to_double() {
    let blob = include_bytes!("../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc");
    let info = get_blob_info(blob).unwrap();
    assert_eq!(info.version, 0);
    assert_eq!(info.dt, DataType::Float);
    assert_eq!(info.n_cols, 4);
    assert_eq!(info.n_rows, 4);
    assert_eq!(info.n_bands, 2);

    let all_invalid = include_bytes!("../testdata/valid/lerc1_v0_all_invalid_2x2.lerc");
    let mut mins = [0.0_f64; 1];
    let mut maxs = [0.0_f64; 1];
    get_data_ranges(all_invalid, 1, 1, &mut mins, &mut maxs).unwrap();
    assert_eq!(mins, [f64::from(f32::MAX)]);
    assert_eq!(maxs, [f64::from(-f32::MAX)]);

    assert_eq!(get_blob_info(&[]), Err(ErrCode::WrongParam));
    assert_eq!(get_data_ranges(&[], 1, 1, &mut mins, &mut maxs), Err(ErrCode::WrongParam));
    assert_eq!(get_data_ranges(blob, 1, 1, &mut mins, &mut maxs), Err(ErrCode::BufferTooSmall));
    let mut mins2 = [0.0_f64; 1];
    let mut maxs2 = [0.0_f64; 1];
    assert_eq!(get_data_ranges(blob, 1, 2, &mut mins2, &mut maxs2), Err(ErrCode::WrongParam));

    let sentinel = 777.25_f64;
    let mut dst_bytes = sentinel.to_le_bytes().repeat(32);
    let mut masks = vec![0xAAu8; 16];
    decode_to_double(
        blob,
        1,
        Some(masks.as_mut_slice()),
        1,
        4,
        4,
        2,
        dst_bytes.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(
        sha256_hex(&masks),
        "4825572dbb45d2b8905beca985d8e2a5bebfec095121ed0fae2b9a93fc0a3579"
    );
    // Invalid pixels preserve sentinel without uninitialized read.
    for (idx, &m) in masks.iter().enumerate() {
        if m == 0 {
            for band in 0..2 {
                let off = (band * 16 + idx) * 8;
                assert_eq!(
                    f64::from_le_bytes(dst_bytes[off..off + 8].try_into().unwrap()),
                    sentinel
                );
            }
        }
    }
    // Check `decode` directly on LERC1 into DT_Int bytes (invalid slots preserved at 0xA5).
    let mut dst_i32_bytes = vec![0xA5u8; 32 * 4];
    decode(
        blob,
        1,
        Some(masks.as_mut_slice()),
        1,
        4,
        4,
        2,
        DataType::Int,
        dst_i32_bytes.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(
        sha256_hex(&dst_i32_bytes),
        "662bd03da56e8c9771139158a7c3a67d3295a5cd9efae1d7a52d070d492cf075"
    );
}

#[test]
fn lerc2_golden_fpl_and_4d_nodata_decode() {
    let fpl_blob = include_bytes!("../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc");
    let fpl_info = get_blob_info(fpl_blob).unwrap();
    assert_eq!(fpl_info.version, 6);
    assert_eq!(fpl_info.dt, DataType::Float);
    let mut fpl_mins = [0.0; 1];
    let mut fpl_maxs = [0.0; 1];
    get_data_ranges(fpl_blob, 1, 1, &mut fpl_mins, &mut fpl_maxs).unwrap();

    let mut fpl_bytes = vec![0u8; 64 * 64 * 4];
    decode(
        fpl_blob,
        0,
        None::<&mut [u8]>,
        1,
        64,
        64,
        1,
        DataType::Float,
        fpl_bytes.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(
        sha256_hex(&fpl_bytes),
        "75f4663c00230cb18f4b337c7fb0a0df753eca1e298b5dc4ec75c3a047703ada"
    );

    let reencoded = round_trip_bytes(
        &fpl_bytes,
        EncodeParams {
            version: -1,
            dt: DataType::Float,
            n_depth: 1,
            n_cols: 64,
            n_rows: 64,
            n_bands: 1,
            n_masks: 0,
            max_z_err: 0.0,
        },
        None,
        NoDataIn::default(),
    );
    let mut fpl_redec = vec![0u8; fpl_bytes.len()];
    decode(
        &reencoded,
        0,
        None::<&mut [u8]>,
        1,
        64,
        64,
        1,
        DataType::Float,
        fpl_redec.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(fpl_redec, fpl_bytes);

    let nd_blob =
        include_bytes!("../testdata/valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc");
    let nd_info = get_blob_info(nd_blob).unwrap();
    assert_eq!(nd_info.n_depth, 2);
    assert_eq!(nd_info.n_bands, 2);
    assert_eq!(nd_info.n_uses_no_data_value, 2);

    let mut out_bytes = vec![0u8; 4 * 4 * 2 * 2 * 4];
    let mut out_masks = vec![0u8; 4 * 4 * 2];
    let mut uses_out = [9_u8; 2];
    let mut vals_out = [9.0_f64; 2];
    decode(
        nd_blob,
        2,
        Some(out_masks.as_mut_slice()),
        2,
        4,
        4,
        2,
        DataType::Int,
        out_bytes.as_mut_slice(),
        NoDataOut { uses_no_data: Some(&mut uses_out), no_data_values: Some(&mut vals_out) },
    )
    .unwrap();
    assert_eq!(uses_out, [1, 0]);
    assert_eq!(vals_out, [-777.0, 0.0]);
    assert_eq!(
        sha256_hex(&out_bytes),
        "46d0058001ed1aee531bdd57c2546621e2765e9c84f68878ad78f23e5b319915"
    );

    // Non-4D decode fails with HasNoData; short slices fail with HasNoData.
    assert_eq!(
        decode(
            nd_blob,
            2,
            Some(out_masks.as_mut_slice()),
            2,
            4,
            4,
            2,
            DataType::Int,
            out_bytes.as_mut_slice(),
            NoDataOut::<u8, f64>::default(),
        ),
        Err(ErrCode::HasNoData)
    );
    let mut short_uses = [0_u8; 1];
    assert_eq!(
        decode(
            nd_blob,
            2,
            Some(out_masks.as_mut_slice()),
            2,
            4,
            4,
            2,
            DataType::Int,
            out_bytes.as_mut_slice(),
            NoDataOut { uses_no_data: Some(&mut short_uses), no_data_values: Some(&mut vals_out) },
        ),
        Err(ErrCode::HasNoData)
    );

    // decodeToDouble on mixed 4D noData.
    let mut dbl_bytes = vec![0u8; 4 * 4 * 2 * 2 * 8];
    decode_to_double(
        nd_blob,
        2,
        Some(out_masks.as_mut_slice()),
        2,
        4,
        4,
        2,
        dbl_bytes.as_mut_slice(),
        NoDataOut { uses_no_data: Some(&mut uses_out), no_data_values: Some(&mut vals_out) },
    )
    .unwrap();
    assert_eq!(
        sha256_hex(&dbl_bytes),
        "d4aee09491d8dc19255516b6cbf619646d92864aa6e8215966192b4d1bd6715f"
    );
}

#[test]
fn v5_and_v6_nan_mask_rewrite_and_validation() {
    // v5 with NaN in float across 2 bands, n_masks = 0 -> NaN moves to mask on band 0, carried to band 1.
    let f32_vals = [1.0_f32, f32::NAN, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
    let f32_bytes: Vec<u8> = f32_vals.iter().flat_map(|v| v.to_le_bytes()).collect();
    let p_v5 = EncodeParams {
        version: 5,
        dt: DataType::Float,
        n_depth: 1,
        n_cols: 2,
        n_rows: 2,
        n_bands: 2,
        n_masks: 0,
        max_z_err: 0.01,
    };
    let blob_v5 = round_trip_bytes(&f32_bytes, p_v5, None, NoDataIn::default());
    let info_v5 = get_blob_info(&blob_v5).unwrap();
    assert_eq!(info_v5.version, 5);
    assert_eq!(info_v5.n_masks, 2);

    let mut dec_bytes = vec![0u8; f32_bytes.len()];
    let mut dec_masks = vec![0u8; 8];
    decode(
        &blob_v5,
        2,
        Some(dec_masks.as_mut_slice()),
        1,
        2,
        2,
        2,
        DataType::Float,
        dec_bytes.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(dec_masks, [1, 0, 1, 1, 1, 1, 1, 1]);

    // v5 rejects version 0/1 and nonzero uses_no_data.
    assert_eq!(
        compute_compressed_size(
            &f32_bytes,
            EncodeParams { version: 1, ..p_v5 },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &f32_bytes,
            p_v5,
            None,
            NoDataIn { uses_no_data: Some(&[1, 0]), no_data_values: Some(&[0.0, 0.0]) }
        ),
        Err(ErrCode::WrongParam)
    );

    // v5 with partial-depth NaN on n_depth=2 double preserves mask bit and encodes sentinel.
    let d_nan_vals = [1.0_f64, f64::NAN, 3.0, 4.0, f64::NAN, f64::NAN, 7.0, 8.0];
    let d_bytes: Vec<u8> = d_nan_vals.iter().flat_map(|v| v.to_le_bytes()).collect();
    let p_d_v5 = EncodeParams {
        version: 4,
        dt: DataType::Double,
        n_depth: 2,
        n_cols: 2,
        n_rows: 2,
        n_bands: 1,
        n_masks: 0,
        max_z_err: 0.1,
    };
    let blob_d_v5 = round_trip_bytes(&d_bytes, p_d_v5, None, NoDataIn::default());
    let mut d_dec = vec![0u8; d_bytes.len()];
    let mut d_mask = vec![0u8; 4];
    decode(
        &blob_d_v5,
        1,
        Some(d_mask.as_mut_slice()),
        2,
        2,
        2,
        1,
        DataType::Double,
        d_dec.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(d_mask, [1, 1, 0, 1]);

    // v6 rejects n_depth=2 mixed NaN without noData -> ErrCode::NaN.
    let p_d_v6 = EncodeParams { version: 6, ..p_d_v5 };
    assert_eq!(
        compute_compressed_size(&d_bytes, p_d_v6, None, NoDataIn::default()),
        Err(ErrCode::NaN)
    );

    // v6 mixed noData double with valid non-int floats -> FindNewNoDataBelowValidMin + decodeToDouble.
    let d_mix = [1.25_f64, -9999.0, 2.5, 3.75, -9999.0, -9999.0, 4.5, 5.25];
    let d_mix_bytes: Vec<u8> = d_mix.iter().flat_map(|v| v.to_le_bytes()).collect();
    let nd = NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[-9999.0]) };
    let blob_d_v6 = round_trip_bytes(&d_mix_bytes, p_d_v6, None, nd);
    let mut uses_out = [0_u8; 1];
    let mut vals_out = [0.0_f64; 1];
    let mut dbl_dec = vec![0u8; d_mix_bytes.len()];
    decode_to_double(
        &blob_d_v6,
        1,
        Some(d_mask.as_mut_slice()),
        2,
        2,
        2,
        1,
        dbl_dec.as_mut_slice(),
        NoDataOut { uses_no_data: Some(&mut uses_out), no_data_values: Some(&mut vals_out) },
    )
    .unwrap();
    assert_eq!(uses_out[0], 1);
    assert_eq!(vals_out[0], -9999.0);
}

#[test]
fn integer_filter_nodata_signed_char_and_all_types() {
    // Negative i8 noData (`-10.0`) succeeds per spec §1.2 fix; `-129.0` rejects.
    let i8_vals: [i8; 8] = [-10, 5, 10, 12, -10, -10, 20, 25];
    let i8_bytes: Vec<u8> = i8_vals.iter().map(|&v| v as u8).collect();
    let p_i8 = EncodeParams {
        version: -1,
        dt: DataType::Char,
        n_depth: 2,
        n_cols: 2,
        n_rows: 2,
        n_bands: 1,
        n_masks: 0,
        max_z_err: 2.0,
    };
    let blob_i8 = round_trip_bytes(
        &i8_bytes,
        p_i8,
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[-10.0]) },
    );
    let mut dec_i8 = vec![0u8; 8];
    let mut mask = vec![0u8; 4];
    let mut uses = [0_u8; 1];
    let mut vals = [0.0_f64; 1];
    decode(
        &blob_i8,
        1,
        Some(mask.as_mut_slice()),
        2,
        2,
        2,
        1,
        DataType::Char,
        dec_i8.as_mut_slice(),
        NoDataOut { uses_no_data: Some(&mut uses), no_data_values: Some(&mut vals) },
    )
    .unwrap();
    assert_eq!(dec_i8[0] as i8, -10);
    assert_eq!(
        compute_compressed_size(
            &i8_bytes,
            p_i8,
            None,
            NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[-129.0]) },
        ),
        Err(ErrCode::WrongParam)
    );

    // Unsigned u8 lossless/remapped fallback when min_val == 0 and noData == 250 > 0 (hits maxVal + 1).
    let u8_vals: [u8; 8] = [250, 0, 1, 2, 3, 4, 2, 3];
    let p_u8 = EncodeParams { dt: DataType::UChar, max_z_err: 2.0, ..p_i8 };
    let blob_u8 = round_trip_bytes(
        &u8_vals,
        p_u8,
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[250.0]) },
    );
    let mut dbl = vec![0u8; 8 * 8];
    decode_to_double(
        &blob_u8,
        1,
        Some(mask.as_mut_slice()),
        2,
        2,
        2,
        1,
        dbl.as_mut_slice(),
        NoDataOut { uses_no_data: Some(&mut uses), no_data_values: Some(&mut vals) },
    )
    .unwrap();
    assert_eq!(f64::from_le_bytes(dbl[0..8].try_into().unwrap()), 250.0);

    // Remaining integer types with noData: i16, u16, u32 + all-invalid tile.
    let u32_bytes: Vec<u8> = [99_u32, 99, 99, 99].iter().flat_map(|v| v.to_le_bytes()).collect();
    let all_nd = NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[99.0]) };
    let empty_blob = round_trip_bytes(
        &u32_bytes,
        EncodeParams { dt: DataType::UInt, n_depth: 1, ..p_i8 },
        None,
        all_nd,
    );
    assert_eq!(get_blob_info(&empty_blob).unwrap().num_valid_pixel, 0);

    for (dt, val_bytes) in [
        (
            DataType::Short,
            [10_i16, 11, 200, 200].into_iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>(),
        ),
        (
            DataType::UShort,
            [10_u16, 11, 200, 200].into_iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>(),
        ),
    ] {
        let p = EncodeParams {
            dt,
            n_depth: 2,
            n_cols: 2,
            n_rows: 1,
            n_bands: 1,
            n_masks: 0,
            max_z_err: 2.0,
            version: 6,
        };
        let b = round_trip_bytes(
            &val_bytes,
            p,
            None,
            NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[200.0]) },
        );
        assert_eq!(get_blob_info(&b).unwrap().dt, dt);
    }
}

#[test]
fn flt_b_all_int_2p52_plus_1_and_straddling_decode_to_double() {
    // 2^52 + 1 has IsInt(z) == false (`Lerc.h:271`), keeping bAllInt = false!
    let big_odd = ((1_u64 << 52) + 1) as f64;
    let d_vals = [big_odd, -9999.0, big_odd + 2.0, big_odd + 4.0];
    let d_bytes: Vec<u8> = d_vals.iter().flat_map(|v| v.to_le_bytes()).collect();
    let blob = round_trip_bytes(
        &d_bytes,
        EncodeParams {
            version: 6,
            dt: DataType::Double,
            n_depth: 2,
            n_cols: 2,
            n_rows: 1,
            n_bands: 1,
            n_masks: 0,
            max_z_err: 0.0,
        },
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[-9999.0]) },
    );
    assert_eq!(get_blob_info(&blob).unwrap().n_uses_no_data_value, 1);

    // Straddling decodeToDouble tail_offset (`n_data_values = 1, 3, 5, 7`) for 1-byte / 2-byte / 4-byte types.
    for count in [1usize, 3, 5, 7] {
        for (dt, raw) in [
            (DataType::UChar, (0..count as u8).collect::<Vec<_>>()),
            (
                DataType::Short,
                (0..count as i16).flat_map(|v| (-v).to_le_bytes()).collect::<Vec<_>>(),
            ),
            (
                DataType::Float,
                (0..count).flat_map(|v| (v as f32 * 0.5).to_le_bytes()).collect::<Vec<_>>(),
            ),
        ] {
            let b = round_trip_bytes(
                &raw,
                EncodeParams {
                    version: 6,
                    dt,
                    n_depth: 1,
                    n_cols: count as i32,
                    n_rows: 1,
                    n_bands: 1,
                    n_masks: 0,
                    max_z_err: 0.0,
                },
                None,
                NoDataIn::default(),
            );
            let mut f64_buf = vec![0u8; count * 8];
            decode_to_double(
                &b,
                0,
                None::<&mut [u8]>,
                1,
                count as i32,
                1,
                1,
                f64_buf.as_mut_slice(),
                NoDataOut::<u8, f64>::default(),
            )
            .unwrap();
            for i in 0..count {
                let got = f64::from_le_bytes(f64_buf[i * 8..(i + 1) * 8].try_into().unwrap());
                let exp = match dt {
                    DataType::UChar => i as f64,
                    DataType::Short => -(i as f64),
                    DataType::Float => (i as f32 * 0.5) as f64,
                    _ => unreachable!(),
                };
                assert_eq!(got, exp);
            }
        }
    }

    // Exercise `widen_elem_to_f64` for all remaining DataTypes.
    assert_eq!(widen_elem_to_f64(&((-3_i8).to_le_bytes()), DataType::Char).unwrap(), -3.0);
    assert_eq!(widen_elem_to_f64(&(4_u16.to_le_bytes()), DataType::UShort).unwrap(), 4.0);
    assert_eq!(widen_elem_to_f64(&((-5_i32).to_le_bytes()), DataType::Int).unwrap(), -5.0);
    assert_eq!(widen_elem_to_f64(&(6_u32.to_le_bytes()), DataType::UInt).unwrap(), 6.0);
    assert_eq!(widen_elem_to_f64(&(7.5_f64.to_le_bytes()), DataType::Double).unwrap(), 7.5);
}

#[test]
fn validation_and_error_code_matrix() {
    let valid_data = [1_u8, 2, 3, 4];
    let base = EncodeParams {
        version: -1,
        dt: DataType::UChar,
        n_depth: 1,
        n_cols: 2,
        n_rows: 2,
        n_bands: 1,
        n_masks: 0,
        max_z_err: 0.0,
    };

    assert_eq!(
        encode(&valid_data, base, None, NoDataIn::default(), &mut [][..]),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { n_cols: 0, ..base },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { max_z_err: f64::NAN, ..base },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { n_masks: 2, ..base },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { n_masks: 1, ..base },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { n_cols: 60_000, n_rows: 60_000, ..base },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::DimensionsTooLarge)
    );
    assert_eq!(
        compute_compressed_size(&[1, 2], base, None, NoDataIn::default()),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { n_masks: 1, ..base },
            Some(&[1, 1]),
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            EncodeParams { version: 7, ..base },
            None,
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &valid_data,
            base,
            None,
            NoDataIn { uses_no_data: Some(&[1]), no_data_values: None }
        ),
        Err(ErrCode::WrongParam)
    );

    let mut tiny_out = [0u8; 4];
    assert_eq!(
        encode(&valid_data, base, None, NoDataIn::default(), tiny_out.as_mut_slice()),
        Err(ErrCode::BufferTooSmall)
    );

    // Close-to-range and NaN/out-of-range f32 noData checks.
    let f_bytes: Vec<u8> =
        [10.0_f32, 10.5, 11.0, 12.0].iter().flat_map(|v| v.to_le_bytes()).collect();
    let p_f = EncodeParams {
        dt: DataType::Float,
        n_depth: 2,
        n_cols: 2,
        n_rows: 1,
        max_z_err: 2.0,
        ..base
    };
    assert_eq!(
        compute_compressed_size(
            &f_bytes,
            p_f,
            None,
            NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[1e50]) }
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        compute_compressed_size(
            &f_bytes,
            p_f,
            None,
            NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[f64::NAN]) }
        ),
        Err(ErrCode::WrongParam)
    );
    let b_close = round_trip_bytes(
        &f_bytes,
        p_f,
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[10.0]) },
    );
    assert_eq!(get_blob_info(&b_close).unwrap().max_z_error, 0.0);

    // Decode error checks (`HasNoData`, `WrongParam` on `dt` mismatch, `Failed` on shape mismatch).
    let mut dst = [0u8; 64];
    let mut uses_dec = [0_u8; 1];
    let mut vals_dec = [0.0_f64; 1];
    assert_eq!(
        decode(
            &[],
            0,
            None::<&mut [u8]>,
            1,
            2,
            2,
            1,
            DataType::UChar,
            dst.as_mut_slice(),
            NoDataOut::<u8, f64>::default(),
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode(
            &b_close,
            0,
            None::<&mut [u8]>,
            2,
            2,
            1,
            1,
            DataType::Char,
            dst.as_mut_slice(),
            NoDataOut { uses_no_data: Some(&mut uses_dec), no_data_values: Some(&mut vals_dec) },
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode_to_double(
            &b_close,
            0,
            None::<&mut [u8]>,
            1,
            2,
            1,
            1,
            dst.as_mut_slice(),
            NoDataOut::<u8, f64>::default(),
        ),
        Err(ErrCode::Failed)
    );
}

#[test]
fn codec_edge_branches_v5_v6_nodata_and_decode_checks() {
    // 1. v5: version 0 -> WrongParam; multi-band masked NaN on band 1 (`caller_mask` + `masks_differ`).
    let f32_2b: Vec<u8> = [1.0_f32, 2.0, 3.0, 4.0, 5.0, f32::NAN, 7.0, 8.0]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    let p_v5 = EncodeParams {
        version: 5,
        dt: DataType::Float,
        n_depth: 1,
        n_cols: 2,
        n_rows: 2,
        n_bands: 2,
        n_masks: 2,
        max_z_err: 0.0,
    };
    assert_eq!(
        compute_compressed_size(
            &f32_2b,
            EncodeParams { version: 0, ..p_v5 },
            Some(&[1; 8]),
            NoDataIn::default()
        ),
        Err(ErrCode::WrongParam)
    );
    let b_v5 =
        round_trip_bytes(&f32_2b, p_v5, Some(&[1, 1, 1, 1, 1, 1, 1, 0]), NoDataIn::default());
    let mut dec_m = [0u8; 8];
    let mut dec_d = [0u8; 32];
    decode(
        &b_v5,
        2,
        Some(dec_m.as_mut_slice()),
        1,
        2,
        2,
        2,
        DataType::Float,
        dec_d.as_mut_slice(),
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(dec_m, [1, 1, 1, 1, 1, 0, 1, 0]);

    assert_eq!(get_blob_info(&b_v5).unwrap().n_masks, 2);

    // Multi-band v6 with n_masks = 0 hits caller_mask_ref(0, ...).
    let b_v6_2b_nomask = round_trip_bytes(
        &[1_u8, 2, 3, 4, 5, 6, 7, 8],
        EncodeParams { version: 6, dt: DataType::UChar, n_bands: 2, n_masks: 0, ..p_v5 },
        None,
        NoDataIn::default(),
    );
    assert_eq!(get_blob_info(&b_v6_2b_nomask).unwrap().n_masks, 0);

    // 2. v6: vals.len() < n_bands with nonzero uses_no_data -> WrongParam.
    assert_eq!(
        compute_compressed_size(
            &[1_u8, 2, 3, 4],
            EncodeParams { version: 6, dt: DataType::UChar, n_bands: 1, n_masks: 0, ..p_v5 },
            None,
            NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[]) }
        ),
        Err(ErrCode::WrongParam)
    );

    // 3. integer filter_no_data_int_typed edge paths (mask skip, all-invalid, close noData, lossless_lo, lossless_hi).
    let p_i8_2d = EncodeParams {
        version: 6,
        dt: DataType::Char,
        n_depth: 2,
        n_cols: 2,
        n_rows: 2,
        n_bands: 1,
        n_masks: 1,
        max_z_err: 2.0,
    };
    let mask_skip = [0_u8, 1, 1, 1];
    // px0 masked; px1 all noData (120,120); px2 mixed (-127, 120); px3 valid (-127, 10) -> lossless_lo = -128.
    let i8_lo: Vec<u8> =
        [0_i8, 0, 120, 120, -127, 120, -127, 10].iter().map(|&v| v as u8).collect();
    let b_lo = round_trip_bytes(
        &i8_lo,
        p_i8_2d,
        Some(&mask_skip),
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[120.0]) },
    );
    assert_eq!(get_blob_info(&b_lo).unwrap().max_z_error, 0.5);

    // min_val == -128 -> lossless_lo < -128, picks lossless_hi = max_val + 1 = 11 < 120.
    let i8_hi: Vec<u8> =
        [0_i8, 0, 120, 120, -128, 120, -128, 10].iter().map(|&v| v as u8).collect();
    let b_hi = round_trip_bytes(
        &i8_hi,
        p_i8_2d,
        Some(&mask_skip),
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[120.0]) },
    );
    assert_eq!(get_blob_info(&b_hi).unwrap().n_uses_no_data_value, 1);

    // Close-to-range integer noData -> falls back to maxZErr = 0.5 without remapping.
    let i8_close: Vec<u8> = [0_i8, 1, 2, 5, 3, 4, 6, 7].iter().map(|&v| v as u8).collect();
    let b_nd_close = round_trip_bytes(
        &i8_close,
        EncodeParams { n_masks: 0, ..p_i8_2d },
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[5.0]) },
    );
    assert_eq!(get_blob_info(&b_nd_close).unwrap().max_z_error, 0.5);

    // 4. Float FilterNoDataAndNaN: all-int noData remap + mixed NaN replacement + all-NaN + extreme min fallback.
    let f_all_int: Vec<u8> = [f32::NAN, 10.0, f32::NAN, f32::NAN, -99.0, 12.0, 20.0, 30.0]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    let p_f2 = EncodeParams {
        version: 6,
        dt: DataType::Float,
        n_depth: 2,
        n_cols: 2,
        n_rows: 2,
        n_bands: 1,
        n_masks: 0,
        max_z_err: 2.0,
    };
    let b_all_int = round_trip_bytes(
        &f_all_int,
        p_f2,
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[-99.0]) },
    );
    assert_eq!(get_blob_info(&b_all_int).unwrap().n_uses_no_data_value, 1);

    // n_depth=1 all-NaN tile + masked NaN -> min_val = 0, max_z_err = 0.
    let f_all_nan: Vec<u8> = [f32::NAN; 4].iter().flat_map(|v| v.to_le_bytes()).collect();
    let p_f1 = EncodeParams { n_depth: 1, ..p_f2 };
    let b_empty_f = round_trip_bytes(&f_all_nan, p_f1, None, NoDataIn::default());
    assert_eq!(get_blob_info(&b_empty_f).unwrap().num_valid_pixel, 0);

    // Float min_val == -f32::MAX forces find_new_no_data_below_valid_min -> None and lossless fallback.
    let f_extreme: Vec<u8> = [-f32::MAX, 1.0e10, 0.0, 1.0, 2.0, 3.0, 4.0, 5.0]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    let b_ext = round_trip_bytes(
        &f_extreme,
        p_f2,
        None,
        NoDataIn { uses_no_data: Some(&[1]), no_data_values: Some(&[1.0e10]) },
    );
    assert_eq!(get_blob_info(&b_ext).unwrap().max_z_error, 0.0);

    // 5. decode & decode_to_double defensive param/info checks.
    let mut small = [0u8; 2];
    let mut small_mask = [0u8; 1];
    let mut full = [0u8; 256];
    let mut full_mask = [0u8; 64];
    assert_eq!(
        decode(
            &b_lo,
            0,
            None::<&mut [u8]>,
            2,
            2,
            2,
            1,
            DataType::Char,
            small.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode(
            &b_lo,
            1,
            Some(small_mask.as_mut_slice()),
            2,
            2,
            2,
            1,
            DataType::Char,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode(
            &b_lo,
            0,
            None::<&mut [u8]>,
            2,
            2,
            2,
            1,
            DataType::Char,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode_to_double(
            &[],
            0,
            None::<&mut [u8]>,
            1,
            1,
            1,
            1,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    let info_lo = get_blob_info(&b_lo).unwrap();
    assert_eq!(
        decode_to_double_with_info(
            &[],
            &info_lo,
            1,
            Some(full_mask.as_mut_slice()),
            2,
            2,
            2,
            1,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode_to_double_with_info(
            &b_lo,
            &info_lo,
            2,
            Some(full_mask.as_mut_slice()),
            2,
            2,
            2,
            1,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode_to_double_with_info(
            &b_lo,
            &info_lo,
            1,
            Some(full_mask.as_mut_slice()),
            2,
            2,
            2,
            1,
            small.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode_to_double_with_info(
            &b_lo,
            &info_lo,
            1,
            Some(small_mask.as_mut_slice()),
            2,
            2,
            2,
            1,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        decode_to_double_with_info(
            &b_lo,
            &info_lo,
            0,
            None::<&mut [u8]>,
            2,
            2,
            2,
            1,
            full.as_mut_slice(),
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::WrongParam)
    );

    // 6. M2 single-pass get_data_ranges truncated-blob precedence (HasNoData / BufferTooSmall before Failed).
    let trunc_lo = &b_lo[..b_lo.len() - 1];
    let mut r_min = [0.0f64; 4];
    let mut r_max = [0.0f64; 4];
    assert_eq!(get_data_ranges(trunc_lo, 2, 1, &mut r_min, &mut r_max), Err(ErrCode::HasNoData));
    assert_eq!(
        get_data_ranges(trunc_lo, 1, 1, &mut r_min, &mut r_max),
        Err(ErrCode::BufferTooSmall)
    );

    // 7. LERC2 v0 header rejected cleanly with Failed on decode_to_double_with_info, plus untouched tail.
    let mut v0_hdr = Vec::with_capacity(62);
    v0_hdr.extend_from_slice(b"Lerc2 ");
    for w in [0_i32, 30_000, 20_000, 0, 8, 62, 0] {
        v0_hdr.extend_from_slice(&w.to_le_bytes());
    }
    for f in [0.0_f64, 0.0, 0.0] {
        v0_hdr.extend_from_slice(&f.to_le_bytes());
    }
    v0_hdr.extend_from_slice(&0_i32.to_le_bytes());
    let info_v0 = get_blob_info(&v0_hdr).unwrap();
    assert_eq!(info_v0.version, 0);
    struct HugeLenSink(usize);
    impl crate::limits::ByteSink for HugeLenSink {
        type Byte = u8;
        fn len(&self) -> usize {
            self.0
        }
        fn as_write_bytes_mut(&mut self) -> &mut [u8] {
            &mut []
        }
        fn with_zeroed_range<R>(
            &mut self,
            _range: core::ops::Range<usize>,
            _f: impl FnOnce(&mut [u8]) -> LercResult<R>,
        ) -> LercResult<R> {
            Err(ErrCode::Failed)
        }
        fn with_prefix_and_zeroed_tail<R>(
            &mut self,
            _tail_offset: usize,
            _tail_len: usize,
            _f: impl FnOnce(&mut [u8], &mut [u8]) -> LercResult<R>,
        ) -> LercResult<R> {
            Err(ErrCode::Failed)
        }
        fn copy_from_slice_at(&mut self, _offset: usize, _src: &[u8]) -> LercResult<()> {
            Err(ErrCode::Failed)
        }
        fn zero_range(&mut self, _range: core::ops::Range<usize>) -> LercResult<()> {
            Err(ErrCode::Failed)
        }
    }
    let mut huge = HugeLenSink(usize::MAX);
    assert_eq!(
        decode_to_double_with_info(
            &v0_hdr,
            &info_v0,
            0,
            None::<&mut HugeLenSink>,
            1,
            20_000,
            30_000,
            1,
            &mut huge,
            NoDataOut::<u8, f64>::default()
        ),
        Err(ErrCode::Failed)
    );
    let b_u8_1 = round_trip_bytes(
        &[10u8, 20, 30, 40],
        EncodeParams {
            version: 6,
            dt: DataType::UChar,
            n_depth: 1,
            n_cols: 2,
            n_rows: 2,
            n_bands: 1,
            n_masks: 0,
            max_z_err: 0.0,
        },
        None,
        NoDataIn::default(),
    );
    let mut dbl_plus_tail = [0xCCu8; 40];
    decode_to_double(
        &b_u8_1,
        0,
        None::<&mut [u8]>,
        1,
        2,
        2,
        1,
        &mut dbl_plus_tail,
        NoDataOut::<u8, f64>::default(),
    )
    .unwrap();
    assert_eq!(&dbl_plus_tail[32..40], &[0xCCu8; 8]);
}

#[test]
fn decode_mismatched_dims_and_dt_never_zeroes_or_overflows_tight_dst() {
    let src: [i32; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let mut src_bytes = [0u8; 64];
    for (dst, val) in src_bytes.as_chunks_mut::<4>().0.iter_mut().zip(src) {
        dst.copy_from_slice(&val.to_le_bytes());
    }
    let blob = round_trip_bytes(
        &src_bytes,
        EncodeParams {
            version: 6,
            dt: DataType::Int,
            n_depth: 1,
            n_cols: 4,
            n_rows: 4,
            n_bands: 1,
            n_masks: 0,
            max_z_err: 0.5,
        },
        None,
        NoDataIn::default(),
    );

    // Caller allocates 128 bytes for `n_depth=2`, yet sentinel bytes must remain untouched on error.
    let mut sentinel_dst = vec![0xAAu8; 128];
    assert_eq!(
        decode(
            &blob,
            0,
            None::<&mut [u8]>,
            2,
            4,
            4,
            1,
            DataType::Int,
            sentinel_dst.as_mut_slice(),
            NoDataOut::<u8, f64>::default(),
        ),
        Err(ErrCode::Failed)
    );
    assert!(sentinel_dst.iter().all(|&b| b == 0xAA));

    let mut sentinel_dt = vec![0xBBu8; 128];
    assert_eq!(
        decode(
            &blob,
            0,
            None::<&mut [u8]>,
            1,
            4,
            4,
            1,
            DataType::Double,
            sentinel_dt.as_mut_slice(),
            NoDataOut::<u8, f64>::default(),
        ),
        Err(ErrCode::WrongParam)
    );
    assert!(sentinel_dt.iter().all(|&b| b == 0xBB));
}

#[test]
fn codec_internal_helper_guard_paths() {
    assert_eq!(check_for_nan_chunks::<4>(&[0u8; 4], 1, 2, None, |_| false), Err(ErrCode::Failed));
    assert_eq!(
        check_for_nan_chunks::<4>(&[0u8; 8], 1, 2, Some(&[1]), |_| false),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        replace_nan_values(&mut [0u8; 4], &mut [1], DataType::UChar, 1, 1),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        replace_nan_chunks::<4>(&mut [0u8; 4], &mut [1, 1], 1, 2, |_| false, [0; 4]),
        Err(ErrCode::Failed)
    );
    assert!(matches!(
        filter_no_data_int(&mut [0u8; 4], &mut [1], DataType::Float, 1, &mut 0.5, &mut 0.0),
        Err(ErrCode::Failed)
    ));
    assert!(matches!(
        scan_float_no_nan(&[0u8; 4], None, DataType::UChar, 1, 1, &mut 0.5),
        Err(ErrCode::Failed)
    ));
    assert!(matches!(
        scan_float_no_nan_typed::<f32, 4>(&[0u8; 3], None, 1, 1, &mut 0.5),
        Err(ErrCode::Failed)
    ));
    assert!(matches!(
        scan_float_no_nan_typed::<f32, 4>(&[0u8; 8], Some(&[1]), 1, 2, &mut 0.5),
        Err(ErrCode::Failed)
    ));
    assert!(matches!(
        filter_no_data_and_nan_typed::<f32, 4>(
            &mut [0u8; 3],
            &mut [1],
            1,
            &mut 0.5,
            false,
            &mut 0.0
        ),
        Err(ErrCode::Failed)
    ));

    assert_eq!(
        prepare_4d_nodata_out(&mut NoDataOut::<u8, f64>::default(), 1),
        Err(ErrCode::HasNoData)
    );
    let mut u1 = [0u8; 1];
    let mut f1 = [0.0f64; 1];
    assert_eq!(
        prepare_4d_nodata_out(
            &mut NoDataOut { uses_no_data: Some(&mut u1), no_data_values: Some(&mut f1) },
            2
        ),
        Err(ErrCode::HasNoData)
    );

    let blob = round_trip_bytes(
        &[1u8, 2, 3, 4],
        EncodeParams {
            version: 6,
            dt: DataType::UChar,
            n_depth: 1,
            n_cols: 2,
            n_rows: 2,
            n_bands: 1,
            n_masks: 0,
            max_z_err: 0.0,
        },
        None,
        NoDataIn::default(),
    );
    assert_eq!(
        check_next_lerc2_band_header(&ByteReader::new(&blob), 1, 3, 2, DataType::UChar),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        check_next_lerc2_band_header(&ByteReader::new(&blob), 1, 2, 2, DataType::Int),
        Err(ErrCode::WrongParam)
    );
}
