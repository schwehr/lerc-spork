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
use crate::lerc2::decode::Lerc2Decoder;
use crate::lerc2::ranges::get_blob_info;
use crate::limits::{abs_f64, ByteReader};
use crate::test_util::sha256_hex;

fn reencode_from_decoded_bands(blob: &[u8]) -> LercResult<Vec<u8>> {
    let info = get_blob_info(blob, None)?;
    let n_pix = (info.n_cols as usize) * (info.n_rows as usize);
    let n_bands = info.n_bands as usize;
    let band_bytes = n_pix * (info.n_depth as usize) * info.dt.size_bytes();

    let mut decoder = Lerc2Decoder::new();
    let mut encoder = Lerc2Encoder::new();
    encoder.set_encoder_to_old_version(info.version)?;

    let mut out = Vec::new();
    let mut offset = 0usize;
    let mut prev_mask_packed: Option<Vec<u8>> = None;

    for _band in 0..n_bands {
        let slice = blob.get(offset..).ok_or(ErrCode::Failed)?;
        let mut reader = ByteReader::new(slice);
        let mut decoded = vec![0u8; band_bytes];
        let hdr = decoder.decode_band_bytes(&mut reader, info.dt, &mut decoded, None)?;

        let cur_mask_bytes = decoder.bit_mask().as_bytes().to_vec();
        let encode_mask = match prev_mask_packed {
            None => true,
            Some(ref prev) => prev != &cur_mask_bytes,
        };
        if encode_mask {
            let mask_arg = if hdr.num_valid_pixel == info.n_cols * info.n_rows {
                None
            } else {
                Some(decoder.bit_mask())
            };
            encoder.set(hdr.n_depth, hdr.n_cols, hdr.n_rows, mask_arg)?;
        }
        prev_mask_packed = Some(cur_mask_bytes);

        if hdr.version >= 6 {
            encoder.set_no_data_values(
                hdr.pass_no_data_values != 0,
                hdr.no_data_val,
                hdr.no_data_val_orig,
            )?;
            encoder.set_num_blobs_more_to_come(hdr.n_blobs_more)?;
            encoder.set_is_all_int(hdr.is_int != 0)?;
        }

        let needed = encoder.compute_num_bytes_needed_to_write(
            &decoded,
            hdr.dt,
            hdr.max_z_error,
            encode_mask,
        )?;
        let written = encoder.encode(&decoded, hdr.dt, &mut out)?;
        assert_eq!(written, needed);

        offset += hdr.blob_size as usize;
    }

    Ok(out)
}

#[test]
fn lerc2_encoder_matches_cpp_fixtures_byte_for_byte() {
    let exact_cases: [(&str, &[u8]); 26] = [
        ("lerc2_v2_char_4x4", include_bytes!("../../testdata/valid/lerc2_v2_char_4x4.lerc")),
        (
            "lerc2_v2_uchar_huffman_20x20",
            include_bytes!("../../testdata/valid/lerc2_v2_uchar_huffman_20x20.lerc"),
        ),
        (
            "lerc2_v2_uchar_unmasked_delta_huffman_16x16",
            include_bytes!("../../testdata/valid/lerc2_v2_uchar_unmasked_delta_huffman_16x16.lerc"),
        ),
        (
            "lerc2_v3_short_masked_3x2",
            include_bytes!("../../testdata/valid/lerc2_v3_short_masked_3x2.lerc"),
        ),
        (
            "lerc2_v4_double_lossless_8x8",
            include_bytes!("../../testdata/valid/lerc2_v4_double_lossless_8x8.lerc"),
        ),
        (
            "lerc2_v4_float_lossy_nan_mask_17x19",
            include_bytes!("../../testdata/valid/lerc2_v4_float_lossy_nan_mask_17x19.lerc"),
        ),
        (
            "lerc2_v4_microblock_16_64x64",
            include_bytes!("../../testdata/valid/lerc2_v4_microblock_16_64x64.lerc"),
        ),
        (
            "lerc2_v4_uchar_2band_diff_masks_d2_4x4",
            include_bytes!("../../testdata/valid/lerc2_v4_uchar_2band_diff_masks_d2_4x4.lerc"),
        ),
        (
            "lerc2_v5_int_interdepth_delta_d3_8x8",
            include_bytes!("../../testdata/valid/lerc2_v5_int_interdepth_delta_d3_8x8.lerc"),
        ),
        (
            "lerc2_v5_ushort_lut_8x8",
            include_bytes!("../../testdata/valid/lerc2_v5_ushort_lut_8x8.lerc"),
        ),
        (
            "lerc2_v6_1x1_single_pixel",
            include_bytes!("../../testdata/valid/lerc2_v6_1x1_single_pixel.lerc"),
        ),
        (
            "lerc2_v6_4d_double_nodata_d2_2x2",
            include_bytes!("../../testdata/valid/lerc2_v6_4d_double_nodata_d2_2x2.lerc"),
        ),
        (
            "lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4",
            include_bytes!("../../testdata/valid/lerc2_v6_4d_float_mixed_nan_nodata_d2_4x4.lerc"),
        ),
        (
            "lerc2_v6_4d_int_mixed_nodata_d2_2x2",
            include_bytes!("../../testdata/valid/lerc2_v6_4d_int_mixed_nodata_d2_2x2.lerc"),
        ),
        (
            "lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4",
            include_bytes!(
                "../../testdata/valid/lerc2_v6_4d_multiband_mixed_nodata_d2_b2_4x4.lerc"
            ),
        ),
        (
            "lerc2_v6_all_constant_4x4",
            include_bytes!("../../testdata/valid/lerc2_v6_all_constant_4x4.lerc"),
        ),
        (
            "lerc2_v6_all_invalid_mask_4x4",
            include_bytes!("../../testdata/valid/lerc2_v6_all_invalid_mask_4x4.lerc"),
        ),
        (
            "lerc2_v6_char_delta_huffman_iem1_16x16",
            include_bytes!("../../testdata/valid/lerc2_v6_char_delta_huffman_iem1_16x16.lerc"),
        ),
        (
            "lerc2_v6_float_bisint_8x8",
            include_bytes!("../../testdata/valid/lerc2_v6_float_bisint_8x8.lerc"),
        ),
        (
            "lerc2_v6_int_d3_1band_4x4",
            include_bytes!("../../testdata/valid/lerc2_v6_int_d3_1band_4x4.lerc"),
        ),
        (
            "lerc2_v6_rle_long_mask_32x16",
            include_bytes!("../../testdata/valid/lerc2_v6_rle_long_mask_32x16.lerc"),
        ),
        (
            "lerc2_v6_shared_mask_3band_8x8",
            include_bytes!("../../testdata/valid/lerc2_v6_shared_mask_3band_8x8.lerc"),
        ),
        (
            "lerc2_v6_trailing_bytes_4x4",
            include_bytes!("../../testdata/valid/lerc2_v6_trailing_bytes_4x4.lerc"),
        ),
        (
            "lerc2_v6_uchar_delta_huffman_iem1_16x16",
            include_bytes!("../../testdata/valid/lerc2_v6_uchar_delta_huffman_iem1_16x16.lerc"),
        ),
        (
            "lerc2_v6_uchar_huffman_iem2_16x16",
            include_bytes!("../../testdata/valid/lerc2_v6_uchar_huffman_iem2_16x16.lerc"),
        ),
        (
            "lerc2_v6_uint_lossy_3x3",
            include_bytes!("../../testdata/valid/lerc2_v6_uint_lossy_3x3.lerc"),
        ),
    ];

    for (name, blob) in exact_cases {
        let info = get_blob_info(blob, None).unwrap();
        let encoded = reencode_from_decoded_bands(blob).expect(name);
        assert_eq!(encoded, &blob[..info.blob_size], "byte parity mismatch for {}", name);
    }
}

#[test]
fn lerc2_encoder_matches_fpl_cpp_fixtures() {
    let fpl_cases: [(&str, &[u8]); 8] = [
        (
            "lerc2_v6_fpl_double_no_encoding_32x32",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_double_no_encoding_32x32.lerc"),
        ),
        (
            "lerc2_v6_fpl_double_rows_cols_32x32",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_double_rows_cols_32x32.lerc"),
        ),
        (
            "lerc2_v6_fpl_float_delta1_64x64",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_delta1_64x64.lerc"),
        ),
        (
            "lerc2_v6_fpl_float_huffman_normal_64x64",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc"),
        ),
        (
            "lerc2_v6_fpl_float_multilevel_64x128",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_multilevel_64x128.lerc"),
        ),
        (
            "lerc2_v6_fpl_float_packbits_32x32",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_packbits_32x32.lerc"),
        ),
        (
            "lerc2_v6_fpl_float_rle_64x64",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_rle_64x64.lerc"),
        ),
        (
            "lerc2_v6_fpl_float_special_vals_d2_64x64",
            include_bytes!("../../testdata/valid/lerc2_v6_fpl_float_special_vals_d2_64x64.lerc"),
        ),
    ];

    for (name, blob) in fpl_cases {
        let info = get_blob_info(blob, None).unwrap();
        let encoded = reencode_from_decoded_bands(blob).expect(name);
        assert_eq!(encoded, &blob[..info.blob_size], "FPL byte parity mismatch for {}", name);
    }
}

#[test]
fn lerc2_encoder_matches_cpp_heuristic_goldens() {
    // 1. TryBitPlaneCompression (777.0) on 72x72 u16.
    let mut enc_bp = Lerc2Encoder::new();
    enc_bp.set(1, 72, 72, None).unwrap();
    let mut u16_bytes = Vec::with_capacity(72 * 72 * 2);
    let mut state: u32 = 1;
    for i in 0..(72 * 72) {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let noise = (((state >> 16) ^ (state >> 24)) as u16) & 0xF;
        let val = (((i / 4) & 0x3FF) as u16) << 4 | noise;
        u16_bytes.extend_from_slice(&val.to_le_bytes());
    }
    let sz_bp = enc_bp
        .compute_num_bytes_needed_to_write(&u16_bytes, DataType::UShort, 777.0, true)
        .unwrap();
    let mut out_bp = Vec::new();
    assert_eq!(enc_bp.encode(&u16_bytes, DataType::UShort, &mut out_bp).unwrap(), sz_bp);
    assert_eq!(out_bp.len(), 6112);
    assert_eq!(
        sha256_hex(&out_bp),
        "f2b2d083a740231e3e7fd7831118e08e4e3acf506ef70bcfd87fbcd2cd23c8d8"
    );

    // 2. TryRaiseMaxZError on %.2f 8x8 f32.
    let mut enc_raise = Lerc2Encoder::new();
    enc_raise.set(1, 8, 8, None).unwrap();
    let mut f32_2dp = Vec::with_capacity(64 * 4);
    for i in 0..64 {
        f32_2dp.extend_from_slice(&((i as f32) * 0.01 + 10.0).to_le_bytes());
    }
    let sz_raise =
        enc_raise.compute_num_bytes_needed_to_write(&f32_2dp, DataType::Float, 1e-5, true).unwrap();
    let mut out_raise = Vec::new();
    assert_eq!(enc_raise.encode(&f32_2dp, DataType::Float, &mut out_raise).unwrap(), sz_raise);
    assert_eq!(out_raise.len(), 155);
    assert_eq!(
        sha256_hex(&out_raise),
        "5e72c3c91cbe947898285bc237aaddeda21e4824e0bd539676e7614bf5878b43"
    );

    // 3. Masked lossy f32 quantization (16x8, max_z_error = 0.05).
    let mut bm = BitMask::try_new_all_valid(16, 8).unwrap();
    for i in (0..128).step_by(3) {
        bm.set_invalid(i);
    }
    let mut enc_masked = Lerc2Encoder::new();
    enc_masked.set(1, 16, 8, Some(&bm)).unwrap();
    let mut masked_f32 = Vec::with_capacity(128 * 4);
    for i in 0..128 {
        let v = if i % 3 == 0 { 9999.0_f32 } else { (i as f32) * 0.37 - 12.5 };
        masked_f32.extend_from_slice(&v.to_le_bytes());
    }
    let sz_m = enc_masked
        .compute_num_bytes_needed_to_write(&masked_f32, DataType::Float, 0.05, true)
        .unwrap();
    let mut out_m = Vec::new();
    assert_eq!(enc_masked.encode(&masked_f32, DataType::Float, &mut out_m).unwrap(), sz_m);
    assert_eq!(out_m.len(), 234);
    assert_eq!(
        sha256_hex(&out_m),
        "df5a7fec652bcdde8e5be5c17391bd60667d28aa0ac92a0f9f3aa87a8af8e7f8"
    );

    // 4. SetMinMax widened bounds (8x8 u16, 0..=1000).
    let mut enc_mm = Lerc2Encoder::new();
    enc_mm.set(1, 8, 8, None).unwrap();
    enc_mm.set_min_max(1, 0.0, 1000.0).unwrap();
    let mut mm_u16 = Vec::with_capacity(64 * 2);
    for i in 0..64u16 {
        mm_u16.extend_from_slice(&(10 + i).to_le_bytes());
    }
    let sz_mm =
        enc_mm.compute_num_bytes_needed_to_write(&mm_u16, DataType::UShort, 0.5, true).unwrap();
    let mut out_mm = Vec::new();
    assert_eq!(enc_mm.encode(&mm_u16, DataType::UShort, &mut out_mm).unwrap(), sz_mm);
    assert_eq!(out_mm.len(), 151);
    assert_eq!(
        sha256_hex(&out_mm),
        "9697d2e706ed3a183c9e73fe4f949beeec04f33ff53104bf4101e6117861d42a"
    );
}

#[test]
fn lerc2_encoder_round_trips_lossy_and_custom_microblock_fixtures() {
    let roundtrip_blobs: [(&str, &[u8]); 4] = [
        (
            "lerc2_v5_int_bitplane_drop_777_72x72",
            include_bytes!("../../testdata/valid/lerc2_v5_int_bitplane_drop_777_72x72.lerc"),
        ),
        (
            "lerc2_v4_microblock_1_4x4",
            include_bytes!("../../testdata/valid/lerc2_v4_microblock_1_4x4.lerc"),
        ),
        (
            "lerc2_v4_microblock_32_8x8",
            include_bytes!("../../testdata/valid/lerc2_v4_microblock_32_8x8.lerc"),
        ),
        (
            "lerc2_v6_float_lossy_3x2",
            include_bytes!("../../testdata/valid/lerc2_v6_float_lossy_3x2.lerc"),
        ),
    ];

    for (name, blob) in roundtrip_blobs {
        let encoded = reencode_from_decoded_bands(blob).expect(name);
        let orig_info = get_blob_info(blob, None).unwrap();
        let mut orig_dec = Lerc2Decoder::new();
        let mut rt_dec = Lerc2Decoder::new();
        let band_bytes = (orig_info.n_cols as usize)
            * (orig_info.n_rows as usize)
            * (orig_info.n_depth as usize)
            * orig_info.dt.size_bytes();

        let mut off_o = 0usize;
        let mut off_r = 0usize;
        for _ in 0..orig_info.n_bands {
            let mut buf_o = vec![0u8; band_bytes];
            let mut buf_r = vec![0u8; band_bytes];
            let ho = orig_dec
                .decode_band_bytes(
                    &mut ByteReader::new(&blob[off_o..]),
                    orig_info.dt,
                    &mut buf_o,
                    None,
                )
                .unwrap();
            let hr = rt_dec
                .decode_band_bytes(
                    &mut ByteReader::new(&encoded[off_r..]),
                    orig_info.dt,
                    &mut buf_r,
                    None,
                )
                .unwrap();
            assert_eq!(orig_dec.bit_mask().as_bytes(), rt_dec.bit_mask().as_bytes(), "{name}");
            let tol = ho.max_z_error + 1e-6;
            match orig_info.dt {
                DataType::UShort => {
                    for (a, b) in buf_o.as_chunks::<2>().0.iter().zip(buf_r.as_chunks::<2>().0) {
                        let va = f64::from(u16::from_le_bytes(*a));
                        let vb = f64::from(u16::from_le_bytes(*b));
                        assert!(abs_f64(va - vb) <= tol, "{name}: {va} vs {vb}");
                    }
                }
                DataType::UInt => {
                    for (a, b) in buf_o.as_chunks::<4>().0.iter().zip(buf_r.as_chunks::<4>().0) {
                        let va = f64::from(u32::from_le_bytes(*a));
                        let vb = f64::from(u32::from_le_bytes(*b));
                        assert!(abs_f64(va - vb) <= tol, "{name}: {va} vs {vb}");
                    }
                }
                DataType::Float => {
                    for (a, b) in buf_o.as_chunks::<4>().0.iter().zip(buf_r.as_chunks::<4>().0) {
                        let va = f64::from(f32::from_le_bytes(*a));
                        let vb = f64::from(f32::from_le_bytes(*b));
                        assert!(abs_f64(va - vb) <= tol, "{name}: {va} vs {vb}");
                    }
                }
                DataType::Double => {
                    for (a, b) in buf_o.as_chunks::<8>().0.iter().zip(buf_r.as_chunks::<8>().0) {
                        let va = f64::from_le_bytes(*a);
                        let vb = f64::from_le_bytes(*b);
                        assert!(abs_f64(va - vb) <= tol, "{name}: {va} vs {vb}");
                    }
                }
                _ => unreachable!(),
            }
            off_o += ho.blob_size as usize;
            off_r += hr.blob_size as usize;
        }
    }
}

#[test]
fn lerc2_encoder_bit_plane_compression_and_raise_max_z_error() {
    // 1. TryBitPlaneCompression on >= 5000 noisy LSB unsigned & signed datasets + last_plane_kept == 31.
    let mut enc = Lerc2Encoder::new();
    enc.set(1, 72, 72, None).unwrap();
    let mut u16_bytes = Vec::with_capacity(72 * 72 * 2);
    let mut state: u32 = 1;
    for i in 0..(72 * 72) {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let noise = (((state >> 16) ^ (state >> 24)) as u16) & 0xF;
        let val = (((i / 4) & 0x3FF) as u16) << 4 | noise;
        u16_bytes.extend_from_slice(&val.to_le_bytes());
    }
    let sz_777 =
        enc.compute_num_bytes_needed_to_write(&u16_bytes, DataType::UShort, 777.0, true).unwrap();
    assert_eq!(enc.header().max_z_error, 4.0);
    let mut out_777 = Vec::new();
    assert_eq!(enc.encode(&u16_bytes, DataType::UShort, &mut out_777).unwrap(), sz_777);

    // All 32 bits noisy on i32 (`last_plane_kept == 31`) safely clamps back to `0.5` without panic/UB.
    let mut enc_i32 = Lerc2Encoder::new();
    enc_i32.set(1, 72, 72, None).unwrap();
    let mut i32_bytes = Vec::with_capacity(72 * 72 * 4);
    for _ in 0..(72 * 72) {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        i32_bytes.extend_from_slice(&(state as i32).to_le_bytes());
    }
    enc_i32.compute_num_bytes_needed_to_write(&i32_bytes, DataType::Int, 777.0, true).unwrap();
    assert_eq!(enc_i32.header().max_z_error, 0.5);

    // Masked/multi-depth bit-plane path (>= 5000 pairs) vs small image (< 5000 pairs) fallback.
    let mut enc_d2 = Lerc2Encoder::new();
    let mut bm_72 = BitMask::try_new_all_valid(72, 72).unwrap();
    bm_72.set_invalid(0);
    enc_d2.set(2, 72, 72, Some(&bm_72)).unwrap();
    let mut state_d2: u32 = 2;
    let mut d2_i16 = Vec::with_capacity(72 * 72 * 2 * 2);
    for i in 0..(72 * 72 * 2) {
        state_d2 = state_d2.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let noise = (((state_d2 >> 16) ^ (state_d2 >> 24)) as i16) & 7;
        let v = (((i / 8) & 0xFF) as i16) << 3 | noise;
        d2_i16.extend_from_slice(&v.to_le_bytes());
    }
    enc_d2.compute_num_bytes_needed_to_write(&d2_i16, DataType::Short, 777.0, true).unwrap();
    assert_eq!(enc_d2.header().max_z_error, 2.0);

    // Low valid edge count with `cnt < 5000` despite `num_valid == 5000` (checkerboard mask -> 0 pairs!).
    let mut enc_checker = Lerc2Encoder::new();
    let mut bm_chk = BitMask::try_new_zeroed(100, 100).unwrap();
    for r in 0..100 {
        for c in 0..100 {
            if (r + c) % 2 == 0 {
                bm_chk.set_valid(r * 100 + c);
            }
        }
    }
    enc_checker.set(1, 100, 100, Some(&bm_chk)).unwrap();
    let dummy_chk = vec![0u8; 100 * 100];
    enc_checker.compute_num_bytes_needed_to_write(&dummy_chk, DataType::Char, 777.0, true).unwrap();
    assert_eq!(enc_checker.header().max_z_error, 0.5);

    // 2. TryRaiseMaxZError: %.2f f32 grid raised from 1e-5 -> 0.005, noisy f64 unraised, out-of-i32 unchanged.
    let mut enc_f = Lerc2Encoder::new();
    enc_f.set(1, 8, 8, None).unwrap();
    let mut f32_2dp = Vec::with_capacity(64 * 4);
    for i in 0..64 {
        let v = (i as f32) * 0.01 + 10.0;
        f32_2dp.extend_from_slice(&v.to_le_bytes());
    }
    enc_f.compute_num_bytes_needed_to_write(&f32_2dp, DataType::Float, 1e-5, true).unwrap();
    assert_eq!(enc_f.header().max_z_error, 0.005);

    let mut f32_noisy = f32_2dp;
    f32_noisy[0..4].copy_from_slice(&10.123_457_f32.to_le_bytes());
    enc_f.compute_num_bytes_needed_to_write(&f32_noisy, DataType::Float, 1e-5, true).unwrap();
    assert_eq!(enc_f.header().max_z_error, 1e-5);

    let mut big_f64 = vec![0u8; 64 * 8];
    for (idx, slot) in big_f64.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let val = 1e12 + (idx as f64) * 0.5;
        *slot = val.to_le_bytes();
    }
    enc_f.compute_num_bytes_needed_to_write(&big_f64, DataType::Double, 1e-5, true).unwrap();
    assert_eq!(enc_f.header().max_z_error, 0.25);

    // Exact integers encoded as f64 raise max_z_error to 0.5 (`z == z as i32` break).
    let mut int_f64 = vec![0u8; 64 * 8];
    for (idx, slot) in int_f64.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        *slot = (idx as f64).to_le_bytes();
    }
    enc_f.compute_num_bytes_needed_to_write(&int_f64, DataType::Double, 1e-5, true).unwrap();
    assert_eq!(enc_f.header().max_z_error, 0.5);

    // Masked/multi-depth TryRaiseMaxZError + ±Inf / > i32::MAX values.
    let mut bm_rm = BitMask::try_new_all_valid(8, 8).unwrap();
    bm_rm.set_invalid(0);
    enc_f.set(2, 8, 8, Some(&bm_rm)).unwrap();
    let mut f64_inf = vec![0u8; 64 * 2 * 8];
    for (idx, slot) in f64_inf.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let v = if idx < 2 {
            f64::INFINITY
        } else if idx == 2 {
            1e12 + 0.123_456_7
        } else {
            (idx as f64) * 0.25
        };
        *slot = v.to_le_bytes();
    }
    enc_f.compute_num_bytes_needed_to_write(&f64_inf, DataType::Double, 1e-4, true).unwrap();
    assert_eq!(enc_f.header().max_z_error, 1e-4);
}

#[test]
fn lerc2_encoder_error_paths_and_stale_state_hygiene() {
    let mut enc = Lerc2Encoder::default();
    assert_eq!(enc.set_encoder_to_old_version(1), Err(ErrCode::WrongParam));
    assert_eq!(enc.set_encoder_to_old_version(7), Err(ErrCode::WrongParam));
    enc.set(2, 4, 4, None).unwrap();
    assert_eq!(enc.set_encoder_to_old_version(3), Err(ErrCode::WrongParam));

    let mut enc_v3 = Lerc2Encoder::new();
    enc_v3.set_encoder_to_old_version(3).unwrap();
    assert_eq!(enc_v3.set(2, 4, 4, None), Err(ErrCode::Failed));
    assert_eq!(enc_v3.set_no_data_values(true, 1.0, 2.0), Err(ErrCode::Failed));
    assert_eq!(enc_v3.set_num_blobs_more_to_come(1), Err(ErrCode::Failed));
    assert_eq!(enc_v3.set_is_all_int(true), Err(ErrCode::Failed));

    assert_eq!(enc.set(1, 0, 4, None), Err(ErrCode::Failed));
    let wrong_bm = BitMask::try_new_all_valid(2, 2).unwrap();
    assert_eq!(enc.set(1, 4, 4, Some(&wrong_bm)), Err(ErrCode::Failed));

    assert_eq!(enc.set_min_max(2, 0.0, 1.0), Err(ErrCode::Failed));
    assert_eq!(enc.set_min_max(1, 5.0, 2.0), Err(ErrCode::Failed));
    assert_eq!(enc.set_min_max(1, f64::NAN, 1.0), Err(ErrCode::Failed));

    // SetMinMax constant and non-constant + `1 -> 2 -> 1` reuse clearing `min_max_set`.
    enc.set(1, 2, 2, None).unwrap();
    enc.set_min_max(1, 10.0, 10.0).unwrap();
    let sz_mm = enc
        .compute_num_bytes_needed_to_write(&[10, 10, 10, 10], DataType::UChar, 0.5, true)
        .unwrap();
    assert_eq!(enc.header().z_min, 10.0);
    let mut out_mm = Vec::new();
    assert_eq!(enc.encode(&[10, 10, 10, 10], DataType::UChar, &mut out_mm).unwrap(), sz_mm);
    enc.set(2, 2, 2, None).unwrap();
    let d2_const_bytes: [u8; 8] = [1, 2, 1, 2, 1, 2, 1, 2];
    let sz_pd =
        enc.compute_num_bytes_needed_to_write(&d2_const_bytes, DataType::UChar, 0.5, true).unwrap();
    let mut out_pd = Vec::new();
    assert_eq!(enc.encode(&d2_const_bytes, DataType::UChar, &mut out_pd).unwrap(), sz_pd);
    let mut pd_dec_buf = [0u8; 8];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_pd), DataType::UChar, &mut pd_dec_buf, None)
        .unwrap();
    assert_eq!(pd_dec_buf, d2_const_bytes);
    enc.set(1, 2, 2, None).unwrap();
    enc.compute_num_bytes_needed_to_write(&[1, 2, 3, 4], DataType::UChar, 0.5, true).unwrap();
    assert_eq!(enc.header().z_max, 4.0);

    // Failed `compute` or `set` clears cached plan so stale `encode` fails; matching `dt` with
    // wrong length fails at `encode`; partial output on error truncates `out` back to `start`.
    let mut enc_stale = Lerc2Encoder::new();
    enc_stale.set(1, 4, 4, None).unwrap();
    let c4x4 = [42.0_f32; 16];
    let c4x4_bytes: Vec<u8> = c4x4.iter().flat_map(|v| v.to_le_bytes()).collect();
    enc_stale.compute_num_bytes_needed_to_write(&c4x4_bytes, DataType::Float, 0.0, true).unwrap();
    assert_eq!(
        enc_stale.compute_num_bytes_needed_to_write(&c4x4_bytes, DataType::Float, 777.0, true),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        enc_stale.encode(&c4x4_bytes, DataType::Float, &mut Vec::new()),
        Err(ErrCode::Failed)
    );

    enc_stale.compute_num_bytes_needed_to_write(&c4x4_bytes, DataType::Float, 0.0, true).unwrap();
    assert_eq!(enc_stale.encode(&[0u8; 8], DataType::Float, &mut Vec::new()), Err(ErrCode::Failed));
    enc_stale.set(1, 8, 8, None).unwrap();
    assert_eq!(
        enc_stale.encode(&c4x4_bytes, DataType::Float, &mut Vec::new()),
        Err(ErrCode::Failed)
    );

    // Force an internal error mid-`encode_typed_inner` (`DeltaDeltaHuffman` with uninitialized
    // `self.fpl` planes) and assert pre-existing `out` prefix bytes remain untouched.
    enc_stale.set(1, 4, 4, None).unwrap();
    let d4x4 = [1.0_f32; 16];
    let d4x4_bytes: Vec<u8> = d4x4.iter().flat_map(|v| v.to_le_bytes()).collect();
    enc_stale.compute_num_bytes_needed_to_write(&d4x4_bytes, DataType::Float, 0.0, true).unwrap();
    let mut partial_out = vec![0xAA_u8; 5];
    enc_stale.image_encode_mode = ImageEncodeMode::DeltaDeltaHuffman;
    enc_stale.write_data_one_sweep = false;
    enc_stale.header.z_max = 2.0; // bypass const early exit to hit match DeltaDeltaHuffman
    assert_eq!(
        enc_stale.encode(&d4x4_bytes, DataType::Float, &mut partial_out),
        Err(ErrCode::Failed)
    );
    assert_eq!(partial_out, [0xAA_u8; 5]);

    assert_eq!(
        enc.compute_num_bytes_needed_to_write(&[1, 2, 3, 4], DataType::UChar, f64::NAN, true),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(
        enc.compute_num_bytes_needed_to_write(&[0u8; 2], DataType::UChar, 0.5, true),
        Err(ErrCode::WrongParam)
    );
    assert_eq!(enc.encode(&[1, 2, 3, 4], DataType::Short, &mut Vec::new()), Err(ErrCode::Failed));
    assert_eq!(
        Lerc2Encoder::new().encode(&[0u8; 1], DataType::UChar, &mut Vec::new()),
        Err(ErrCode::Failed)
    );
}

#[test]
fn lerc2_encoder_write_tile_const_zero_empty_wide_and_doubling() {
    // 1. `write_tile` const-zero tile AND masked-empty tile (`compr_flag | 2`) with `encode()`,
    // plus `encode_mask = false` reuse.
    let mut bm = BitMask::try_new_all_valid(16, 8).unwrap();
    for r in 0..8 {
        for c in 0..8 {
            bm.set_invalid(r * 16 + c);
        }
    }
    let mut empty_plus_const = Vec::with_capacity(16 * 8 * 4);
    for r in 0..8 {
        for c in 0..16 {
            let v: i32 = if c >= 8 {
                if (r + c) % 2 == 0 {
                    1000
                } else {
                    1001
                }
            } else {
                99
            };
            empty_plus_const.extend_from_slice(&v.to_le_bytes());
        }
    }
    let mut enc_e = Lerc2Encoder::new();
    enc_e.set(1, 16, 8, Some(&bm)).unwrap();
    let sz_e = enc_e
        .compute_num_bytes_needed_to_write(&empty_plus_const, DataType::Int, 0.5, true)
        .unwrap();
    assert!(!enc_e.write_data_one_sweep);
    let mut out_e = Vec::new();
    assert_eq!(enc_e.encode(&empty_plus_const, DataType::Int, &mut out_e).unwrap(), sz_e);
    let mut dec_e = vec![0u8; empty_plus_const.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_e), DataType::Int, &mut dec_e, None)
        .unwrap();
    for (idx, chunk) in dec_e.as_chunks::<4>().0.iter().enumerate() {
        let expected = if idx % 16 >= 8 {
            if ((idx / 16) + (idx % 16)) % 2 == 0 {
                1000
            } else {
                1001
            }
        } else {
            0
        };
        assert_eq!(i32::from_le_bytes(*chunk), expected);
    }

    // Const-zero 8x8 tile beside 1-bit 8x8 tile (all valid -> hits `z_min == 0.0 && z_max == 0.0`).
    let mut zero_plus_bits = Vec::with_capacity(16 * 8 * 4);
    for r in 0..8 {
        for c in 0..16 {
            let v: i32 = if c >= 8 {
                if (r + c) % 2 == 0 {
                    1000
                } else {
                    1001
                }
            } else {
                0
            };
            zero_plus_bits.extend_from_slice(&v.to_le_bytes());
        }
    }
    enc_e.set(1, 16, 8, None).unwrap();
    let sz_z = enc_e
        .compute_num_bytes_needed_to_write(&zero_plus_bits, DataType::Int, 0.5, false)
        .unwrap();
    assert!(!enc_e.write_data_one_sweep);
    let mut out_z = Vec::new();
    assert_eq!(enc_e.encode(&zero_plus_bits, DataType::Int, &mut out_z).unwrap(), sz_z);
    let mut dec_z = vec![0u8; zero_plus_bits.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_z), DataType::Int, &mut dec_z, None)
        .unwrap();
    assert_eq!(dec_z, zero_plus_bits);

    // 2. 16x16 doubling reverting to 8x8 (`UShort`, 16x8).
    let mut enc_rev = Lerc2Encoder::new();
    enc_rev.set(1, 16, 8, None).unwrap();
    let mut rev_u16 = Vec::with_capacity(16 * 8 * 2);
    for r in 0..8 {
        for c in 0..16 {
            let v: u16 = if c >= 8 {
                if (r + c) % 2 == 0 {
                    1000
                } else {
                    1001
                }
            } else {
                0
            };
            rev_u16.extend_from_slice(&v.to_le_bytes());
        }
    }
    let sz_rev =
        enc_rev.compute_num_bytes_needed_to_write(&rev_u16, DataType::UShort, 0.5, true).unwrap();
    assert_eq!(enc_rev.header().micro_block_size, 8);
    let mut out_rev = Vec::new();
    assert_eq!(enc_rev.encode(&rev_u16, DataType::UShort, &mut out_rev).unwrap(), sz_rev);

    // 3. 16x16 doubling overriding Huffman on sparse 32x32 `u8` (16x16 1-bit quadrant + zeros).
    let mut sparse_u8 = vec![0_u8; 32 * 32];
    for r in 0..16usize {
        for c in 0..16usize {
            sparse_u8[r * 32 + c] = u8::from((r + c) % 2 == 0);
        }
    }
    let mut enc_dbl = Lerc2Encoder::new();
    enc_dbl.set(1, 32, 32, None).unwrap();
    let sz_dbl =
        enc_dbl.compute_num_bytes_needed_to_write(&sparse_u8, DataType::UChar, 0.5, true).unwrap();
    assert_eq!(enc_dbl.header().micro_block_size, 16);
    assert_eq!(enc_dbl.image_encode_mode, ImageEncodeMode::Tiling);
    let mut out_dbl = Vec::new();
    assert_eq!(enc_dbl.encode(&sparse_u8, DataType::UChar, &mut out_dbl).unwrap(), sz_dbl);
    let mut dec_dbl = vec![0_u8; 32 * 32];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_dbl), DataType::UChar, &mut dec_dbl, None)
        .unwrap();
    assert_eq!(dec_dbl, sparse_u8);

    // 4. Wide image `n_cols = 136 > 128` (`j0 >= 128` wraparound in `(j0 >> 3) & 15`).
    let mut wide_u16 = Vec::with_capacity(136 * 8 * 2);
    for r in 0..8u16 {
        for c in 0..136u16 {
            wide_u16.extend_from_slice(&(if c >= 128 { r + c } else { 0 }).to_le_bytes());
        }
    }
    let mut enc_w = Lerc2Encoder::new();
    enc_w.set(1, 136, 8, None).unwrap();
    let sz_w =
        enc_w.compute_num_bytes_needed_to_write(&wide_u16, DataType::UShort, 0.5, true).unwrap();
    let mut out_w = Vec::new();
    assert_eq!(enc_w.encode(&wide_u16, DataType::UShort, &mut out_w).unwrap(), sz_w);
    let mut dec_w = vec![0u8; wide_u16.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_w), DataType::UShort, &mut dec_w, None)
        .unwrap();
    assert_eq!(dec_w, wide_u16);

    // 5. Nonzero constant tile + RawBinary tile with `max_z_error = 0.0` for Float and Double.
    for dt in [DataType::Float, DataType::Double] {
        let mut enc_raw = Lerc2Encoder::new();
        enc_raw.set(1, 16, 8, None).unwrap();
        let mut raw_bytes = Vec::new();
        for r in 0..8usize {
            for c in 0..16usize {
                let v = if c < 8 { 7.25_f64 } else { 1.0 + (r * 16 + c) as f64 * 0.125 };
                if dt == DataType::Float {
                    raw_bytes.extend_from_slice(&(v as f32).to_le_bytes());
                } else {
                    raw_bytes.extend_from_slice(&v.to_le_bytes());
                }
            }
        }
        let sz = enc_raw.compute_num_bytes_needed_to_write(&raw_bytes, dt, 0.0, true).unwrap();
        let mut out_raw = Vec::new();
        assert_eq!(enc_raw.encode(&raw_bytes, dt, &mut out_raw).unwrap(), sz);
        let mut dec_raw = vec![0u8; raw_bytes.len()];
        Lerc2Decoder::new()
            .decode_band_bytes(&mut ByteReader::new(&out_raw), dt, &mut dec_raw, None)
            .unwrap();
        assert_eq!(dec_raw, raw_bytes);
    }
}

#[test]
fn lerc2_encoder_uint_inter_depth_and_overflow_fallback() {
    // 1. `compute_diff_slice_int` overflow at BOTH element 0 and element > 0, verifying exact decode.
    for first_ovf in [true, false] {
        let mut enc_ovf = Lerc2Encoder::new();
        let mut bm_ovf = BitMask::try_new_zeroed(16, 8).unwrap();
        for i in 0..8 {
            for j in 0..8 {
                bm_ovf.set_valid(i * 16 + j);
            }
        }
        enc_ovf.set(2, 16, 8, Some(&bm_ovf)).unwrap();
        let mut ovf_bytes = vec![0u8; 16 * 8 * 2 * 4];
        for (idx, chunk) in ovf_bytes.as_chunks_mut::<8>().0.iter_mut().enumerate() {
            let (a, b) = if !first_ovf && idx == 0 {
                (0_i32, 0_i32)
            } else {
                (i32::MIN, if idx % 2 == 0 { i32::MAX } else { i32::MIN })
            };
            chunk[..4].copy_from_slice(&a.to_le_bytes());
            chunk[4..8].copy_from_slice(&b.to_le_bytes());
        }
        let sz_ovf = enc_ovf
            .compute_num_bytes_needed_to_write(&ovf_bytes, DataType::Int, 0.5, true)
            .unwrap();
        let mut out_ovf = Vec::new();
        assert_eq!(enc_ovf.encode(&ovf_bytes, DataType::Int, &mut out_ovf).unwrap(), sz_ovf);
        let mut dec_ovf = vec![0u8; ovf_bytes.len()];
        Lerc2Decoder::new()
            .decode_band_bytes(&mut ByteReader::new(&out_ovf), DataType::Int, &mut dec_ovf, None)
            .unwrap();
        for k in 0..(16 * 8) {
            if bm_ovf.is_valid(k) {
                assert_eq!(dec_ovf[k * 8..(k + 1) * 8], ovf_bytes[k * 8..(k + 1) * 8], "pixel {k}");
            }
        }
    }

    // 2. C++ edge cases (`DT_UInt` inter-depth diff straddling 2^31 and
    // `DT_UInt` decreasing multi-depth with `try_lut_diff == true`).
    let mut enc_u32 = Lerc2Encoder::new();
    enc_u32.set(2, 8, 8, None).unwrap();
    let mut straddle = Vec::with_capacity(64 * 2 * 4);
    let mut decreasing = Vec::with_capacity(64 * 2 * 4);
    for idx in 0..64u32 {
        straddle.extend_from_slice(&100_u32.to_le_bytes());
        straddle.extend_from_slice(&(0x8000_0100_u32 + (idx % 4)).to_le_bytes());

        decreasing.extend_from_slice(&(10_000_u32 + idx * 10).to_le_bytes());
        let d1 = if idx < 60 { 9_000_u32 + idx * 10 } else { 5_000_u32 + idx };
        decreasing.extend_from_slice(&d1.to_le_bytes());
    }
    for case in [&straddle, &decreasing] {
        let sz =
            enc_u32.compute_num_bytes_needed_to_write(case, DataType::UInt, 0.5, true).unwrap();
        let mut out = Vec::new();
        assert_eq!(enc_u32.encode(case, DataType::UInt, &mut out).unwrap(), sz);
        let mut dec = vec![0u8; case.len()];
        Lerc2Decoder::new()
            .decode_band_bytes(&mut ByteReader::new(&out), DataType::UInt, &mut dec, None)
            .unwrap();
        assert_eq!(&dec, case);
    }

    // 3. Increasing inter-depth differences (`z_max` update + decode check).
    let mut enc_diff = Lerc2Encoder::new();
    enc_diff.set(2, 4, 4, None).unwrap();
    let mut diff_i32 = Vec::with_capacity(4 * 4 * 2 * 4);
    for idx in 0..16i32 {
        diff_i32.extend_from_slice(&(100i32).to_le_bytes());
        diff_i32.extend_from_slice(&(100i32 + (idx % 5)).to_le_bytes());
    }
    let sz_diff =
        enc_diff.compute_num_bytes_needed_to_write(&diff_i32, DataType::Int, 0.5, true).unwrap();
    let mut out_diff = Vec::new();
    assert_eq!(enc_diff.encode(&diff_i32, DataType::Int, &mut out_diff).unwrap(), sz_diff);
    let mut dec_diff = vec![0u8; diff_i32.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_diff), DataType::Int, &mut dec_diff, None)
        .unwrap();
    assert_eq!(dec_diff, diff_i32);
}

#[test]
fn lerc2_encoder_bitplane_and_huffman_edge_variants() {
    // 1. `u8`, `i8`, `u32` bitplane compression + `< 5000` fallback + non-adjacent cut reset.
    let mut enc_bp = Lerc2Encoder::new();
    enc_bp.set(1, 72, 72, None).unwrap();
    let mut st: u32 = 1;
    let mut u8_72 = Vec::with_capacity(72 * 72);
    for i in 0..(72 * 72) {
        st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let noise = (((st >> 16) ^ (st >> 24)) as u8) & 1;
        u8_72.push((((i / 4) & 0x3F) as u8) << 1 | noise);
    }
    enc_bp.compute_num_bytes_needed_to_write(&u8_72, DataType::UChar, 777.0, true).unwrap();
    assert_eq!(enc_bp.header().max_z_error, 0.5);
    let i8_72: Vec<u8> = u8_72.iter().map(|&b| b ^ 0x40).collect();
    enc_bp.compute_num_bytes_needed_to_write(&i8_72, DataType::Char, 777.0, true).unwrap();
    assert_eq!(enc_bp.header().max_z_error, 0.5);

    let mut u32_72 = Vec::with_capacity(72 * 72 * 4);
    let mut st32: u32 = 1;
    for i in 0..(72 * 72) {
        st32 = st32.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let noise = ((st32 >> 16) ^ (st32 >> 24)) & 0xF;
        u32_72.extend_from_slice(&(((((i as u32) / 4) & 0x3FF) << 4) | noise).to_le_bytes());
    }
    let sz_u32 =
        enc_bp.compute_num_bytes_needed_to_write(&u32_72, DataType::UInt, 777.0, true).unwrap();
    assert_eq!(enc_bp.header().max_z_error, 4.0);
    let mut out_u32 = Vec::new();
    assert_eq!(enc_bp.encode(&u32_72, DataType::UInt, &mut out_u32).unwrap(), sz_u32);

    let mut enc_small_bp = Lerc2Encoder::new();
    enc_small_bp.set(1, 4, 4, None).unwrap();
    enc_small_bp
        .compute_num_bytes_needed_to_write(&[0u8; 32], DataType::UShort, 777.0, true)
        .unwrap();
    assert_eq!(enc_small_bp.header().max_z_error, 0.5);

    let mut enc_reset = Lerc2Encoder::new();
    enc_reset.set(1, 72, 72, None).unwrap();
    let mut st_r: u32 = 6;
    let mut reset_u16 = Vec::with_capacity(72 * 72 * 2);
    for _ in 0..(72 * 72) {
        st_r = st_r.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        let hi_bit = (((st_r >> 24) & 1) as u16) << 5; // bit 5 noisy, bit 4 always 0
        let lo_bits = (((st_r >> 16) ^ (st_r >> 20)) as u16) & 0x3; // bits 0..=1 noisy
        reset_u16.extend_from_slice(&(hi_bit | lo_bits).to_le_bytes());
    }
    enc_reset.compute_num_bytes_needed_to_write(&reset_u16, DataType::UShort, 777.0, true).unwrap();
    assert_eq!(enc_reset.header().max_z_error, 1.0);

    // 2. Masked `ImageEncodeMode::Huffman` + decode equality verification.
    let mut enc_hm = Lerc2Encoder::new();
    let mut bm_hm = BitMask::try_new_all_valid(16, 16).unwrap();
    bm_hm.set_invalid(0);
    enc_hm.set(1, 16, 16, Some(&bm_hm)).unwrap();
    let mut hm_bytes = vec![10_u8; 16 * 16];
    for (idx, b) in hm_bytes.iter_mut().enumerate() {
        *b = match idx % 4 {
            0 => 10,
            1 => 200,
            2 => 50,
            _ => 10,
        };
    }
    let sz_hm =
        enc_hm.compute_num_bytes_needed_to_write(&hm_bytes, DataType::UChar, 0.5, true).unwrap();
    assert_eq!(enc_hm.image_encode_mode, ImageEncodeMode::Huffman);
    let mut out_hm = Vec::new();
    assert_eq!(enc_hm.encode(&hm_bytes, DataType::UChar, &mut out_hm).unwrap(), sz_hm);
    let mut dec_hm = vec![0_u8; hm_bytes.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_hm), DataType::UChar, &mut dec_hm, None)
        .unwrap();
    assert_eq!(dec_hm[1..], hm_bytes[1..]);

    // 3. Lossless Float where Tiling beats `0.9 * FPL` and true `16x16` doubling overriding FPL.
    let mut enc_flt_fb = Lerc2Encoder::new();
    enc_flt_fb.set(1, 32, 32, None).unwrap();
    let mut sparse_f32 = Vec::with_capacity(32 * 32 * 4);
    for r in 0..32usize {
        for c in 0..32usize {
            let v = if r < 8 && c < 8 { ((r * 8 + c) as f32) * 0.37 + 1.0 } else { 42.5_f32 };
            sparse_f32.extend_from_slice(&v.to_le_bytes());
        }
    }
    let sz_fb = enc_flt_fb
        .compute_num_bytes_needed_to_write(&sparse_f32, DataType::Float, 0.0, true)
        .unwrap();
    assert_eq!(enc_flt_fb.image_encode_mode, ImageEncodeMode::Tiling);
    let mut out_fb = Vec::new();
    assert_eq!(enc_flt_fb.encode(&sparse_f32, DataType::Float, &mut out_fb).unwrap(), sz_fb);
    let mut dec_fb = vec![0u8; sparse_f32.len()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(&out_fb), DataType::Float, &mut dec_fb, None)
        .unwrap();
    assert_eq!(dec_fb, sparse_f32);

    // True `16x16` doubling overriding FPL win (C++-verified 64x64 f32 witness: blob=136B, mb=16).
    let mut enc_16_override = Lerc2Encoder::new();
    enc_16_override.set(1, 64, 64, None).unwrap();
    let mut half_f32 = Vec::with_capacity(64 * 64 * 4);
    for r in 0..64usize {
        let v = if r < 32 { 1.0_f32 } else { 2.0_f32 };
        for _ in 0..64 {
            half_f32.extend_from_slice(&v.to_le_bytes());
        }
    }
    let sz_16 = enc_16_override
        .compute_num_bytes_needed_to_write(&half_f32, DataType::Float, 0.0, true)
        .unwrap();
    assert_eq!(sz_16, 136);
    assert_eq!(enc_16_override.header().micro_block_size, 16);
    assert_eq!(enc_16_override.image_encode_mode, ImageEncodeMode::Tiling);
}

fn blk_hash(bx: usize, by: usize, id: usize) -> usize {
    ((bx.wrapping_mul(73_856_093)) ^ (by.wrapping_mul(19_349_663)) ^ id.wrapping_mul(83_492_791))
        % 100_003
}

fn gen_fpl_gold_case(id: usize) -> (bool, usize, usize, usize, Vec<u8>) {
    const SHAPES: [(usize, usize); 16] = [
        (32, 32),
        (64, 128),
        (128, 128),
        (90, 90),
        (91, 91),
        (200, 150),
        (2100, 8),
        (4100, 6),
        (16, 600),
        (256, 97),
        (300, 300),
        (1, 9000),
        (9000, 1),
        (48, 40),
        (160, 120),
        (700, 71),
    ];
    let (cols, rows) = SHAPES[id % 16];
    let is_double = (id / 16) % 2 == 1;
    let style = (id / 32) % 12;
    let depth = 1 + (id / 384) % 2;
    let mut st: u32 = 12345 + id as u32;
    let mut out = Vec::with_capacity(cols * rows * depth * 8);
    for y in 0..rows {
        for x in 0..cols {
            for m in 0..depth {
                st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                let r = (st >> 16) as usize;
                let v: f64 = match style {
                    0 => x as f64 * 0.25 + y as f64 * 0.5 + m as f64,
                    1 => (r % 3) as f64,
                    2 => x as f64 * 0.37 + y as f64 * 1.21 + (r % 16) as f64 * 0.001,
                    3 => {
                        if (x / 8 + y / 8) % 9 == 0 {
                            (r % 256) as f64 * 0.5
                        } else {
                            42.5 + ((x / 8) % 3) as f64
                        }
                    }
                    4 => ((x * x + 3 * y + m) % 97) as f64 * 0.125,
                    5 => {
                        if r.is_multiple_of(50) {
                            r as f64
                        } else {
                            7.0
                        }
                    }
                    6 => y as f64 * 100.0 + (r % 4) as f64,
                    7 => {
                        ((x / 16) * 5 + (y / 16) * 3 + m) as f64 * 1.5
                            + if r.is_multiple_of(400) { 0.25 } else { 0.0 }
                    }
                    8 => blk_hash(x / 16, y / 16, id) as f64 * 0.731,
                    9 => {
                        let h = blk_hash(x / 8, y / 8, id);
                        if h.is_multiple_of(16) {
                            r as f64 * 0.01
                        } else {
                            h as f64 * 0.731
                        }
                    }
                    10 => {
                        let h = blk_hash(x / 16, y / 16, id);
                        if h.is_multiple_of(8) {
                            r as f64 * 0.01
                        } else {
                            h as f64 * 0.731
                        }
                    }
                    _ => {
                        let h = blk_hash(x / 32, y / 32, id);
                        if r.is_multiple_of(1000) {
                            r as f64
                        } else {
                            (h % 5) as f64
                        }
                    }
                };
                if is_double {
                    out.extend_from_slice(&v.to_le_bytes());
                } else {
                    out.extend_from_slice(&(v as f32).to_le_bytes());
                }
            }
        }
    }
    (is_double, cols, rows, depth, out)
}

fn gen_fpl_tile_case(id: usize) -> (bool, usize, usize, Vec<u8>) {
    let mut st: u32 = 4242 + id as u32;
    let mut next = || {
        st = st.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (st >> 16) as usize
    };
    let cols = 9 + next() % 56;
    let rows = 9 + next() % 56;
    let is_double = next() % 2 == 1;
    let bs = [8usize, 16][next() % 2];
    let kvals = 1 + next() % 4;
    let noisy = next() % 4;
    let mut out = Vec::with_capacity(cols * rows * 8);
    for y in 0..rows {
        for x in 0..cols {
            let h = blk_hash(x / bs, y / bs, id);
            let r = next();
            let v =
                if h % 23 < noisy { (r % 7) as f64 * 0.5 } else { (h % kvals) as f64 * 1.25 + 3.0 };
            if is_double {
                out.extend_from_slice(&v.to_le_bytes());
            } else {
                out.extend_from_slice(&(v as f32).to_le_bytes());
            }
        }
    }
    (is_double, cols, rows, out)
}

#[test]
fn lerc2_fpl_heuristic_and_boundary_goldens_match_cpp_oracle() {
    let gold_cases = [
        (96, 384, "7e2278d6c1d168b98b98e22d29efe6478ec591d559ca117f136939c3d7d3e4eb"),
        (736, 260, "fe453a3e702579484fb3bfcd3efdb19491e0b64f790dbb015606ff562124b737"),
        (12, 622, "7935c239209076b1c43220fa2e49f7ea23275f86d8e6707b823683f891ca2559"),
        (198, 10548, "b6665c8a464e20dd02c63e2b92f97214efbf3695c12245f3b885a155827616dd"),
        (740, 1945, "bea1f912f0f30646a9a50190424da4af03e4c487568f0e73dbb2c5525389fffc"),
        (748, 2075, "3666e466ee776cff313e3a46166078ba5bb24f897760ab07d0602cad7976873f"),
        (616, 1585, "2932594b941a28530241f7e8d52ace645e45bd378231c2ef8796bb07b2feb86e"),
        (344, 15574, "46ace1e081967e6bfefdabb8e5159f3248b202803dd75f27212c19b4284a5765"),
        (151, 26303, "f5adcfdd5e698ffdc19075f82fef56c2cf8193510300f5e4c779e1ddd75fe1c2"),
    ];
    for (id, exp_len, exp_sha) in gold_cases {
        let (is_double, cols, rows, depth, raw) = gen_fpl_gold_case(id);
        let dt = if is_double { DataType::Double } else { DataType::Float };
        let mut enc = Lerc2Encoder::new();
        enc.set(depth as i32, cols as i32, rows as i32, None).unwrap();
        let sz = enc.compute_num_bytes_needed_to_write(&raw, dt, 0.0, true).unwrap();
        let mut blob = Vec::new();
        assert_eq!(enc.encode(&raw, dt, &mut blob).unwrap(), sz);
        assert_eq!(blob.len(), exp_len, "gold_case({id}) len");
        assert_eq!(sha256_hex(&blob), exp_sha, "gold_case({id}) sha");
    }

    let tile_cases = [
        (115_777, 262, "585d38c620e9813a8f7d8447bc656db35c6a7ef8932ded5fa7d8c9ba24861245"),
        (60_398, 180, "299c581de123f076681dea15250b04aaf6f318408c46d9111e5db8ff2b749308"),
        (1_485, 183, "ea1c240f61750448f73c94f83993bd36ebec4a8f0c75ae968a728a5597d43065"),
    ];
    for (id, exp_len, exp_sha) in tile_cases {
        let (is_double, cols, rows, raw) = gen_fpl_tile_case(id);
        let dt = if is_double { DataType::Double } else { DataType::Float };
        let mut enc = Lerc2Encoder::new();
        enc.set(1, cols as i32, rows as i32, None).unwrap();
        let sz = enc.compute_num_bytes_needed_to_write(&raw, dt, 0.0, true).unwrap();
        let mut blob = Vec::new();
        assert_eq!(enc.encode(&raw, dt, &mut blob).unwrap(), sz);
        assert_eq!(blob.len(), exp_len, "tile_case({id}) len");
        assert_eq!(sha256_hex(&blob), exp_sha, "tile_case({id}) sha");
    }

    // `compress_buffer` exact C++ boundary vectors killing PackBits/NoEncoding `<` vs `<=` mutants.
    let plane_vectors: [(&[u8], &[u8]); 3] = [
        (
            &[
                0x01, 0x00, 0x01, 0x01, 0x01, 0x00, 0x01, 0x01, 0x01, 0x00, 0x01, 0x01, 0x01, 0x01,
                0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x01, 0x00, 0x00, 0x01, 0x01, 0x00,
                0x01, 0x00, 0x01, 0x01,
            ],
            &[
                0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02,
                0x00, 0x00, 0x00, 0x81, 0x02, 0x03, 0x00, 0x00, 0x00, 0x40, 0x6b, 0x36, 0xbc, 0xbb,
                0x00, 0x00, 0x00, 0x00,
            ],
        ),
        (&[0x02, 0x02, 0x02, 0x01], &[0x02, 0x02, 0x02, 0x02, 0x01]),
        (
            &[
                0x00, 0x00, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x01,
                0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00,
                0x00, 0x01, 0x00,
            ],
            &[
                0x02, 0x00, 0x00, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x01, 0x00, 0x01,
                0x01, 0x01, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x01,
                0x00, 0x00, 0x01, 0x00,
            ],
        ),
    ];
    for (idx, (input, expected)) in plane_vectors.into_iter().enumerate() {
        assert_eq!(crate::fpl::compression::compress_buffer(input).unwrap(), expected, "vec {idx}");
    }
}

#[test]
fn lerc2_encode_throughput_sanity_check() {
    let fixture = include_bytes!("../../testdata/valid/lerc2_v4_microblock_16_64x64.lerc");
    let info = get_blob_info(fixture, None).unwrap();
    let mut decoded =
        vec![0u8; (info.n_cols as usize) * (info.n_rows as usize) * info.dt.size_bytes()];
    Lerc2Decoder::new()
        .decode_band_bytes(&mut ByteReader::new(fixture), info.dt, &mut decoded, None)
        .unwrap();

    let mut enc = Lerc2Encoder::new();
    enc.set_encoder_to_old_version(info.version).unwrap();
    enc.set(info.n_depth, info.n_cols, info.n_rows, None).unwrap();
    let mut out = Vec::with_capacity(fixture.len());

    for _ in 0..100 {
        out.clear();
        let needed = enc
            .compute_num_bytes_needed_to_write(&decoded, info.dt, info.max_z_error, true)
            .unwrap();
        let written = enc.encode(&decoded, info.dt, &mut out).unwrap();
        assert_eq!(written, needed);
    }
    assert_eq!(out, fixture);
    assert_eq!(sha256_hex(&out), sha256_hex(fixture));
}

#[test]
fn lerc2_cached_tiles_parity_swap_sparse_bypass_and_setter_invalidation() {
    // 1. `compute_num_bytes_needed_to_write_for_encode` matches uncached output byte-for-byte,
    // including across microblock doubling (`micro_block_size` 8 -> 16 on 32x32 low-entropy data).
    let mut grad = Vec::with_capacity(32 * 32 * 2);
    for r in 0..32_u16 {
        for c in 0..32_u16 {
            let v = ((r / 16) * 2 + (c / 16)) & 3;
            grad.extend_from_slice(&v.to_le_bytes());
        }
    }
    let mut enc_uncached = Lerc2Encoder::new();
    enc_uncached.set(1, 32, 32, None).unwrap();
    let sz_u =
        enc_uncached.compute_num_bytes_needed_to_write(&grad, DataType::UShort, 0.5, true).unwrap();
    assert_eq!(enc_uncached.header().micro_block_size, 16);
    let mut out_u = Vec::new();
    assert_eq!(enc_uncached.encode(&grad, DataType::UShort, &mut out_u).unwrap(), sz_u);

    let mut enc_cached = Lerc2Encoder::new();
    enc_cached.set(1, 32, 32, None).unwrap();
    let sz_c = enc_cached
        .compute_num_bytes_needed_to_write_for_encode(&grad, DataType::UShort, 0.5, true)
        .unwrap();
    assert_eq!(sz_c, sz_u);
    assert_eq!(enc_cached.header().micro_block_size, 16);
    assert!(enc_cached.has_cached_tiles);
    let mut out_c = Vec::new();
    assert_eq!(enc_cached.encode(&grad, DataType::UShort, &mut out_c).unwrap(), sz_c);
    assert_eq!(out_c, out_u);

    // 2. Switching version or resetting clears cached tiles and stale `blob_size`.
    enc_cached.set_encoder_to_old_version(4).unwrap();
    assert!(!enc_cached.has_cached_tiles);
    assert!(enc_cached.cached_tiles.is_empty());
    assert_eq!(enc_cached.encode(&grad, DataType::UShort, &mut Vec::new()), Err(ErrCode::Failed));

    let sz_v4 = enc_cached
        .compute_num_bytes_needed_to_write_for_encode(&grad, DataType::UShort, 0.5, true)
        .unwrap();
    assert_eq!(enc_cached.header().blob_size as usize, sz_v4);
    enc_cached.set(1, 32, 32, None).unwrap();
    assert!(!enc_cached.has_cached_tiles);
    assert_eq!(enc_cached.encode(&grad, DataType::UShort, &mut Vec::new()), Err(ErrCode::Failed));

    // 3. Sparse 1D raster where `num_tiles_min_bytes > n_bytes_data_one_sweep` bypasses tile
    // caching without extra memory allocation and still matches uncached output identically.
    let n_cols = 256usize;
    let mut sparse_mask = BitMask::try_new_zeroed(n_cols, 1).unwrap();
    sparse_mask.set_valid(0);
    sparse_mask.set_valid(128);
    let mut sparse_data = vec![0_u8; n_cols];
    sparse_data[0] = 10;
    sparse_data[128] = 200;

    let mut enc_sp_u = Lerc2Encoder::new();
    enc_sp_u.set(1, n_cols as i32, 1, Some(&sparse_mask)).unwrap();
    let sz_sp_u = enc_sp_u
        .compute_num_bytes_needed_to_write(&sparse_data, DataType::UChar, 0.5, true)
        .unwrap();
    let mut out_sp_u = Vec::new();
    assert_eq!(enc_sp_u.encode(&sparse_data, DataType::UChar, &mut out_sp_u).unwrap(), sz_sp_u);

    let mut enc_sp_c = Lerc2Encoder::new();
    enc_sp_c.set(1, n_cols as i32, 1, Some(&sparse_mask)).unwrap();
    let sz_sp_c = enc_sp_c
        .compute_num_bytes_needed_to_write_for_encode(&sparse_data, DataType::UChar, 0.5, true)
        .unwrap();
    assert!(!enc_sp_c.has_cached_tiles);
    assert!(enc_sp_c.cached_tiles.is_empty());
    let mut out_sp_c = Vec::new();
    assert_eq!(enc_sp_c.encode(&sparse_data, DataType::UChar, &mut out_sp_c).unwrap(), sz_sp_c);
    assert_eq!(out_sp_c, out_sp_u);
}

#[test]
fn lerc2_encoder_internal_helpers_and_defensive_guards() {
    assert_eq!(<u32 as Lerc2EncScalar>::read_exact(&[]), 0);
    assert_eq!(<f32 as Lerc2EncScalar>::read_exact(&[]), 0.0);
    assert_eq!(<f32 as Lerc2EncScalar>::to_i64(3.5), 3);
    assert_eq!(<f64 as Lerc2EncScalar>::to_i64(-2.0), -2);
    assert_eq!(scan_tile_stats::<u8>(&[]), (0, 0, 0));
    assert_eq!(read_int_bits_at(&[0u8; 8], 0, DataType::Float), Err(ErrCode::Failed));

    // Negative fractional floats hit `trunc > zp` rounding in `compute_max_z_error_int_factor`.
    let mut neg_flt = Vec::with_capacity(64 * 4);
    for i in 0..64usize {
        let v = if i % 2 == 0 { -1.25_f32 } else { -0.75_f32 };
        neg_flt.extend_from_slice(&v.to_le_bytes());
    }
    let mut enc_neg = Lerc2Encoder::new();
    enc_neg.set(1, 8, 8, None).unwrap();
    enc_neg.compute_num_bytes_needed_to_write(&neg_flt, DataType::Float, 0.01, true).unwrap();

    // Zero input makes both `compute_codes` fail -> `(0, 0)` fallback in `compute_huffman_codes`.
    let mut enc = Lerc2Encoder::new();
    enc.set(1, 4, 4, None).unwrap();
    enc.header.dt = DataType::UChar;
    let (_, mode, _) = enc.compute_huffman_codes(&[0u8; 16]).unwrap();
    assert_eq!(mode, ImageEncodeMode::Tiling);

    // Defensive missing-code / bad-mode errors in `encode_huffman`.
    let mut h2 = Huffman::new();
    h2.set_codes(vec![
        crate::huffman::HuffmanCode { len: 1, code: 0 },
        crate::huffman::HuffmanCode { len: 1, code: 1 },
        crate::huffman::HuffmanCode { len: 0, code: 0 },
        crate::huffman::HuffmanCode { len: 0, code: 0 },
    ])
    .unwrap();
    let mut enc_h = Lerc2Encoder::new();
    enc_h.set(1, 2, 1, None).unwrap();
    enc_h.header.dt = DataType::UChar;
    enc_h.huffman = h2.clone();
    enc_h.image_encode_mode = ImageEncodeMode::DeltaHuffman;
    assert_eq!(enc_h.encode_huffman(&[2, 2], &mut Vec::new()), Err(ErrCode::Failed));
    assert_eq!(enc_h.encode_huffman(&[0, 2], &mut Vec::new()), Err(ErrCode::Failed));
    enc_h.image_encode_mode = ImageEncodeMode::Huffman;
    assert_eq!(enc_h.encode_huffman(&[2, 0], &mut Vec::new()), Err(ErrCode::Failed));
    enc_h.image_encode_mode = ImageEncodeMode::Tiling;
    assert_eq!(enc_h.encode_huffman(&[0, 0], &mut Vec::new()), Err(ErrCode::Failed));

    let mut bm_half = BitMask::try_new_zeroed(2, 1).unwrap();
    bm_half.set_valid(0);
    enc_h.set(1, 2, 1, Some(&bm_half)).unwrap();
    enc_h.header.dt = DataType::UChar;
    enc_h.huffman = h2;
    enc_h.image_encode_mode = ImageEncodeMode::DeltaHuffman;
    assert_eq!(enc_h.encode_huffman(&[2, 0], &mut Vec::new()), Err(ErrCode::Failed));
    enc_h.image_encode_mode = ImageEncodeMode::Huffman;
    assert_eq!(enc_h.encode_huffman(&[2, 0], &mut Vec::new()), Err(ErrCode::Failed));

    // Defensive state checks in `encode` and `compute_min_max_ranges`.
    let mut enc_s = Lerc2Encoder::new();
    enc_s.set(1, 2, 2, None).unwrap();
    enc_s.compute_num_bytes_needed_to_write(&[1, 2, 3, 4], DataType::UChar, 0.5, true).unwrap();
    enc_s.z_min_vec.clear();
    assert_eq!(enc_s.encode(&[1, 2, 3, 4], DataType::UChar, &mut Vec::new()), Err(ErrCode::Failed));
    enc_s.z_min_vec.push(1.0);
    enc_s.write_data_one_sweep = false;
    enc_s.image_encode_mode = ImageEncodeMode::Huffman;
    enc_s.huffman.clear();
    assert_eq!(enc_s.encode(&[1, 2, 3, 4], DataType::UChar, &mut Vec::new()), Err(ErrCode::Failed));
    enc_s.image_encode_mode = ImageEncodeMode::DeltaDeltaHuffman;
    assert_eq!(enc_s.encode(&[1, 2, 3, 4], DataType::UChar, &mut Vec::new()), Err(ErrCode::Failed));

    let mut enc_mm = Lerc2Encoder::new();
    let bm_empty = BitMask::try_new_zeroed(2, 1).unwrap();
    enc_mm.bit_mask = bm_empty.clone();
    enc_mm.header.n_rows = 1;
    enc_mm.header.n_cols = 2;
    enc_mm.header.n_depth = 1;
    enc_mm.header.num_valid_pixel = 0;
    assert_eq!(enc_mm.compute_min_max_ranges::<u8>(&[0, 0]), Err(ErrCode::Failed));
    enc_mm.header.num_valid_pixel = 1; // mismatched vs all-zero mask -> `!init`
    assert_eq!(enc_mm.compute_min_max_ranges::<u8>(&[0, 0]), Err(ErrCode::Failed));
    enc_mm.header.n_depth = 2;
    assert_eq!(enc_mm.compute_min_max_ranges::<u8>(&[0, 0, 0, 0]), Err(ErrCode::Failed));

    // `write_tile` and bottom helper defensive guards.
    assert_eq!(
        enc_s.write_tile::<u8>(
            &[1, 2],
            &mut Vec::new(),
            0,
            1.0,
            2.0,
            DataType::UChar,
            true,
            &[],
            BlockEncodeMode::RawBinary,
            &[]
        ),
        Err(ErrCode::Failed)
    );
    assert_eq!(
        enc_s.write_tile::<u8>(
            &[1, 2],
            &mut Vec::new(),
            0,
            1.0,
            2.0,
            DataType::UChar,
            false,
            &[],
            BlockEncodeMode::RawBinary,
            &[]
        ),
        Ok(3)
    );
    enc_s.header.max_z_error = 0.5;
    assert_eq!(
        enc_s.write_tile::<u8>(
            &[1, 2],
            &mut Vec::new(),
            0,
            1.0,
            2.0,
            DataType::UChar,
            false,
            &[0],
            BlockEncodeMode::BitStuffSimple,
            &[]
        ),
        Err(ErrCode::Failed)
    );
    assert_eq!(resize_vec_reuse::<u32>(&mut Vec::new(), usize::MAX / 2, 0), Err(ErrCode::Failed));
    assert_eq!(add_bits_to_counts(&mut [], 1), Err(ErrCode::Failed));
    assert_eq!(compute_diff_slice_int::<u8>(&[], &[1], 0.5, &mut Vec::new()), Ok(None));
}
