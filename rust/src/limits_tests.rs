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
fn endianness_check_handles_big_and_little_endian() {
    assert_eq!(check_little_endian(), Ok(()));
    assert_eq!(check_little_endian_impl(true), Ok(()));
    assert_eq!(check_little_endian_impl(false), Err(ErrCode::Failed));
}

#[test]
fn check_dimensions_enforces_2gb_band_and_overflow_bounds() {
    assert_eq!(check_dimensions(1, 4, 4, 4), Ok(16));
    assert_eq!(check_dimensions(0, 4, 4, 4), Err(ErrCode::DimensionsTooLarge));
    assert_eq!(check_dimensions(1, -1, 4, 4), Err(ErrCode::DimensionsTooLarge));
    assert_eq!(check_dimensions(1, 4, 4, 0), Err(ErrCode::DimensionsTooLarge));
    assert_eq!(check_dimensions(1, 4, 4, 9), Err(ErrCode::DimensionsTooLarge));
    assert_eq!(check_dimensions(1, 50_000, 50_000, 1), Err(ErrCode::DimensionsTooLarge));
    assert_eq!(check_dimensions(i32::MAX, 1, 1, 2), Err(ErrCode::DimensionsTooLarge));
    assert_eq!(check_dimensions(2, 268_435_456, 1, 4), Err(ErrCode::DimensionsTooLarge));
    // Exact upper boundary: 268,435,455 * 8 = 2,147,483,640 <= INT_MAX.
    assert_eq!(check_dimensions(1, 268_435_455, 1, 8), Ok(268_435_455));
}

#[test]
fn check_lerc1_dimensions_enforces_40000_and_cntz_limit() {
    assert_eq!(check_lerc1_dimensions(4, 4), Ok(16));
    assert_eq!(check_lerc1_dimensions(0, 4), Err(ErrCode::Failed));
    assert_eq!(check_lerc1_dimensions(40_001, 1), Err(ErrCode::Failed));
    assert_eq!(check_lerc1_dimensions(40_000, 40_000), Err(ErrCode::Failed));
    assert_eq!(check_lerc1_dimensions(16_384, 16_384), Err(ErrCode::Failed));
    assert_eq!(check_lerc1_dimensions(40_000, 1), Ok(40_000));
}

#[test]
fn fallible_allocators_reject_isize_max_without_panicking() {
    assert_eq!(try_vec_zeroed::<u64>(isize::MAX as usize), Err(ErrCode::Failed));
    assert_eq!(try_vec_with_capacity::<u32>(usize::MAX), Err(ErrCode::Failed));
    assert_eq!(try_vec_filled(4, 7u8).unwrap(), [7, 7, 7, 7]);
    let mut v = Vec::new();
    try_push(&mut v, 11u32).unwrap();
    assert_eq!(v, [11]);

    let mut scratch = vec![99u32, 88, 77];
    try_resize_zeroed(&mut scratch, 2).unwrap();
    assert_eq!(scratch, [0, 0]);
    try_resize_zeroed(&mut scratch, 4).unwrap();
    assert_eq!(scratch, [0, 0, 0, 0]);
    assert_eq!(try_resize_zeroed(&mut scratch, isize::MAX as usize), Err(ErrCode::Failed));
}

#[test]
fn floor_f64_matches_std_floor_bits() {
    let subnormal = f64::from_bits(1);
    let cases = [
        0.0_f64,
        -0.0_f64,
        subnormal,
        -subnormal,
        0.25,
        -0.25,
        0.5,
        -0.5,
        0.999_999_999_999_999_9,
        -0.999_999_999_999_999_9,
        1.0,
        -1.0,
        1.5,
        -1.5,
        -4.7,
        4503599627370495.5,  // 2^52 - 0.5
        -4503599627370495.5, // -(2^52 - 0.5)
        4503599627370496.0,  // 2^52
        -4503599627370496.0, // -2^52
        4503599627370497.0,  // 2^52 + 1
        f64::MIN,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        -f64::NAN,
        f64::from_bits(0x7ff8_0000_0000_0001),
    ];
    for x in cases {
        if cfg!(miri) && x.is_nan() {
            assert!(floor_f64(x).is_nan(), "x={x:?}");
        } else {
            assert_eq!(floor_f64(x).to_bits(), x.floor().to_bits(), "x={x:?}");
        }
    }
}

#[test]
fn write_byte_updates_initialized_and_uninit_slots() {
    use core::mem::MaybeUninit;

    let mut init_buf = [0xAAu8; 2];
    init_buf[0].write_byte(0x12);
    init_buf[1].write_byte(0x34);
    assert_eq!(init_buf, [0x12, 0x34]);

    let mut uninit_buf = [MaybeUninit::<u8>::uninit(); 2];
    uninit_buf[0].write_byte(0x56);
    uninit_buf[1].write_byte(0x78);
}

#[test]
fn byte_reader_reads_little_endian_and_rejects_short_buffers() {
    let mut raw = Vec::new();
    raw.extend_from_slice(&0x7Fu8.to_le_bytes());
    raw.extend_from_slice(&(-1234i16).to_le_bytes());
    raw.extend_from_slice(&0xBEEFu16.to_le_bytes());
    try_push_i32_le(&mut raw, -99_999).unwrap();
    raw.extend_from_slice(&0xDEAD_BEEFu32.to_le_bytes());
    raw.extend_from_slice(&(-3.5f32).to_le_bytes());
    raw.extend_from_slice(&42.25f64.to_le_bytes());

    let mut r = ByteReader::new(&raw);
    assert_eq!(r.remaining(), 25);
    assert_eq!(r.read_u8().unwrap(), 0x7F);
    assert_eq!(r.read_i16_le().unwrap(), -1234);
    assert_eq!(r.read_u16_le().unwrap(), 0xBEEF);
    assert_eq!(r.read_i32_le().unwrap(), -99_999);
    assert_eq!(r.read_u32_le().unwrap(), 0xDEAD_BEEF);
    assert_eq!(r.read_f32_le().unwrap(), -3.5f32);
    assert_eq!(r.read_f64_le().unwrap(), 42.25f64);
    assert_eq!(r.remaining(), 0);
    assert_eq!(r.read_u8(), Err(ErrCode::Failed));
    assert_eq!(r.skip(1), Err(ErrCode::Failed));
}

#[test]
fn abs_f64_clears_sign_bit_without_std() {
    assert_eq!(abs_f64(0.0).to_bits(), 0.0_f64.to_bits());
    assert_eq!(abs_f64(-0.0).to_bits(), 0.0_f64.to_bits());
    assert_eq!(abs_f64(1.5), 1.5);
    assert_eq!(abs_f64(-1.5), 1.5);
    assert_eq!(abs_f64(f64::INFINITY), f64::INFINITY);
    assert_eq!(abs_f64(f64::NEG_INFINITY), f64::INFINITY);
    assert!(abs_f64(-f64::NAN).is_nan());
    assert_eq!(abs_f64(-f64::NAN).to_bits() >> 63, 0);
}

#[test]
fn round_f64_matches_std_round_including_halfway_and_edge_cases() {
    let cases = [
        0.0_f64,
        -0.0,
        0.499_999_999_999_999_94,
        -0.499_999_999_999_999_94,
        0.5,
        -0.5,
        0.999_999_999_999_999_9,
        -0.999_999_999_999_999_9,
        1.5,
        -1.5,
        2.5,
        -2.5,
        3.75,
        -3.75,
        4503599627370495.5, // 2^52 - 0.5
        -4503599627370495.5,
        4503599627370496.0, // 2^52
        -4503599627370496.0,
        f64::MIN_POSITIVE,
        f64::from_bits(1), // smallest subnormal
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    for x in cases {
        assert_eq!(round_f64(x).to_bits(), x.round().to_bits(), "x={x:?}");
    }
    assert!(round_f64(f64::NAN).is_nan());
}

#[test]
fn sqrt_f64_matches_std_sqrt_exact_bits() {
    let cases = [
        0.0_f64,
        -0.0,
        1.0,
        2.0,
        3.0,
        4.0,
        0.5,
        0.25,
        8192.0,
        16_777_217.0,
        1e-300,
        1e-315, // subnormal
        f64::from_bits(1),
        f64::MAX,
        f64::INFINITY,
    ];
    for x in cases {
        assert_eq!(sqrt_f64(x).to_bits(), x.sqrt().to_bits(), "x={x:?}");
    }
    assert!(sqrt_f64(-1.0).is_nan());
    assert!(sqrt_f64(f64::NAN).is_nan());
}

#[test]
fn log2_f64_matches_std_log2_within_four_ulp() {
    assert_eq!(log2_f64(0.0), f64::NEG_INFINITY);
    assert_eq!(log2_f64(-0.0), f64::NEG_INFINITY);
    assert_eq!(log2_f64(f64::INFINITY), f64::INFINITY);
    assert!(log2_f64(-1.0).is_nan());
    assert!(log2_f64(f64::NAN).is_nan());

    let cases = [
        0.25_f64,
        0.5,
        core::f64::consts::FRAC_1_SQRT_2,
        1.0,
        933.0 / 788.0,
        f64::from_bits(0x3ff6_a09e_667f_1c07),
        core::f64::consts::SQRT_2,
        1.5,
        2.0,
        7.0,
        64.0,
        8192.0,
        1e-315, // subnormal
        1e200,
    ];
    let max_ulp = if cfg!(miri) { 16 } else { 4 };
    for x in cases {
        let got = log2_f64(x);
        let expected = x.log2();
        let ulp_diff = got.to_bits().abs_diff(expected.to_bits());
        assert!(
            ulp_diff <= max_ulp,
            "x={x:?}: got={got:?} expected={expected:?} ulp_diff={ulp_diff}"
        );
    }
}

#[test]
fn byte_sink_u8_slice_contracts() {
    use super::ByteSink;

    let empty: &mut [u8] = &mut [];
    assert!(ByteSink::is_empty(empty));
    assert_eq!(ByteSink::len(empty), 0);

    let mut buf = [0xAAu8; 8];
    let sink: &mut [u8] = &mut buf;
    assert!(!sink.is_empty());
    assert_eq!(sink.len(), 8);
    assert_eq!(sink.as_write_bytes_mut().len(), 8);

    assert_eq!(sink.with_zeroed_range(0..9, |_| Ok(())), Err(ErrCode::Failed));
    assert_eq!(sink.with_prefix_and_zeroed_tail(9, 1, |_, _| Ok(())), Err(ErrCode::Failed));
    assert_eq!(sink.with_prefix_and_zeroed_tail(5, 4, |_, _| Ok(())), Err(ErrCode::Failed));

    sink.with_zeroed_range(2..6, |sub| {
        assert_eq!(sub, &[0, 0, 0, 0]);
        sub[0] = 7;
        Ok(())
    })
    .unwrap();
    sink.with_prefix_and_zeroed_tail(5, 2, |prefix, tail| {
        assert_eq!(prefix, &[0xAA, 0xAA, 7, 0, 0]);
        assert_eq!(tail, &[0, 0]);
        prefix[4].write_byte(9);
        tail[1] = 11;
        Ok(())
    })
    .unwrap();
    assert_eq!(buf, [0xAA, 0xAA, 7, 0, 9, 0, 11, 0xAA]);
}
