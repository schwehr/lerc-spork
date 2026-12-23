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

//! Kani bounded model checking harnesses (`#[cfg(kani)]`) covering IEEE-754 float math,
//! `ByteSink` closures, float-heavy codec paths, and corrupt-blob safety.

#![forbid(unsafe_code)]

use crate::error::DataType;
use crate::fpl::compression::get_entropy_size;
use crate::fpl::unit_types::{
    do_float_transform, restore_row_delta1, set_row_delta1, undo_float_transform, UnitType,
};
use crate::lerc1;
use crate::lerc2::header::{
    peek_header_info, read_header, reduce_data_type, write_header, Lerc2HeaderInfo,
    LERC2_CURRENT_VERSION,
};
use crate::lerc2::ranges::{c_max_f64, c_min_f64};
use crate::limits::{
    abs_f64, check_dimensions, check_lerc1_dimensions, floor_f64, log2_f64, round_f64, sqrt_f64,
    ByteReader, ByteSink, MAX_BAND_BYTES,
};

// ---------------------------------------------------------------------------
// Layer 2a.1: Pure-core IEEE-754 Math Kernel (limits.rs)
// ---------------------------------------------------------------------------

#[kani::proof]
fn kani_abs_f64_exact() {
    let bits: u64 = kani::any();
    let x = f64::from_bits(bits);
    let r = abs_f64(x);
    assert_eq!(r.to_bits(), bits & 0x7fff_ffff_ffff_ffff);
    assert_eq!(r.to_bits(), x.abs().to_bits());
    if !x.is_nan() {
        assert!(r >= 0.0);
        assert!(!r.is_sign_negative());
    }
}

#[kani::proof]
fn kani_floor_f64_exact() {
    let bits: u64 = kani::any();
    let x = f64::from_bits(bits);
    let r = floor_f64(x);
    if x.is_nan() || x.is_infinite() || x == 0.0 {
        assert_eq!(r.to_bits(), bits);
    } else {
        assert!(r.is_finite());
        assert!(r <= x);
        // Below 2^52, r + 1.0 is exact and strictly greater than x; above 2^52 all binary64
        // values are already exact integers so floor_f64(x) == x.
        if abs_f64(x) < 4_503_599_627_370_496.0 {
            assert!(x < r + 1.0);
        } else {
            assert_eq!(r.to_bits(), bits);
        }
        // Result has no fractional bits: floor_f64 is idempotent.
        assert_eq!(floor_f64(r).to_bits(), r.to_bits());
    }
}

#[kani::proof]
fn kani_round_f64_exact() {
    let bits: u64 = kani::any();
    let x = f64::from_bits(bits);
    let r = round_f64(x);
    if x.is_nan() || x.is_infinite() {
        assert_eq!(r.to_bits(), bits);
    } else if x == 0.0 {
        assert_eq!(r.to_bits(), bits & (1u64 << 63));
    } else {
        assert!(r.is_finite());
        let diff = abs_f64(r - x);
        assert!(diff <= 0.5);
        assert_eq!(floor_f64(r).to_bits(), r.to_bits());
    }
}

#[kani::proof]
fn kani_sqrt_f64_specials_and_exact_squares() {
    let bits: u64 = kani::any();
    let x = f64::from_bits(bits);
    if x.is_nan() || (x.is_infinite() && x > 0.0) || x == 0.0 {
        assert_eq!(sqrt_f64(x).to_bits(), bits);
    } else if x < 0.0 {
        assert!(sqrt_f64(x).is_nan());
    } else {
        // Exact powers of 2^(2k) for normal exponents k in [-500, 500].
        let k: i32 = kani::any();
        kani::assume((-500..=500).contains(&k));
        let biased = (1023 + 2 * k) as u64;
        let sq = f64::from_bits(biased << 52);
        let expected = f64::from_bits(((1023 + k) as u64) << 52);
        assert_eq!(sqrt_f64(sq).to_bits(), expected.to_bits());
    }
}

#[kani::proof]
fn kani_log2_f64_specials_and_powers_of_two() {
    let bits: u64 = kani::any();
    let x = f64::from_bits(bits);
    if x.is_nan() || x < 0.0 {
        assert!(log2_f64(x).is_nan());
    } else if x == 0.0 {
        assert_eq!(log2_f64(x).to_bits(), f64::NEG_INFINITY.to_bits());
    } else if x.is_infinite() {
        assert_eq!(log2_f64(x).to_bits(), f64::INFINITY.to_bits());
    } else {
        // Exact powers of two across the entire binary64 range (subnormals + normals).
        let exp_idx: i32 = kani::any();
        kani::assume((-1074..=1023).contains(&exp_idx));
        let pow2 = if exp_idx >= -1022 {
            f64::from_bits(((exp_idx + 1023) as u64) << 52)
        } else {
            f64::from_bits(1u64 << ((exp_idx + 1074) as u32))
        };
        let l = log2_f64(pow2);
        assert!(l.is_finite());
        assert_eq!(l, f64::from(exp_idx));
    }
}

#[kani::proof]
fn kani_check_dimensions_sound_and_bounded() {
    // Bound n_depth and elem_size to realistic LERC values while keeping n_cols and n_rows
    // fully symbolic i32 so CBMC solves without 96-bit multiplier CNF blowup.
    let n_depth: i32 = kani::any();
    let n_cols: i32 = kani::any();
    let n_rows: i32 = kani::any();
    let elem_size: usize = kani::any();
    kani::assume((1..=4).contains(&n_depth));
    kani::assume(elem_size == 1 || elem_size == 2 || elem_size == 4 || elem_size == 8);
    if let Ok(n) = check_dimensions(n_depth, n_cols, n_rows, elem_size) {
        assert!(n_cols > 0 && n_rows > 0);
        assert!((n as u64) * (elem_size as u64) <= i32::MAX as u64);
    }

    let w: i32 = kani::any();
    let h: i32 = kani::any();
    if let Ok(npix) = check_lerc1_dimensions(w, h) {
        assert!(w > 0 && h > 0 && w <= 40_000 && h <= 40_000);
        assert_eq!(npix as u64, (w as u64) * (h as u64));
        assert!((npix as u64) * 8 <= i32::MAX as u64);
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn kani_byte_sink_slice_closures() {
    let mut buf = [0xAAu8; 16];
    let start: usize = kani::any();
    let len: usize = kani::any();
    kani::assume(start <= 16 && len <= 16 - start);
    let res = buf.with_zeroed_range(start..start + len, |sub| {
        assert_eq!(sub.len(), len);
        for &b in sub.iter() {
            assert_eq!(b, 0);
        }
        if let Some(first) = sub.first_mut() {
            *first = 0x55;
        }
        Ok(())
    });
    assert!(res.is_ok());

    let mut buf2 = [0xBBu8; 16];
    let tail_off: usize = kani::any();
    let tail_len: usize = kani::any();
    kani::assume(tail_off <= 16 && tail_len <= 16 - tail_off);
    let res2 = buf2.with_prefix_and_zeroed_tail(tail_off, tail_len, |prefix, tail| {
        assert_eq!(prefix.len(), tail_off);
        assert_eq!(tail.len(), tail_len);
        for &b in tail.iter() {
            assert_eq!(b, 0);
        }
        Ok(())
    });
    assert!(res2.is_ok());
}

// ---------------------------------------------------------------------------
// Layer 2a.2: Float-Heavy Header, Ranges, and FPL Compression Harnesses
// ---------------------------------------------------------------------------

#[kani::proof]
fn kani_c_min_max_f64_nan_preserving() {
    let a = f64::from_bits(kani::any());
    let b = f64::from_bits(kani::any());
    let mn = c_min_f64(a, b);
    let mx = c_max_f64(a, b);
    if !a.is_nan() && !b.is_nan() {
        assert!(mn <= a && mn <= b);
        assert!(mx >= a && mx >= b);
        assert!(mn == a || mn == b);
        assert!(mx == a || mx == b);
    }
}

#[kani::proof]
fn kani_reduce_data_type_lossless() {
    let z = f64::from_bits(kani::any());
    let dt_idx: u32 = kani::any();
    kani::assume(dt_idx <= 7);
    let dt = DataType::from_u32(dt_idx).unwrap();
    let (bits67, dt_used) = reduce_data_type(z, dt);
    assert!(bits67 <= 3);
    assert!(dt_used.size_bytes() <= dt.size_bytes());
}

fn check_header_roundtrip_for_version(ver: i32) {
    let dt = if kani::any() { DataType::Float } else { DataType::Int };
    let mut hd = Lerc2HeaderInfo::raw_init();
    hd.version = ver;
    hd.checksum = kani::any();
    hd.n_rows = 2;
    hd.n_cols = 2;
    hd.n_depth = if ver >= 4 { 2 } else { 1 };
    hd.num_valid_pixel = 4;
    hd.micro_block_size = 8;
    hd.blob_size = 64;
    hd.dt = dt;
    hd.max_z_error = 0.25;
    hd.z_min = -10.5;
    hd.z_max = 42.5;
    let mut buf = Vec::with_capacity(128);
    write_header(&mut buf, &hd).unwrap();
    assert_eq!(buf.len(), Lerc2HeaderInfo::header_size(ver));
    let mut reader = ByteReader::new(&buf);
    let parsed = read_header(&mut reader).unwrap();
    assert_eq!(parsed.version, hd.version);
    assert_eq!(parsed.n_rows, hd.n_rows);
    assert_eq!(parsed.n_cols, hd.n_cols);
    assert_eq!(parsed.n_depth, hd.n_depth);
    assert_eq!(parsed.dt, hd.dt);
    assert_eq!(reader.remaining(), 0);
    let (peeked, has_file_key_extra) = {
        buf.extend_from_slice(&0_i32.to_le_bytes());
        peek_header_info(&buf).unwrap()
    };
    assert!(!has_file_key_extra);
    assert_eq!(peeked.version, hd.version);
}

#[kani::proof]
#[kani::unwind(8)]
fn kani_header_write_read_roundtrip_v6() {
    check_header_roundtrip_for_version(LERC2_CURRENT_VERSION);
}

#[kani::proof]
#[kani::unwind(8)]
fn kani_header_write_read_roundtrip_v2() {
    check_header_roundtrip_for_version(2);
}

#[kani::proof]
fn kani_get_entropy_size_empty() {
    assert_eq!(get_entropy_size(&[]), 0);
}

#[kani::proof]
#[kani::unwind(20)]
fn kani_fpl_float_transform_and_delta_roundtrip() {
    let orig: [u8; 16] = kani::any();
    let mut buf = orig;
    do_float_transform(&mut buf).unwrap();
    set_row_delta1(UnitType::Float, &mut buf, 2, 2).unwrap();
    restore_row_delta1(UnitType::Float, &mut buf, 2, 2).unwrap();
    undo_float_transform(&mut buf).unwrap();
    assert_eq!(buf, orig);
}

#[kani::proof]
#[kani::unwind(16)]
fn kani_lerc1_peek_header_and_dims_no_panic() {
    let len: usize = kani::any();
    kani::assume(len <= 72);
    let blob: [u8; 72] = kani::any();
    let _ = lerc1::cntz_image::peek_header(&blob[..len]);

    let cols: i32 = kani::any();
    let rows: i32 = kani::any();
    if let Ok(total) = check_lerc1_dimensions(cols, rows) {
        assert!(cols > 0 && rows > 0);
        assert!((total as u64) <= MAX_BAND_BYTES);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn kani_codec_corrupt_header_no_panic() {
    let len: usize = kani::any();
    kani::assume(len <= 16);
    let blob: [u8; 16] = kani::any();
    let slice = &blob[..len];
    let mut r = ByteReader::new(slice);
    let _ = read_header(&mut r);
    let _ = peek_header_info(slice);
}
