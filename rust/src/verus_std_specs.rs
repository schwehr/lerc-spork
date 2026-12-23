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

//! Trusted `core`/`alloc` standard library specifications missing from `vstd`.
//!
//! All `assume_specification`, `external_fn_specification`, and `axiom`
//! declarations for upstream Rust stdlib items are isolated in this single
//! module so the trusted computing base (TCB) can be audited in one place.
//! Zero `assume(...)` or `admit()` statements are used anywhere in the crate.

#![forbid(unsafe_code)]

use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Integer helpers missing from `vstd`
// ---------------------------------------------------------------------------

pub assume_specification[ u32::div_ceil ](x: u32, y: u32) -> (r: u32)
    requires
        y != 0,
    ensures
        r as int == (x as int) / (y as int) + (if (x as int) % (y as int) > 0 { 1int } else { 0int }),
;

pub assume_specification[ u64::div_ceil ](x: u64, y: u64) -> (r: u64)
    requires
        y != 0,
    ensures
        r as int == (x as int) / (y as int) + (if (x as int) % (y as int) > 0 { 1int } else { 0int }),
;

pub assume_specification[ usize::div_ceil ](x: usize, y: usize) -> (r: usize)
    requires
        y != 0,
    ensures
        r as int == (x as int) / (y as int) + (if (x as int) % (y as int) > 0 { 1int } else { 0int }),
;

pub assume_specification[ i16::unsigned_abs ](x: i16) -> (r: u16)
    ensures
        x >= 0 ==> r as int == x as int,
        x < 0 ==> r as int == -(x as int),
;

pub assume_specification[ i32::wrapping_neg ](x: i32) -> (r: i32)
    ensures
        x == i32::MIN ==> r == i32::MIN,
        x != i32::MIN ==> r as int == -(x as int),
;

pub assume_specification[ u128::isqrt ](x: u128) -> (r: u128)
    ensures
        (r as int) * (r as int) <= (x as int),
        (x as int) < ((r as int) + 1) * ((r as int) + 1),
;

// ---------------------------------------------------------------------------
// Little-endian byte conversions missing from `vstd::bytes`
// ---------------------------------------------------------------------------

pub assume_specification[ u128::from_le_bytes ](bytes: [u8; 16]) -> (r: u128)
;

pub assume_specification[ i8::from_le_bytes ](bytes: [u8; 1]) -> (r: i8)
    ensures
        r == bytes@[0] as i8,
;

pub assume_specification[ i16::from_le_bytes ](bytes: [u8; 2]) -> (r: i16)
    ensures
        r == vstd::bytes::spec_u16_from_le_bytes(bytes@) as i16,
;

pub assume_specification[ i32::from_le_bytes ](bytes: [u8; 4]) -> (r: i32)
    ensures
        r == vstd::bytes::spec_u32_from_le_bytes(bytes@) as i32,
;

pub assume_specification[ f32::from_le_bytes ](bytes: [u8; 4]) -> (r: f32)
    ensures
        r.to_bits_spec() == vstd::bytes::spec_u32_from_le_bytes(bytes@),
;

pub assume_specification[ f64::from_le_bytes ](bytes: [u8; 8]) -> (r: f64)
    ensures
        r.to_bits_spec() == vstd::bytes::spec_u64_from_le_bytes(bytes@),
;

pub assume_specification[ i8::to_le_bytes ](x: i8) -> (r: [u8; 1])
    ensures
        r@[0] == x as u8,
;

pub assume_specification[ u8::to_le_bytes ](x: u8) -> (r: [u8; 1])
    ensures
        r@[0] == x,
;

pub assume_specification[ u16::to_le_bytes ](x: u16) -> (r: [u8; 2])
    ensures
        r@ == vstd::bytes::spec_u16_to_le_bytes(x),
;

pub assume_specification[ i16::to_le_bytes ](x: i16) -> (r: [u8; 2])
    ensures
        r@ == vstd::bytes::spec_u16_to_le_bytes(x as u16),
;

pub assume_specification[ u32::to_le_bytes ](x: u32) -> (r: [u8; 4])
    ensures
        r@ == vstd::bytes::spec_u32_to_le_bytes(x),
;

pub assume_specification[ i32::to_le_bytes ](x: i32) -> (r: [u8; 4])
    ensures
        r@ == vstd::bytes::spec_u32_to_le_bytes(x as u32),
;

pub assume_specification[ u64::to_le_bytes ](x: u64) -> (r: [u8; 8])
    ensures
        r@ == vstd::bytes::spec_u64_to_le_bytes(x),
;

pub assume_specification[ f32::to_le_bytes ](x: f32) -> (r: [u8; 4])
    ensures
        r@ == vstd::bytes::spec_u32_to_le_bytes(x.to_bits_spec()),
;

pub assume_specification[ f64::to_le_bytes ](x: f64) -> (r: [u8; 8])
    ensures
        r@ == vstd::bytes::spec_u64_to_le_bytes(x.to_bits_spec()),
;

// ---------------------------------------------------------------------------
// IEEE-754 float bit conversions, predicates, and constants
// ---------------------------------------------------------------------------

pub assume_specification[ f64::to_bits ](x: f64) -> (r: u64)
    ensures
        r == x.to_bits_spec(),
;

pub assume_specification[ f64::from_bits ](v: u64) -> (r: f64)
    ensures
        r.to_bits_spec() == v,
;

pub assume_specification[ f64::is_nan ](x: f64) -> (r: bool)
    ensures
        r == x.is_nan_spec(),
;

pub assume_specification[ f64::is_infinite ](x: f64) -> (r: bool)
    ensures
        r == x.is_infinite_spec(),
;

pub assume_specification[ f64::is_finite ](x: f64) -> (r: bool)
    ensures
        r == x.is_finite_spec(),
;

pub assume_specification[ f32::to_bits ](x: f32) -> (r: u32)
    ensures
        r == x.to_bits_spec(),
;

pub assume_specification[ f32::from_bits ](v: u32) -> (r: f32)
    ensures
        r.to_bits_spec() == v,
;

pub assume_specification[ f32::is_nan ](x: f32) -> (r: bool)
    ensures
        r == x.is_nan_spec(),
;

pub assume_specification[ f32::is_infinite ](x: f32) -> (r: bool)
    ensures
        r == x.is_infinite_spec(),
;

#[verifier::external_fn_specification]
pub fn ex_f64_nan() -> (r: f64)
    ensures
        r.is_nan_spec(),
{
    f64::NAN
}

#[verifier::external_fn_specification]
pub fn ex_f64_infinity() -> (r: f64)
    ensures
        r.to_bits_spec() == 0x7FF0_0000_0000_0000u64,
{
    f64::INFINITY
}

#[verifier::external_fn_specification]
pub fn ex_f64_neg_infinity() -> (r: f64)
    ensures
        r.to_bits_spec() == 0xFFF0_0000_0000_0000u64,
{
    f64::NEG_INFINITY
}

#[verifier::external_fn_specification]
pub fn ex_f64_sqrt_2() -> (r: f64)
    ensures
        r.to_bits_spec() == 0x3FF6_A09E_667F_3BCDu64,
{
    core::f64::consts::SQRT_2
}

#[verifier::external_fn_specification]
pub fn ex_f64_log2_e() -> (r: f64)
    ensures
        r.to_bits_spec() == 0x3FF7_1547_652B_82FEu64,
{
    core::f64::consts::LOG2_E
}

#[verifier::external_fn_specification]
pub fn ex_f64_log2_10() -> (r: f64)
    ensures
        r.to_bits_spec() == 0x400A_934F_0979_A371u64,
{
    core::f64::consts::LOG2_10
}

#[verifier::external_fn_specification]
pub fn ex_f32_max() -> (r: f32)
    ensures
        r.to_bits_spec() == 0x7F7F_FFFFu32,
{
    f32::MAX
}

#[verifier::external_fn_specification]
pub fn ex_f32_min() -> (r: f32)
    ensures
        r.to_bits_spec() == 0xFF7F_FFFFu32,
{
    f32::MIN
}

/// IEEE-754 binary64 comparison against zero (`== 0.0`, `< 0.0`, `> 0.0`).
///
/// Rust RFC 3514 guarantees deterministic IEEE-754 comparison semantics; `vstd` leaves
/// `eq_ensures`/`lt_ensures`/`gt_ensures` uninterpreted specifically for user-supplied axioms.
pub broadcast axiom fn axiom_f64_eq_zero(x: f64, z: f64, o: bool)
    requires
        #[trigger] vstd::std_specs::cmp::eq_ensures::<f64>(x, z, o),
        z.to_bits_spec() == 0u64,
    ensures
        o <==> (!x.is_nan_spec() && x.to_bits_abs_spec() == 0u64),
;

pub broadcast axiom fn axiom_f64_lt_zero(x: f64, z: f64, o: bool)
    requires
        #[trigger] vstd::std_specs::cmp::lt_ensures::<f64>(x, z, o),
        z.to_bits_spec() == 0u64,
    ensures
        o <==> (!x.is_nan_spec() && x.is_sign_negative_spec() && x.to_bits_abs_spec() > 0u64),
;

pub broadcast axiom fn axiom_f64_gt_zero(x: f64, z: f64, o: bool)
    requires
        #[trigger] vstd::std_specs::cmp::gt_ensures::<f64>(x, z, o),
        z.to_bits_spec() == 0u64,
    ensures
        o <==> (!x.is_nan_spec() && !x.is_sign_negative_spec() && x.to_bits_abs_spec() > 0u64),
;

/// Bit pattern of the literal `0.0_f64` (`+0.0` is all-zero bits in IEEE-754 binary64).
pub axiom fn axiom_f64_zero_bits()
    ensures
        (0.0f64).to_bits_spec() == 0u64,
;

pub broadcast group group_ieee_f64_zero_axioms {
    axiom_f64_eq_zero,
    axiom_f64_lt_zero,
    axiom_f64_gt_zero,
}

// ---------------------------------------------------------------------------
// Slice and Option helpers missing from `vstd`
// ---------------------------------------------------------------------------

pub assume_specification<T>[ <[T]>::split_last ](slice: &[T]) -> (res: Option<(&T, &[T])>)
    ensures
        slice@.len() == 0 ==> res is None,
        slice@.len() > 0 ==> (res matches Some((last, init))
            && *last == slice@.last()
            && init@ == slice@.drop_last()),
;

pub assume_specification<T, const N: usize>[ <[T]>::first_chunk::<N> ](
    slice: &[T],
) -> (res: Option<&[T; N]>)
    ensures
        slice@.len() < N ==> res is None,
        slice@.len() >= N ==> (res matches Some(chunk)
            && chunk@ == slice@.subrange(0, N as int)),
;

pub assume_specification<T, const N: usize>[ <[T]>::first_chunk_mut::<N> ](
    slice: &mut [T],
) -> (res: Option<&mut [T; N]>)
    ensures
        old(slice)@.len() < N ==> res is None && final(slice)@ == old(slice)@,
        old(slice)@.len() >= N ==> (res matches Some(chunk)
            && chunk@ == old(slice)@.subrange(0, N as int)
            && final(slice)@.len() == old(slice)@.len()
            && final(slice)@ == final(chunk)@ + old(slice)@.subrange(N as int, old(slice)@.len() as int)),
;

pub assume_specification<T, const N: usize>[ <[T]>::last_chunk::<N> ](
    slice: &[T],
) -> (res: Option<&[T; N]>)
    ensures
        slice@.len() < N ==> res is None,
        slice@.len() >= N ==> (res matches Some(chunk)
            && chunk@ == slice@.subrange(slice@.len() - N as int, slice@.len() as int)),
;

pub assume_specification<T, const N: usize>[ <[T]>::split_first_chunk::<N> ](
    slice: &[T],
) -> (res: Option<(&[T; N], &[T])>)
    ensures
        slice@.len() < N ==> res is None,
        slice@.len() >= N ==> (res matches Some((chunk, tail))
            && chunk@ == slice@.subrange(0, N as int)
            && tail@ == slice@.subrange(N as int, slice@.len() as int)),
;

pub assume_specification<T>[ <[T]>::split_at_mut_checked ](
    slice: &mut [T],
    mid: usize,
) -> (res: Option<(&mut [T], &mut [T])>)
    ensures
        mid > old(slice)@.len() ==> res is None && final(slice)@ == old(slice)@,
        mid <= old(slice)@.len() ==> (res matches Some((a, b))
            && a@ == old(slice)@.subrange(0, mid as int)
            && b@ == old(slice)@.subrange(mid as int, old(slice)@.len() as int)
            && final(a)@.len() == a@.len()
            && final(b)@.len() == b@.len()
            && final(slice)@ == final(a)@ + final(b)@),
;

pub assume_specification<T: Clone>[ <[T]>::fill ](slice: &mut [T], value: T)
    ensures
        final(slice)@.len() == old(slice)@.len(),
        forall|i: int| 0 <= i < final(slice)@.len() ==> #[trigger] final(slice)@[i] == value,
;

pub assume_specification<T, const N: usize>[ <[T]>::as_chunks::<N> ](
    slice: &[T],
) -> (res: (&[[T; N]], &[T]))
    requires
        N > 0,
    ensures
        res.0@.len() == slice@.len() / (N as nat),
        res.1@.len() == slice@.len() % (N as nat),
        forall|i: int, j: int|
            0 <= i < res.0@.len() && 0 <= j < N ==> #[trigger] res.0@[i]@[j] == slice@[i * (N as int) + j],
        forall|k: int|
            0 <= k < res.1@.len() ==> #[trigger] res.1@[k] == slice@[res.0@.len() * (N as int) + k],
;

pub assume_specification<T, const N: usize>[ <[T]>::as_chunks_mut::<N> ](
    slice: &mut [T],
) -> (res: (&mut [[T; N]], &mut [T]))
    requires
        N > 0,
    ensures
        res.0@.len() == old(slice)@.len() / (N as nat),
        res.1@.len() == old(slice)@.len() % (N as nat),
        forall|i: int, j: int|
            0 <= i < res.0@.len() && 0 <= j < N ==> #[trigger] res.0@[i]@[j] == old(slice)@[i * (N as int) + j],
        forall|k: int|
            0 <= k < res.1@.len() ==> #[trigger] res.1@[k] == old(slice)@[res.0@.len() * (N as int) + k],
        final(res.0)@.len() == res.0@.len(),
        final(res.1)@.len() == res.1@.len(),
        final(slice)@.len() == old(slice)@.len(),
        forall|i: int, j: int|
            0 <= i < final(res.0)@.len() && 0 <= j < N ==> #[trigger] final(slice)@[i * (N as int) + j]
                == final(res.0)@[i]@[j],
        forall|k: int|
            0 <= k < final(res.1)@.len() ==> #[trigger] final(slice)@[final(res.0)@.len() * (N as int) + k]
                == final(res.1)@[k],
;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_none_or ](
    opt: Option<T>,
    f: F,
) -> (res: bool)
    requires
        opt is Some ==> f.requires((opt.unwrap(),)),
    ensures
        opt is None ==> res == true,
        opt is Some ==> f.ensures((opt.unwrap(),), res),
;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](
    opt: Option<T>,
    f: F,
) -> (res: bool)
    requires
        opt is Some ==> f.requires((opt.unwrap(),)),
    ensures
        opt is None ==> res == false,
        opt is Some ==> f.ensures((opt.unwrap(),), res),
;

} // verus!
