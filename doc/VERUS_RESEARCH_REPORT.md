# Verus Formal Verification of `lerc-rs`: Research Report & Clean-Slate Redesign Guide

**Branch:** `verus` (branched from `main` at `f53435b`)  
**Verifier:** Verus `0.2026.12.20.7c69201` (release profile, Rust toolchain `1.100.1-x86_64-unknown-linux-gnu`)  
**Target Crate:** `rust/` (`lerc-rs` v4.3.0, Rust Edition 2024, `#![no_std]` + `alloc`, zero external Cargo dependencies)  
**Driver Script:** [`rust/verus_verify.sh`](../rust/verus_verify.sh)  

---

## 1. Executive Summary

We retrofitted [Verus](https://github.com/verus-lang/verus) formal verification onto the existing pure-Rust C ABI implementation of Esri's LERC codec (`rust/src/`, 12,944 baseline non-test LOC across 23 Rust files) while strictly preserving **zero external Cargo dependencies**, `#![forbid(unsafe_code)]` on all codec modules, Rust Edition 2024 Clippy cleanliness (`-D warnings`), and 100% C ABI and byte-for-byte C++ fixture parity.

### Headline Results

| Metric | Result |
| :--- | :--- |
| **Verus crate verification result** | **`977 verified, 0 errors`** (0 warnings, 0 trigger notes) |
| **SMT-checked functions / lemmas / consts** | **612** individual items across 22 code modules |
| **Verified executable functions** | **311 / 399** non-test `fn` bodies (**77.9%** crate-wide; **100%** in 17 of 22 code modules) |
| **Full-crate verification wall time** | **17.6 s** (23 threads; 71.1 s CPU; 73.3M Z3 rlimit; **0** `rlimit` overrides) |
| **Proof/spec code expansion** | `12,944` -> `18,757` LOC (**+5,813 LOC**, +44.9%, incl. 432 LOC in `verus_std_specs.rs`) |
| **Trusted escape hatches (`admit`/`assume`)** | **`0` `admit()`**, **`0` `assume()`**, **`0` `exec_allows_no_decreases_clause`** |
| **Isolated TCB (`verus_std_specs.rs`)** | 41 `assume_specification`, 8 `external_fn_specification`, 4 broadcast IEEE-754 `axiom fn` |
| **Explicitly unverified inner/boundary code** | 7 `external_body` `fn` bodies (plus 1 const table & 1 trait sig = 9 attrs), 7 `external` helpers, 74 unannotated boundary `fn`s (mostly `ByteSink` closures & `unsafe` FFI) |
| **Regression & ABI suite** | `cargo test` (102/102), prefixed `cargo test --lib` (99/99), `cargo clippy --all-targets -- -D warnings` (0 warnings), `header_parity_test.sh` (OK), C++ `c_api_smoke_test` (PASS) |
| **Real bugs / subtleties uncovered** | **2** (17-bit odd-straggler carry bug in Esri C++ Fletcher-32 with 515-byte counterexample; latent `usize::MAX` `saturating_mul` overflow corner case in `fpl::get_best_level`) |

### Bottom-Line Assessment

Verus proved **remarkably effective** for verifying binary parsers, bit-level codecs, overflow-free dimension/allocation guards, termination on untrusted inputs, bit-vector bijections, exact serialized byte-count agreements, and FFI anti-aliasing logic—all in under 20 seconds end-to-end. At the same time, retrofitting Verus onto an already-written, performance-tuned C++-to-Rust port exposed clear structural walls: higher-order `&mut [u8]` closure traits (`ByteSink`), `chunks_exact_mut` / macro-unrolled inner loops, uninterpreted floating-point arithmetic, Rust Edition 2024 `let`-chain conflicts with Clippy, `vstd` standard-library gaps, and global Z3 rlimit sensitivity around nested `wrapping_*` arithmetic.

---

## 2. Methodology & Zero-Dependency Architecture

### 2.1 Zero-Dependency Conditional Integration (`cfg(verus_keep_ghost)`)

`lerc-rs` has a strict policy of zero external Cargo dependencies. Rather than adding `vstd`/`builtin` to `Cargo.toml`, every specification, invariant, lemma, and proof block is conditionally compiled under Verus's built-in `verus_keep_ghost` cfg flag:

- `rust/Cargo.toml` registers `'cfg(verus_keep_ghost)'` under `[lints.rust] unexpected_cfgs.check-cfg` so normal `cargo build` / `cargo clippy` emits zero warnings.
- `rust/src/lib.rs` imports `vstd::prelude::*` and declares `pub(crate) mod verus_std_specs;` exclusively under `#[cfg(verus_keep_ghost)]`.
- Functions and `impl` blocks use `#[cfg_attr(verus_keep_ghost, verus_verify)]` and `#[cfg_attr(verus_keep_ghost, verus_spec(...))]`; ghost specs and lemmas live in `#[cfg(verus_keep_ghost)] verus! { ... }` blocks; inline proof hints use `#[cfg(verus_keep_ghost)] proof! { ... }` and `proof_decl! { ... }`.
- `rust/verus_verify.sh` drives verification either via `verus` on `PATH` or directly via `VERUS_SYSROOT=...` (invoking `rust_verify` without requiring `rustup`).

> **Important flag subtlety:** Passing `--cfg verus_keep_ghost_body` manually to `rust_verify` breaks `verus_spec` on `pub const fn` with Rust `E0015` ("cannot call non-const fn in constant functions"). Invoking `rust_verify` with `--cfg verus_keep_ghost` alone (without `verus_keep_ghost_body`) matches upstream `verus` driver behavior and verifies `pub const fn` items cleanly.

### 2.2 Isolated Trusted Computing Base (`rust/src/verus_std_specs.rs`)

All trusted specifications for missing `core`/`alloc` standard-library methods and IEEE-754 float primitives are quarantined in a single 432-LOC file, [`rust/src/verus_std_specs.rs`](../rust/src/verus_std_specs.rs):

- **41 `assume_specification` entries** covering missing `vstd` specs:
  - Integer arithmetic: `usize::div_ceil`, `i16::unsigned_abs`, `i32::wrapping_neg`, `u128::isqrt`.
  - Byte conversions: `{u128, i8, i16, i32, f32, f64}::from_le_bytes`, `{i8, u8, u16, i16, u32, i32, u64, f32, f64}::to_le_bytes`.
  - Float bit/classification methods: `{f32, f64}::{to_bits, from_bits, is_nan, is_infinite}`, `f64::is_finite`.
  - Slice helpers: `<[T]>::{split_last, first_chunk, first_chunk_mut, last_chunk, split_first_chunk, split_at_mut_checked, fill, as_chunks, as_chunks_mut}`.
  - Option helpers: `Option::{is_none_or, is_some_and}`.
- **8 `external_fn_specification` entries** pinning exact IEEE-754 bit patterns of `f64::{NAN, INFINITY, NEG_INFINITY, SQRT_2, LOG2_E, LOG2_10}` and `f32::{MAX, MIN}`.
- **4 broadcast `axiom fn` entries** capturing IEEE-754 ordering against `0.0` (e.g., positive finite `x > 0.0` has sign bit `0` and non-zero payload; `f64::from_bits(b)` ordering for `sqrt_f64`/`log2_f64`). Originally sketched as `proof fn { admit(); }`, these were converted to explicit `pub broadcast axiom fn` declarations so the crate contains **zero `admit()` and zero `assume()` calls**.

### 2.3 Verification Strategy

We verified bottom-up in dependency order:
1. **Leaf types & safety limits:** `c_types`, `error`, `limits`, `checksum`, `bitmask`.
2. **Core compression primitives:** `rle`, `lerc1::bitstuffer`, `bitstuffer2`, `fpl::{predictor, unit_types, esri_huffman, compression, mod}`, `huffman`.
3. **Container & multi-band codecs:** `lerc2::{header, ranges}`, `lerc1::{cntz_image, decode}`, `lerc2::{decode, encode}`, `codec`, `ffi`.

Each stateful type (`BitMask`, `ByteReader`, `LibcxxMaxHeap`, `HuffmanBitWriter`, `HuffmanBitDecoder`, `CntZImage`, `Lerc2Decoder`, `Lerc2Encoder`) carries a `spec fn inv(&self) -> bool` structural invariant preserved across every method—including error paths (`Err(...)`).

---

## 3. Quantitative Coverage Breakdown

Verus reports **`977 verified, 0 errors`** at the verification-condition (VC) level (which counts function bodies, termination checks, trait conformance checks, and const initializers separately). Below is the exact per-file breakdown combining `git diff main` line counts, non-test executable function classification, and Verus's `--output-json` SMT breakdown (`612` SMT-checked functions/lemmas/consts totaling `20.7 s` summed across 23 threads, `17.6 s` wall-clock):

| File (`rust/src/`) | Base LOC | Now LOC | Delta | VerFn | ExtB | Ext | Unan | Spec | Proof | SMT Items | SMT ms | Z3 RLimit |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `bitmask.rs` | 264 | 710 | +446 | 22 | 0 | 0 | 0 | 6 | 5 | 32 | 770 | 2,638,965 |
| `bitstuffer2.rs` | 667 | 1,114 | +447 | 20 | 0 | 0 | 0 | 0 | 1 | 23 | 2,484 | 7,525,569 |
| `c_types.rs` | 54 | 99 | +45 | 0 | 0 | 0 | 0 | 0 | 1 | 21 | 6 | 9,869 |
| `checksum.rs` | 77 | 553 | +476 | 3\* | 0 | 0 | 0 | 6 | 7 | 13 | 1,114 | 9,603,120 |
| `codec.rs` | 1,946 | 2,046 | +100 | 11 | 0 | 0 | 33 | 0 | 1 | 24 | 510 | 1,553,735 |
| `error.rs` | 128 | 269 | +141 | 8 | 0 | 0 | 0 | 5 | 2 | 16 | 65 | 128,788 |
| `ffi.rs` | 1,252 | 1,346 | +94 | 2 | 0 | 0 | 31 | 3 | 0 | 3 | 66 | 204,393 |
| `fpl/compression.rs` | 139 | 164 | +25 | 3 | 0† | 0 | 0 | 0 | 0 | 4 | 52 | 129,205 |
| `fpl/esri_huffman.rs` | 328 | 440 | +112 | 6 | 0 | 0 | 0 | 0 | 0 | 11 | 680 | 2,370,684 |
| `fpl/mod.rs` | 621 | 1,071 | +450 | 16 | 0 | 0 | 0 | 9 | 4 | 32 | 2,611 | 7,368,192 |
| `fpl/predictor.rs` | 67 | 108 | +41 | 4 | 0 | 0 | 0 | 1 | 0 | 8 | 19 | 36,975 |
| `fpl/unit_types.rs` | 332 | 600 | +268 | 21 | 0 | 0 | 0 | 6 | 3 | 30 | 523 | 1,526,105 |
| `huffman.rs` | 1,127 | 1,751 | +624 | 33 | 1 | 1 | 1‡ | 8 | 0 | 53 | 3,410 | 13,072,192 |
| `lerc1/bitstuffer.rs` | 115 | 166 | +51 | 3 | 0 | 0 | 0 | 0 | 0 | 3 | 254 | 748,164 |
| `lerc1/cntz_image.rs` | 496 | 876 | +380 | 14 | 0 | 0 | 0 | 4 | 1 | 38 | 1,511 | 5,252,259 |
| `lerc1/decode.rs` | 308 | 452 | +144 | 8 | 0 | 0 | 0 | 0 | 0 | 16 | 479 | 1,230,769 |
| `lerc1/mod.rs` | 25 | 25 | +0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `lerc2/decode.rs` | 1,073 | 1,411 | +338 | 35 | 3§ | 0 | 0 | 2 | 0 | 106 | 1,698 | 4,791,332 |
| `lerc2/encode.rs` | 2,288 | 2,523 | +235 | 38 | 3 | 6 | 2‡ | 2 | 0 | 91 | 1,369 | 3,962,318 |
| `lerc2/header.rs` | 466 | 651 | +185 | 13 | 0 | 0 | 0 | 3 | 0 | 23 | 1,085 | 4,070,170 |
| `lerc2/mod.rs` | 31 | 31 | +0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `lerc2/ranges.rs` | 282 | 400 | +118 | 10 | 0 | 0 | 0 | 0 | 0 | 13 | 334 | 735,431 |
| `lib.rs` | 80 | 87 | +7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `limits.rs` | 527 | 1,034 | +507 | 34 | 0 | 0 | 7 | 1 | 1 | 42 | 1,154 | 4,696,322 |
| `rle.rs` | 251 | 398 | +147 | 7 | 0 | 0 | 0 | 0 | 0 | 10 | 523 | 1,650,022 |
| `verus_std_specs.rs` | 0 | 432 | +432 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **TOTAL** | **12,944** | **18,757** | **+5,813** | **311** | **7** | **7** | **74** | **56** | **26** | **612** | **20,717** | **73,304,579** |

Notes:
- \* `checksum.rs` has 3 verified executable functions (`fletcher_word`, `fletcher_block8_contrib`, `compute_checksum_fletcher32`) plus 6 `spec fn`s and 7 `proof fn`s (13 SMT items total including const `FLETCHER_CHUNK_PAIRS`).
- † `fpl/compression.rs` verifies all 3 executable functions; only `const LOG2_INT_TABLE: [f64; 65]` carries `verus_verify(external_body)` (whose values derive from `LOG2_10`).
- § `lerc2/decode.rs` `ExtB = 3` exec bodies are `read_tile` (360-LOC multi-branch `chunks_exact_mut` fast path) plus the 2 1-line `Lerc2Scalar::write_exact` macro impls used solely inside `read_tile` (plus 1 `external_body` trait signature for `write_exact`).
- ‡ Trivial `Default::default()` impls (`huffman.rs`, `lerc2/encode.rs`) and `sort_quant_array` (`lerc2/encode.rs`, uses `sort_unstable_by` closure).
- `lerc1/bitstuffer.rs::read` is `#[cfg(test)]` only; all 3 non-test functions (`read_into`, `word_at`, `read_uint`) are verified.

### Complete Inventory of Unverified Code Boundaries

1. **Substantive `verus_verify(external_body)` functions (5 total):**
   - `huffman.rs`: `HuffmanBitDecoder::decode_delta_all_valid` (dispatches to 12x const-generic macro-unrolled `decode_delta_fixed` fast paths; contract preserves `dst@.len()` and `self.inv()`).
   - `lerc2/decode.rs`: `Lerc2Decoder::read_tile` (360 LOC of `chunks_exact_mut` + `BitStuffer2` / LUT / raw-copy branches; contract preserves `self.inv()` and `dst_bytes@.len()`).
   - `lerc2/encode.rs`: `compute_num_bytes_typed`, `encode_huffman`, `write_tiles` (encoder inner orchestration invoking `chunks_exact` and heuristic float optimization).
2. **`verus_verify(external)` helpers (7 total):**
   - `huffman.rs`: `decode_delta_fixed<STRIDE, BITS, LUT_LEN>` (only called by `decode_delta_all_valid`).
   - `lerc2/encode.rs`: `compute_min_max_ranges`, `try_bit_plane_compression`, `try_raise_max_z_error`, `compute_huffman_codes`, `get_valid_data_and_stats`, `quantize_slice` (only called by the 3 `external_body` encoder methods).
3. **Unannotated boundary layers (74 functions):**
   - `limits.rs` (7 fns): `ByteSink` trait and `impl ByteSink for [u8]` (higher-order `FnOnce(&mut [u8]) -> LercResult<R>` callbacks).
   - `codec.rs` (33 fns): Top-level `encode*`/`decode*` functions generic over `B: ByteSink` and `chunks_exact_mut` NaN/noData filter passes. (By contrast, `BlobInfo::write_*`, `get_blob_info`, `get_data_ranges`, `validate_common_params`, `prepare_4d_nodata_out`, `check_next_lerc2_band_header`, `widen_elem_to_f64`, `write_f64_bytes_across_split`, and the in-place widening non-overwrite lemma are all verified.)
   - `ffi.rs` (31 fns): `unsafe extern "C"` entry points, `OutBytes`/`UnalignedSlot` `MaybeUninit` wrappers, and `std::panic::catch_unwind` FFI guard. (By contrast, `ByteRange::overlaps` and `ensure_disjoint` are fully verified with bidirectional soundness + completeness.)

---

## 4. What Went Remarkably Well: Proven Properties & Real Findings

Rather than stopping at basic panic/overflow freedom, Verus allowed us to prove deep algebraic, wire-format, and security properties—and caught two real subtleties in the process.

### 4.1 Real Bug/Subtlety Discovered in Esri C++ Fletcher-32 (`Lerc2.cpp:1025-1032`)

While proving that the 8-way unrolled `checksum::compute_checksum_fletcher32` is bit-for-bit identical to Esri's reference C++ `Lerc2::ComputeChecksumFletcher32`, Verus initially **refused to prove** the naive textbook Fletcher-32 postcondition `sum1 <= 0xffff` after the odd-straggler fold!

Investigating the solver's counterexample uncovered a genuine edge case in Esri's C++ implementation:
- After the main 359-pair chunk loop, the single fold `sum1 = (sum1 & 0xffff) + (sum1 >> 16)` only guarantees `sum1 <= 0x1_fffe` (17 bits), not `<= 0xffff`.
- If the input has an odd trailing byte `b`, Esri adds `b << 8` (`<= 0xff00`) directly to `sum1` and performs only **one** final fold `sum1 = (sum1 & 0xffff) + (sum1 >> 16)` before returning `(sum2 << 16) | sum1`.
- **Concrete 515-byte counterexample** (empirically verified against both C++ and Rust):
  ```text
  input = b"\xff\xff" * 256 + b"\x01\x00" + b"\xff"   (515 bytes)
  ```
  After the chunk fold: `sum1 = 0x100ff`. Adding the odd straggler `0xff00` yields `sum1 = 0x1ffff`. The single final fold produces `sum1 = 0x10000` (17 bits!) and `sum2 = 0x101`, so `(sum2 << 16) | sum1` evaluates to **`0x0101_0000`** instead of textbook Fletcher-32 `0x0101_0001`. Whenever `sum2` is even, bit 16 of `sum1` actually ORs into the LSB of `sum2`!
- Because LERC2 wire compatibility requires matching Esri C++ bit-for-bit, we formalized Esri's exact single-fold specification (`spec_fletcher32_exact`) and formally proved **bit-for-bit `u32` equivalence** between the 8-way unrolled Rust implementation and the C++ reference—including proving that `FLETCHER_CHUNK_PAIRS = 359` can never overflow `u32` (`lemma_block8_no_u32_overflow`, `lemma_rem1_no_u32_overflow`).

### 4.2 Latent `usize::MAX` Overflow Corner Case Caught in `fpl::get_best_level`

In `rust/src/fpl/mod.rs`, `get_best_level` originally computed:
```rust
while count.saturating_mul(BLOCK_TARGET_SIZE) > size && count > 0 {
    count -= 1;
}
let remaining = size - count * BLOCK_TARGET_SIZE;
```
Verus rejected `count * BLOCK_TARGET_SIZE` as potentially overflowing `usize`: if `size == usize::MAX` and `count * BLOCK_TARGET_SIZE` exceeds `usize::MAX`, `saturating_mul` clamps to `usize::MAX <= size`, exiting the loop immediately and overflowing the plain multiplication on the next line. Replacing it with `let used = count.saturating_mul(BLOCK_TARGET_SIZE); let remaining = size.saturating_sub(used);` eliminated the latent trap cleanly.

### 4.3 High-Value Functional & Security Theorems Proven

| Domain | Module | Formal Guarantee Proven |
| :--- | :--- | :--- |
| **Checksum Equivalence** | `checksum.rs` | Exact bit-for-bit `u32` equivalence of 8-way unrolled `compute_checksum_fletcher32` to Esri C++ reference + `FLETCHER_CHUNK_PAIRS = 359` overflow safety. |
| **FPL Bit-Vector Bijections** | `fpl/unit_types.rs` | `lemma_move_bits_bijection`, `lemma_sub32_add32_invertible`, `lemma_sub64_add64_invertible` (exact 32/64-bit IEEE-754 sign-magnitude bit-shuffle invertibility via Z3 `bit_vector`). |
| **FPL Byte-Level Invertibility** | `fpl/mod.rs` | `lemma_restore_n_inverts_derivative_n`: `restore_sequence(set_derivative(orig, level), level) == orig` for every byte slice and derivative order `level`. |
| **Exact Serialized Size Parity** | `lerc2/header.rs`, `fpl/mod.rs` | `Lerc2HeaderInfo::header_size` equals exact bytes written by `write_header` and consumed by `read_header`; `LosslessFpCompression::compressed_length` equals exact bytes emitted by `encode_huffman_flt`. |
| **Wire-Type Roundtrip** | `lerc2/header.rs` | `reduce_data_type(z, dt)` returns `(bits67, dt_r)` satisfying `spec_data_type_used(dt, bits67) == Some(dt_r)` and `dt_r.size_bytes() <= dt.size_bytes()`. |
| **FFI Anti-Aliasing Guard** | `ffi.rs` | `ensure_disjoint(mut_ranges, read_ranges)` is **sound and complete**: `ret is Ok <==> mut_ranges pairwise non-overlapping && disjoint from read_ranges` (including exact `u128` overflow-free interval arithmetic). |
| **In-Place Widening Safety** | `codec.rs` | `lemma_widen_inplace_no_overwrite`: reverse-order in-place widening (`decodeToDouble`) of `[elem_size]` -> `[8]` bytes never overwrites any unread tail element. |
| **BitMask Bit-Level Framing** | `bitmask.rs` | `set_valid`/`set_invalid` modify only the target bit `k`, preserving every other bit `j != k`; `count_valid_bits() <= num_pixels()`; `from_valid_bytes` and `write_valid_bytes` exact framing. |
| **Dimension & Alloc Guards** | `limits.rs` | Exact bidirectional specs for `check_dimensions` (LERC2 2 GB/band & `isize::MAX` bounds) and `check_lerc1_dimensions` (`40_000` dim & 8-byte CntZ pixel cap), plus pure-core IEEE-754 `floor`/`abs`/`round`/`sqrt`/`log2` panic-freedom. |
| **Adversarial Termination** | `rle.rs`, `fpl/esri_huffman.rs`, `huffman.rs`, `lerc1/*`, `lerc2/ranges.rs` | Explicit `decreases` proofs guaranteeing termination on arbitrary corrupt/hostile inputs across RLE, PackBits, Huffman tree/LUT decoding (`IteratorSpec::remaining`), `LibcxxMaxHeap`, `tree_to_lut`, and LERC1/LERC2 multi-band header scanners. |
| **Enum & ABI Bijections** | `c_types.rs`, `error.rs` | `DataType::from_u32`/`as_u32` bijection on `0..=7`; `ErrCode::as_status` injectivity; C header constant assertions. |

---

## 5. Friction, Blockers, and Verus Compiler Bugs Encountered

Retrofitting Verus onto an existing Rust 2024 codebase surfaced **four distinct categories of friction** that consumed the majority of engineering time.

### 5.1 Verus Compiler Bugs & ICEs

1. **Proc-macro panic on wildcard closure parameters (`Pat::Wild`):**  
   Using `.ok_or_else(|_| ErrCode::Failed)` inside a `#[verus_spec]` function panics Verus's macro rewriter at `builtin_macros/src/attr_rewrite.rs:627:25: unexpected pattern in closure argument: Pat::Wild`.  
   *Workaround:* Replace `.ok_or_else(|_| ...)` with `.ok_or(...)` or named parameter `|_e|`.
2. **`--profile` ICE on quantified functions:**  
   Running Verus with `--profile` to diagnose an rlimit timeout in `compute_checksum_fletcher32` crashed `rust_verify` with an ICE: `rust_verify/src/verifier.rs:748:36: Failed to find quantifier user_no_function_0`.
3. **`--cfg verus_keep_ghost_body` breaks `pub const fn`:**  
   Manually passing `--cfg verus_keep_ghost_body` alongside `--cfg verus_keep_ghost` causes `#[verus_spec]` on `pub const fn` (`error.rs`) to fail with Rust `E0015`.

### 5.2 Active Conflict Between Verus, Rust Edition 2024, and Clippy

This was the single sharpest ergonomic surprise of the project: **Rust 2024's Clippy actively fights Verus-compatible Rust syntax.**

1. **`let`-chains vs. `clippy::collapsible_if` & `clippy::single_match` (Catch-22 cycle):**  
   Verus rejects Rust 2024 `let`-chains (`if a && let Some(x) = b`) with `Verus does not currently support let expressions in conditions`. Rewriting them to nested `if`s triggers `clippy::collapsible_if` (which suggests collapsing back to a `let`-chain!). Rewriting to `match opt { Some(x) => { ... } None => {} }` triggers `clippy::single_match` (which suggests rewriting back to nested `if let`!).  
   *Clean idioms that satisfy both Verus and Clippy without `#[allow]`*:
   - `let Some(x) = opt else { continue; };` (inside loops / early return).
   - `match opt { Some(x) if cond => { ... } _ => {} }` (guard prevents `single_match`).
2. **`RangeInclusive::contains` vs. `clippy::manual_range_contains`:**  
   `vstd` lacks a spec for `RangeInclusive::contains`, forcing `(0..=6).contains(&v)` to be expanded to `v >= 0 && v <= 6`. Clippy immediately flags every expansion as `clippy::manual_range_contains`. All **5** `#[allow(clippy::...)]` attributes added on this branch are `#[allow(clippy::manual_range_contains)]` for this exact reason (preferred over enlarging the TCB with a generic `assume_specification`).
3. **`clippy::indexing_slicing` vs. Verus-verified bounds:**  
   `lerc-rs` denies `clippy::indexing_slicing` crate-wide. Even when Verus formally proves `0 <= i < 10 == magic.len()`, Clippy rejects `magic[i]`, requiring either `.get(i)` or constant-index comparisons (`magic[0]..magic[9]`).
4. **Ghost-only variables under non-Verus builds:**  
   Capturing `let old_b = *byte;` or naming `for i in 0..n` purely for `#[cfg(verus_keep_ghost)]` proof blocks triggers `unused_variables` in normal Cargo builds. Fix: use `#[cfg(verus_keep_ghost)] proof_decl! { let ghost old_b = *byte; }` or `_i` prefixes.
5. **Unary float negation unsupported:**  
   `-f64::from(f32::MAX)` fails with `Verus does not currently support unary negation of floating point values`. Fix: use `f64::from(f32::MIN)` (which is `-f32::MAX` in IEEE-754).

### 5.3 Verus Borrow-Checker, Proof, and SMT Solver Pitfalls

1. **Global Z3 context sensitivity & nested `wrapping_*` explosion:**  
   `checksum::fletcher_block8_contrib` initially contained 21 nested `.wrapping_add`/`.wrapping_mul` calls. Standalone verification of `checksum` passed in 2.3 s, but once `verus_std_specs.rs` grew to 41 specs in full-crate runs, `fletcher_block8_contrib` hit `rlimit exceeded` at **46.2 million rlimit** (>3.5 s)! Why? Every `wrapping_*` introduces modular `% 2^32` branching in SMT, which multiplies combinatorially with crate-wide axioms. Replacing the 21 unnecessary `wrapping_*` calls with plain Verus-verified `+` and `*` (which Verus proves cannot overflow since `36 * 0xffff << u32::MAX`, producing identical release assembly) plus factoring out a `#[inline] fn fletcher_word` cut `fletcher_block8_contrib` to **30 ms** and shaved **38 million rlimit** off the full-crate run!
2. **Mutable sub-slice borrows across loops with `?`:**  
   Holding `let dst = dst_bytes.get_mut(..n).ok_or(ErrCode::Failed)?;` across a loop containing `?` early returns causes Verus's prophecy/mut-ref encoding to lose `final(dst_bytes)@.len() == old(dst_bytes)@.len()` on early-return paths. Indexing `dst_bytes.get_mut(pos)` inside the loop (or writing directly through `&mut [u8]`) preserves the length invariant cleanly.
3. **Rebinding `&mut [T]` in loops:**  
   `while !rem.is_empty() { let (row, next) = rem.split_at_mut(cols); ...; rem = next; }` loses `final(words)@.len() == old(words)@.len()`. Using an explicit `row_idx` loop with `words.split_at_mut(row_idx * cols)` verifies immediately.
4. **`for x in slice_mut` vs. `for x in slice_mut.iter_mut()`:**  
   `for x in slice_mut` triggers a spurious `invariant not satisfied before loop`; `.iter_mut()` works cleanly.
5. **`const X: usize = 1 << 15;` hides constants from Z3:**  
   Bit-shift expressions in `const` initializers are opaque to Z3 linear arithmetic; writing `const MAX_HISTO_SIZE: usize = 32_768;` fixed ~12 false overflow failures in `huffman.rs` simultaneously.
6. **`by (bit_vector)` rejects struct field expressions:**  
   Expressions like `self.bit_pos` or `entry.code` inside `assert(...) by (bit_vector)` are rejected; fields must be copied into local variables first.
7. **`#[derive(PartialEq)]` on enums outside `verus!` is uninterpreted:**  
   Checking `if header.dt != expected_dt` in `lerc2/decode.rs` did not establish `header.dt == expected_dt` on the fall-through path because derived `PartialEq` carries no `PartialEqSpec`. Comparing `header.dt.as_u32() != expected_dt.as_u32()` plus `lemma_data_type_bijection` solved it with zero TCB expansion.
8. **`by (nonlinear_arith)` isolation & commutativity:**  
   `by (nonlinear_arith)` only sees facts explicitly listed in its `requires`, so integer-to-`usize` casts (`w == n_cols as usize`) require `n_cols > 0` inside the `requires`, and Z3 linear mode will not automatically equate `(height * width)` with an invariant stated as `(width * height)`.

### 5.4 Hard Architectural Walls in `vstd` & Verus Today

1. **Higher-order closure traits (`ByteSink`):**  
   `limits::ByteSink::with_zeroed_range<R, F: FnOnce(&mut [u8]) -> LercResult<R>>` is threaded through nearly all top-level encode/decode entry points in `codec.rs` (33 unannotated functions) so FFI can write directly into `MaybeUninit<u8>` output buffers without zero-copy overhead. Verus's closure-spec mechanism cannot ergonomically verify generic `FnOnce(&mut [u8])` trait methods across uninitialized FFI wrappers.
2. **Uninterpreted floating-point semantics:**  
   `vstd` models `f32`/`f64` arithmetic (`+`, `-`, `*`, `/`, `<`, casts) largely as uninterpreted functions. While bit-level operations (`to_bits`/`from_bits`) and non-overflowing control flow verify well, proving numeric LERC accuracy bounds (`|decode(encode(x)) - x| <= max_z_error`) or lossless float quantization correctness is out of reach of Verus's SMT backend without an external FP decision procedure.
3. **Missing iterator/slice adapters in `vstd`:**  
   `chunks_exact`, `chunks_exact_mut`, `chunks_mut`, `Iterator::copied`, `Iterator::step_by`, `Iterator::max`, `Option::as_deref`, `TryFrom<&[u8]> for [u8; N]`, and `Vec::capacity` lack built-in `vstd` specs.
4. **`unsafe` FFI + `MaybeUninit` + `catch_unwind`:**  
   Raw C pointer validation, unaligned reads/writes, `MaybeUninit<u8>` initialization tracking, and `std::panic::catch_unwind` in `ffi.rs` sit outside Verus's safe-Rust verification sweet spot (though the pure anti-aliasing check `ensure_disjoint` verified cleanly!).
5. **Toolchain distribution:**  
   Verus pins a specific `rustc` version (`1.100.1`) and prebuilt `vstd.vir` rather than running as a standard `cargo` subcommand against the host compiler (`1.97.1`), complicating local and CI environment setup.

---

## 6. How to Redo Verus Coverage for `lerc-rs` from Scratch

If starting `lerc-rs` with formal verification as a **first-class design goal** rather than a retrofit, six architectural changes would raise verified coverage from ~78% to **>95%**, unlock true **end-to-end encode-decode roundtrip proofs**, and cut proof-engineering effort roughly in half.

### 6.1 Split the Workspace into Three Crates

```text
rust/
├── lerc-core/   # 100% Verus-verified, #![forbid(unsafe_code)], 0 external_body
├── lerc-fast/   # Optional SIMD / macro-unrolled hot kernels + equivalence proofs
└── lerc-ffi/    # Thin unsafe extern "C" C-ABI & MaybeUninit shim (calls lerc-core)
```

- **`lerc-core`**: Pure safe Rust written directly in the Verus-verified subset. **Policy:** `0 admit()`, `0 assume()`, `0 external_body`, `0 external`. Every parser, encoder, decoder, bitmask, RLE, BitStuffer, Huffman, FPL, and LERC1/LERC2 state machine lives here.
- **`lerc-fast`**: Houses the handful of hot inner loops (`decode_delta_fixed`, tiled `read_tile` fast paths, 8-way unrolled Fletcher-32). Each fast kernel either carries a Verus **refinement/equivalence proof** against its `lerc-core` scalar reference (exactly as we did for `checksum::compute_checksum_fletcher32`!) or is guarded by differential fuzzing against the verified `lerc-core` reference implementation.
- **`lerc-ffi`**: Minimal `unsafe` C ABI layer (~300 LOC) responsible solely for pointer-to-slice conversion, `ensure_disjoint` (imported from verified `lerc-core`), `MaybeUninit` initialization, and `catch_unwind`. Keeping `unsafe` out of `lerc-core` keeps the verified compilation unit small, fast, and clean.

### 6.2 Eliminate Higher-Order `ByteSink` Closures

The #1 blocker in `codec.rs` (33 unannotated functions) was `ByteSink::with_zeroed_range<F: FnOnce(&mut [u8]) -> LercResult<R>>`.

- **From-scratch design:** Have `lerc-core` decode directly into `&mut [u8]` (initialized slices) and encode into `&mut Vec<u8>` or an explicit cursor struct `SliceWriter<'a> { buf: &'a mut [u8], pos: usize }`.
- Handle `MaybeUninit<u8>` **once** at the `lerc-ffi` boundary (either zeroing the exact validated output range upfront via `MaybeUninit::write_bytes` before handing `&mut [u8]` to `lerc-core`, or writing into a small fixed-size stack tile buffer and copying initialized bytes out).
- **Payoff:** Unlocks 100% verification of `codec.rs` with zero closure specs and zero `unsafe` in core logic.

### 6.3 Introduce an Explicit Tile/Block Intermediate Representation (IR)

Esri's C++ `Lerc2` interleaves statistics gathering, quantization heuristics, size estimation (`ComputeNumBytesNeededToWrite`), and byte-stream serialization (`WriteTiles`) inside monolithic 2,500-LOC stateful classes (`Lerc2Encoder`, `Lerc2Decoder`). That coupling makes proving `encoded_bytes.len() == compute_num_bytes_needed()` or `decode(encode(x)) == x` across LERC2 nearly impossible during a retrofit.

- **From-scratch design:** Split LERC2 into three clean pure stages:
  1. **Analysis / Planning (heuristic, float-heavy):** Produces an immutable `BandPlan` / `Vec<TilePlan>` (chosen `ImageEncodeMode`, block mode, quantized `Vec<u32>` arrays, Huffman table, FPL order). Because heuristics only affect compression ratio—not safety or wire validity—Verus only needs to prove `plan.is_valid()`!
  2. **Deterministic Serializer (`serialize_plan(&BandPlan, &mut Vec<u8>)`) & Exact Sizer (`plan_byte_len(&BandPlan) -> usize`):** Pure integer/byte code with **zero floats** (except copying raw `f64::to_le_bytes()` header fields). Here Verus can prove **exact size agreement** (`serialize_plan` emits exactly `plan_byte_len` bytes) and **valid wire framing**.
  3. **Deterministic Deserializer (`parse_band(&mut ByteReader) -> LercResult<BandPlan>`):** Pure inverse of stage 2. Because stages 2 and 3 operate on the same `BandPlan` IR, Verus can prove **true end-to-end lossless roundtrip theorems** (`parse_band(serialize_plan(plan)) == Ok(plan)`) compositionally—just as we already achieved for `fpl::set_derivative`/`restore_sequence`, `fpl::unit_types`, and `lerc2::header`!

### 6.4 Model Floats Explicitly as Bit Wrappers Where Possible

- Represent header/sentinel/FPL floats in `lerc-core` via a tiny transparent wrapper `F64Bits(u64)` / `F32Bits(u32)` for NaN checks, `no_data` bit equality, `floor_f64`/`sqrt_f64`/`log2_f64`, and byte serialization. Bit-exact predicates are 100% decidable in Z3 without float axioms!
- Isolate the ~50 lines of actual IEEE-754 floating-point quantization arithmetic (`(z - z_min) / (2.0 * max_z_error) + 0.5`) in a tiny `quantize` module with clear runtime bounds checks (`is_finite()`, clamping to `0..=max_val`). If formal proof of the `max_z_error` numeric bound is ever required, that tiny module can be checked independently with an IEEE-754-aware prover (e.g., Gappa, Coq+Flocq, or SMT `QF_FP`) rather than fighting Verus's uninterpreted floats.

### 6.5 Write in the Verus–Clippy Intersection & Manage Z3 Budgets Early

Adopt concrete coding conventions in `lerc-core` from day 1:
- **Avoid Rust 2024 `let`-chains** in verified crates (use `let ... else` or `match ... if`); configure crate-level `#![allow(clippy::manual_range_contains)]` (or wait for upstream `vstd` support) instead of scattering per-function allows.
- **Keep `const` bounds as plain decimal/hex literals** (`32_768`, not `1 << 15`).
- **Prefer verified `+`/`*` over `wrapping_*`** whenever values are provably bounded—this simultaneously proves overflow-freedom and prevents exponential SMT modular-arithmetic blowups (as demonstrated by the 100x speedup in `fletcher_block8_contrib`).
- **Never hold a mutable sub-slice borrow across a loop with `?`**, never rebind `&mut [T]` in a `while` loop, and always iterate mutable slices with `.iter_mut()`.
- **Keep functions small (~30–80 LOC) with `closed spec` invariants** so Z3 queries stay localized (target <500 ms and <2M rlimit per function, well below Verus's default rlimit).
- **Annotate `#[trigger]` explicitly** on all quantifiers and run Verus with `--triggers-mode strict` in CI.

### 6.6 CI & Governance for Long-Term Maintenance

If maintaining Verus verification continuously in CI:
1. Pin a single Verus release tarball + matching Rust toolchain in CI (cache `verus-sysroot`), running `./rust/verus_verify.sh --time-expanded` on every PR (our full-crate run takes only **~18 seconds**!).
2. Add an automated **TCB audit script** in CI that fails if:
   - Any `admit(`, `assume(`, `#[verifier::exec_allows_no_decreases_clause]`, or `#[verifier::rlimit(` appears anywhere in `rust/src/`.
   - Any `assume_specification`, `external_fn_specification`, or `axiom fn` appears outside `verus_std_specs.rs`.
   - Any new `external_body` or `external` is introduced without an explicit allowlist entry.
3. Periodically upstream `verus_std_specs.rs` entries (e.g., `as_chunks`, `div_ceil`, `from_le_bytes`/`to_le_bytes`, `RangeInclusive::contains`) to `verus-lang/verus` `vstd` to shrink the local TCB toward zero.

---

## 7. ROI Summary: Where Verus Shines vs. Diminishing Returns

| Component Class | Verus Effort | Verification Value | Recommendation |
| :--- | :---: | :---: | :--- |
| **Untrusted binary parsers** (`header`, `ranges`, `rle`, `bitstuffer*`, `cntz_image`, `esri_huffman`, `huffman` decode) | Low–Medium | **Very High** (eliminates OOB/overflow/DoS infinite loops on hostile files) | **Always verify 100%** |
| **Bit-level transforms & checksums** (`checksum`, `bitmask`, `fpl/unit_types`, `fpl/mod`) | Medium | **Very High** (exact bit-vector bijections, caught real C++ Fletcher-32 edge case & `usize::MAX` bug) | **Always verify 100%** |
| **Safety guards & FFI pre-checks** (`limits`, `error`, `c_types`, `ffi::ensure_disjoint`, `lemma_widen_inplace_no_overwrite`) | Low | **Very High** (machine-checked security boundary invariants) | **Always verify 100%** |
| **Stateful multi-branch codecs** (`lerc2/decode`, `lerc2/encode` orchestration) | Medium–High | **High** (structural invariants & length preservation, best paired with IR split) | **Verify via clean IR split** |
| **Macro-unrolled / SIMD inner loops** (`decode_delta_fixed`, `read_tile` fast paths) | High | **Medium** (better proven by equivalence to verified scalar spec or differential fuzzing) | **Isolate in `lerc-fast`** |
| **Float-heuristic encoder tuning & `unsafe` FFI glue** (`try_raise_max_z_error`, `catch_unwind`, `MaybeUninit`) | Very High | **Low** (Verus floats uninterpreted; `unsafe` FFI better covered by Miri + C++ ABI tests + FuzzTest) | **Keep thin & test with Miri/FuzzTest** |
