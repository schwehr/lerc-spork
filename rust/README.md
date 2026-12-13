# lerc-rs

Pure-Rust drop-in C ABI replacement for Esri LERC (v4.3.0, all 12 functions in `Lerc_c_api.h`).

## Safety & Licensing

* All core compression/decompression modules enforce `#![forbid(unsafe_code)]` and target `core` + `alloc` only (zero external Cargo crates).
* Minimal `unsafe` for C-pointer ABI translation is isolated to `src/ffi.rs` (`OutBytes` over `&mut [MaybeUninit<u8>]`, fallible `try_reserve_exact`, and `std::panic::catch_unwind` at every `extern "C"` boundary).
* Licensed under Apache-2.0 (see [LICENSE](../LICENSE) and [NOTICE](NOTICE)).

## Building & Testing

```bash
cargo test
RUSTFLAGS="--cfg=prefixed" cargo test --lib
cargo clippy --all-targets -- -D warnings
./header_parity_test.sh
```

(`rust/include/Lerc_c_api.h` mirrors `src/LercLib/include/Lerc_c_api.h` for standalone Cargo builds, enforced by `header_parity_test.sh`; re-copy if the upstream C header changes.)

To build the C ABI static library and run the C++ smoke test (`c_api_smoke_test.cpp`):

```bash
cargo build --release
g++ -std=c++20 -O2 -Wall -Wextra -Werror \
  -Iinclude c_api_smoke_test.cpp target/release/liblerc_rs.a \
  -lgtest -lgtest_main -lpthread -ldl -lm -o /tmp/c_api_smoke_test
/tmp/c_api_smoke_test
```

## Documented Divergences from C++ `LercLib/`

The Rust implementation preserves Linux `x86_64` non-FMA (`-ffp-contract=off`) C++ byte output on deterministic valid inputs and introduces only the intentional safety, bounds-checking, and bug-fix divergences below:

| Topic | Reference C++ (`LercLib/`) Behavior | `lerc-rs` Behavior |
|---|---|---|
| **Caller buffers on error** | May partially write multi-band `numBytes`, `pMins`/`pMaxs`, or `pOutBuffer`; keeps `infoArray`/`dataRangeArray` untouched on `lerc_getBlobInfo` error and zeroes `*nBytesWritten` upfront. | Sets `*nBytesWritten = 0` upfront on encode error; keeps `infoArray`/`dataRangeArray` untouched on `lerc_getBlobInfo` error; other caller output buffers are unspecified on error. |
| **OOM & `lerc_assert` / `assert`** | `fpl_*` throws C++ exceptions (`lerc_assert`), calls `abort()` (`assert()`), or dereferences `NULL` on OOM. | Fallible allocation (`try_reserve_exact`) and checked bounds throughout; returns `ErrCode::Failed` (`1`) cleanly with zero panics or unwinds across `extern "C"`. |
| **FPL lookahead padding & MSan hygiene** | Sub-codecs may leave uninitialized lookahead tail bytes inside encoder work buffers. | Zero-initializes all encoder work buffers, lookahead trailing words, and trailing caller bytes `pOutBuffer[nBytesWritten..]`. |
| **Multi-band `iDepth > 1` FPL state** | Reuses cached plane buffers across bands unless `iDepth == 1`, leaking stale planes across bands. | Resets and isolates FPL per-band state unconditionally regardless of `iDepth`. |
| **`numBits == 0` tile decode** | LERC2 (`!doLut && numBits == 0`) and LERC1 (`BitStuffer`) can retain stale data from previous tiles when buffers are reused. | Explicitly clears and zero-fills `num_elements` slots whenever `num_bits == 0` (`!do_lut`). |
| **LERC2 `dt` mismatch on decode** | Fails to verify `header.dt == caller_dt`, allowing out-of-bounds type confusion into smaller caller buffers. | Rejects `header.dt != caller_dt` on LERC2 decode with `ErrCode::WrongParam` (`2`); LERC1 continues converting decoded `f32` pixels to any `DataType` `0..=7`. |
| **`DT_Char` (`i8`) `noData` range** | Inherits `-funsigned-char` (`0..=255`) range on toolchains where `char` is unsigned. | Validates signed `DT_Char` `noDataValue` against `-128.0..=127.0` (`ErrCode::WrongParam` outside). |
| **LERC1 masked `lerc_decodeToDouble*`** | Tail-decodes LERC1 without clearing invalid slots and widens all elements, reading uninitialized bytes. | Writes `f64` directly only for valid pixels (`cnt > 0`), leaving invalid caller elements untouched without uninitialized reads. |
| **Float-to-int cast saturation** | C `(T)z` casts on out-of-range/`NaN` values invoke C++ UB. | Matches C truncation-toward-zero bit-for-bit on all finite in-range floats and uses Rust saturating `as` for out-of-range/`NaN`. |
| **Non-finite `maxZErr`** | `< 0` check lets `NaN`/`+Inf` pass into encode math. | Rejects `!maxZErr.is_finite() \|\| maxZErr < 0.0` with `ErrCode::WrongParam` (`2`). |
| **`noDataValues[i] = NaN`** | Accepts `NaN` in `FilterNoDataAndNaN` and casts `(T)NaN` in `FilterNoData` (UB on ints). | Rejects `noDataValue.is_nan()` on active `pUsesNoData[i] != 0` bands with `ErrCode::WrongParam` (`2`). |
| **Overlapping caller buffers** | Sequential overwrites (e.g., `lerc_getDataRanges(..., p, p)`). | Rejects overlapping mutable output / active input byte ranges with `ErrCode::WrongParam` (`2`) to guarantee Rust `&mut` disjointness. |
| **Corrupt multi-band trailing band** | Stops mid-loop at `iBand > 0` on `GetHeaderInfo` failure and returns `Ok` with partial output. | Enforces full multi-band metadata consistency from `getBlobInfo` and returns `ErrCode::Failed` (`1`). |
| **LERC2 `version == 0` headers** | `getBlobInfo`/`getDataRanges` accept `"Lerc2 "` `v0`; `decode` requires `version >= 1` and falls back to LERC1 (failing). | Matches C++ oracle (`getBlobInfo`/`getDataRanges` return `Ok`; `decode`/`decodeToDouble` return `ErrCode::Failed` (`1`)). |
| **FPL Huffman symbol / depth checks** | Truncates decoded FPL symbol to `u8`; returns `0` / error if encode Huffman depth `> 32`. | Rejects decoded FPL byte-plane symbols `>= 256` with `ErrCode::Failed` (`1`); matches C++ failure if encode depth `> 32`. |
| **Integer diff overflow / RLE mask checks** | 32-bit diff overflow and missing RLE length bounds can trap or overflow. | Uses widening `i64`/checked arithmetic with fallback to non-diff encoding and strict RLE output bounds checking. |
| **Pure-`core` `log2_f64` / non-FMA** | Calls `std::log2` in FPL entropy estimation and assumes `-ffp-contract=off` on Linux `x86_64`/`arm64`. | Uses pure-`core` range-reduced polynomial `log2_f64` (`<= 4 ULP`) and zero `.mul_add()`, matching Linux `x86_64` bit-for-bit across architectures. |

## Coverage Exclusions

* `src/ffi.rs`: defensive `std::panic::catch_unwind` abort/panic arm (`Err(_)`) and rare OOM / `isize::MAX` (>2 GB single-call) guard paths are verified via unit assertions (`ffi_guard`) rather than multi-gigabyte FFI allocations; line coverage target is `>= 90%` on `src/ffi.rs` and `>= 99%` on all core modules (`src/*.rs` excluding `*_tests.rs` and `tests/**`).
