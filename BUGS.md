# Bug & Finding Tracker (`lerc-rs` Multi-Layer Verification)

All bugs, latent edge cases, specification divergences, and verification toolchain issues uncovered during multi-layer verification of `lerc-rs` are tracked here in three distinct sections.

---

## 1. `lerc-rs` Bugs & Latent Edge Cases

| ID | Severity | Discovering Tool | Location | Summary | Root Cause & Reproducer | Status |
|---|---|---|---|---|---|---|
| **BUG-002** | Low (Latent Overflow) | Verus (Layer 1) | `rust/src/fpl/mod.rs` (`get_best_level`) | Plain `count * BLOCK_TARGET_SIZE` after `count.saturating_mul(BLOCK_TARGET_SIZE)` | When `size == usize::MAX` and `count * BLOCK_TARGET_SIZE > usize::MAX`, `saturating_mul` clamps to `usize::MAX <= size`, exiting the decrement loop immediately and overflowing `count * BLOCK_TARGET_SIZE` on the next line. | **Fixed** (replaced with `let used = count.saturating_mul(BLOCK_TARGET_SIZE); let remaining = size.saturating_sub(used);`) |

---

## 2. Upstream Esri C++ `LercLib/` Bugs & Undocumented Divergences

| ID | Severity | Discovering Tool | Location | Summary | Root Cause & Reproducer | Status |
|---|---|---|---|---|---|---|
| **BUG-001** | Medium (Spec / Checksum Anomaly) | Verus (Layer 1) & Lean 4 (Layer 3) | `src/LercLib/Lerc2.cpp:1025-1032` (`Lerc2::ComputeChecksumFletcher32`) | 17-bit odd-straggler carry into `sum2` LSB | After the 359-pair chunk loop, the single fold `sum1 = (sum1 & 0xffff) + (sum1 >> 16)` only bounds `sum1 <= 0x1_fffe` (17 bits). Adding an odd trailing byte `b << 8` (`<= 0xff00`) and folding only once yields `sum1 <= 0x1_0000` (17 bits). When `sum2` is even, bit 16 of `sum1` ORs into the LSB of `sum2` in `(sum2 << 16) \| sum1`. **Reproducer (515 bytes):** `b"\xff\xff" * 256 + b"\x01\x00" + b"\xff"` produces `0x0101_0000` instead of textbook `0x0101_0001`. | **Documented & Preserved** (`lerc-rs` matches Esri C++ bit-for-bit for LERC2 wire compatibility; exact single-fold spec verified in Verus & Lean 4) |

---

## 3. Verification Toolchain Bugs & Limitations

| ID | Tool | Component | Summary | Details & Workaround | Status |
|---|---|---|---|---|---|
| **TOOL-001** | Verus `0.2026.12.20` | `builtin_macros/src/attr_rewrite.rs:627` | Proc-macro panic on `Pat::Wild` in closures | Calling `.ok_or_else(\|_\| ErrCode::Failed)` inside `#[verus_spec]` panics with `unexpected pattern in closure argument: Pat::Wild`. Workaround: use `.ok_or(...)` or named parameter `\|_e\|`. | Active workaround |
| **TOOL-002** | Verus `0.2026.12.20` | `rust_verify/src/verifier.rs:748` | `--profile` ICE on quantified functions | Running `--profile` on `checksum::compute_checksum_fletcher32` crashes with `Failed to find quantifier user_no_function_0`. | Active workaround (avoid `--profile` on quantified modules) |
| **TOOL-003** | Verus `0.2026.12.20` | `rust_verify` + `pub const fn` | `--cfg verus_keep_ghost_body` breaks `const fn` | Passing `--cfg verus_keep_ghost_body` manually causes `#[verus_spec]` on `pub const fn` (`error.rs`) to fail with Rust `E0015`. Workaround: pass `--cfg verus_keep_ghost` only. | Active workaround in `rust/verus_verify.sh` |
| **TOOL-004** | Verus + Clippy (Rust 2024) | Edition 2024 `let`-chains | Catch-22 between Verus and Clippy | Verus rejects `if a && let Some(x) = b`; nesting `if` triggers `clippy::collapsible_if`; `match` triggers `clippy::single_match`. Workaround: `let ... else` or guarded `match Some(x) if cond`. Also `RangeInclusive::contains` lacks a `vstd` spec, forcing `#[allow(clippy::manual_range_contains)]`. | Active workaround |
| **TOOL-005** | Kani `0.69.0` (CBMC `6.11.0`) | Whole-crate BMC & SAT bit-blasting | Monolithic solver/SSA blowup on generic bit-unstuffing, sorting, 256-bin floats, and symbolic `RawVec` | Four concrete BMC cliffs observed during Layer 2a: (1) calling `read_tile` or `codec::encode`/`decode` pulls all 31 monomorphized `BitStuffer2` bit-widths (`0..=30`) into one GOTO binary; (2) `Vec::with_capacity` with symbolic size triggers `RawVecInner::finish_grow` symbolic capacity checks; (3) `slice::sort_unstable_by_key` (`smallsort`/`insertion_sort_shift_left`) blows up in whole-encoder harnesses; (4) `get_entropy_size` inlines `log2_f64` across a 256-entry histogram (`46.8M` SSA vars, >34 s convert SSA alone); (5) `compute_huffman_codes` crashed CBMC (`SIGSEGV`, exit 139) when bundled inside a multi-helper harness; (6) Z3 timed out >120 s on `log2_f64`'s 10-term Horner polynomial where CaDiCaL solved in 14.05 s. Workaround: decompose harnesses to verified modular kernels + use `--solver cadical`. | Active workaround |
| **TOOL-006** | Kani `0.69.0` (CBMC `6.11.0`) | `std::panic::catch_unwind` | `catch_unwind` at `extern "C"` boundary unsupported (`kani#267`) | Calling `ffi_guard` (`std::panic::catch_unwind`) aborts Kani verification with `catch_unwind is not currently supported by Kani`. Workaround: compile `ffi_guard` under `#[cfg(kani)]` as direct execution of `f()`, which is strictly stronger in Kani because any reachable panic immediately fails verification. | Active workaround in `rust/src/ffi.rs` |
| **TOOL-007** | ESBMC `8.9.0` | Prebuilt Linux x86_64 binary | Rust MIR frontend omitted (`frontend for Rust was not built on this version of ESBMC`) | Invoking `esbmc <file>.rs --z3` fails during parsing because the distributed Linux release binary disables the experimental Rust AST/MIR frontend. Workaround: extract faithful C translations of key kernels (`Lerc2::ComputeChecksumFletcher32`, `limits::check_dimensions`, `abs_f64`/`floor_f64`/`round_f64`) for independent Z3-backed SMT BMC cross-checks in `rust/verify/esbmc/`. | Active workaround |
| **TOOL-008** | Charon / Aeneas `nightly-2026.12.23` | Whole-crate MIR-to-LLBC extraction | 2.55 GB LLBC explosion on full `lerc-rs` (`charon cargo --preset=aeneas`) | Running `charon cargo --preset=aeneas` on full `rust/Cargo.toml` pulls monomorphized `core`/`alloc`/FFI items into a 2,545,940,779-byte (2.55 GB) `.llbc` file that stalls `aeneas -backend lean` (`>60 s`). By contrast, extracting the 8 pure-safe integer/bitvector kernels into `rust/verify/aeneas_extract/` compiles in 0.16 s and translates cleanly via `aeneas -backend lean` into 184 lines of Lean in 0.90 s. | Documented & scoped to leaf crate `aeneas_extract` |
