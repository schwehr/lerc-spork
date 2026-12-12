# Baseline `clang-tidy-22` Issue Summary

Baseline static analysis inventory generated with **LLVM `clang-tidy-22` (22.1.8)** before adding suppressions. All 106 triggered checks are suppressed in the two-tier configuration ([`.clang-tidy`](../.clang-tidy) and [`src/LercTest/.clang-tidy`](../src/LercTest/.clang-tidy)) with `WarningsAsErrors: '*'` so builds remain green for currently passing checks while existing issues can be burned down incrementally.

## Overview & Methodology

- **Scanner**: `clang-tidy-22` (`run-clang-tidy-22` over a `clang++-22` C++20 `Release` compilation database with `-DLERC_BUILD_TESTS=ON`, plus standalone `src/LercTest/main.cpp` with `-std=c++20 -O3 -DNDEBUG -Wall -Wextra -Isrc/LercLib/include`)
- **Header filter**: `src/(LercLib|LercTest)/`
- **Enabled baseline suites**: `clang-diagnostic-*`, `bugprone-*`, `cert-*`, `clang-analyzer-*`, `concurrency-*`, `cppcoreguidelines-*`, `google-*`, `misc-*`, `modernize-*`, `performance-*`, `portability-*`, `readability-*`
- **Total unique deduplicated diagnostics**: **8,354** across **50** files (`4,509` in `src/LercLib/`, `3,845` in `src/LercTest/`)
- **Compiler warnings (`clang-diagnostic-*`)**: **0** (under both Clang 22 and GCC 15 compilation databases, with `-Wall -Wextra`)
- **Triggered checks suppressed**: **106** total (**90** in root `.clang-tidy` covering `src/LercLib/`, plus **16** test-only in `src/LercTest/.clang-tidy`)
- **Checks still actively enforced (`WarningsAsErrors: '*'`)**: **401** on `src/LercLib/`, **385** on `src/LercTest/`

## Summary by Category

Note: Because `clang-tidy` reports alias checks together (for example `cppcoreguidelines-avoid-magic-numbers,readability-magic-numbers`), primary category totals below classify each deduplicated diagnostic once by its first-listed check, while the per-check table counts every alias attribution.

| Category | Primary Diagnostics | Suppressed Checks |
| --- | ---: | ---: |
| `cppcoreguidelines` | 3,710 | 23 |
| `readability` | 2,347 | 28 |
| `misc` | 692 | 7 |
| `modernize` | 638 | 19 |
| `google` | 592 | 5 |
| `bugprone` | 312 | 12 |
| `performance` | 34 | 3 |
| `clang-analyzer` | 13 | 4 |
| `concurrency` | 7 | 1 |
| `cert` | 7 | 3 |
| `portability` | 2 | 1 |

---

## Priority Triage / Burn-Down Roadmap

### Tier 1 — Potential Bugs, Memory/UB Safety & Static Analyzer Findings

| Check | Count (Lib / Test) | Locations & Notes |
| --- | --- | --- |
| `clang-analyzer-security.ArrayBound` | 4 / 0 | `src/LercLib/fpl_EsriHuffman.cpp:114, 131, 132` (static analyzer flags potential heap end over-read/write on `out[curr++]` in PackBits encoding); `src/LercLib/fpl_Lerc2Ext.cpp:265` (`copy[i - 1]` inside delta-order loop over test snippets). |
| `clang-analyzer-core.BitwiseShift` | 1 / 0 | `src/LercLib/BitStuffer2.cpp:495` (`64 - numBits - bitPos` shift operand analyzed as potentially negative if `numBits` and `bitPos` are unconstrained). |
| `clang-analyzer-optin.cplusplus.VirtualCall` | 1 / 0 | `src/LercLib/Lerc1Decode/TImage.hpp:56` (`~TImage()` calls `virtual void clear()`, bypassing virtual dispatch in derived destructors). |
| `bugprone-incorrect-roundings` | 6 / 0 | `src/LercLib/Lerc2.cpp:1556, 1579, 1927` and `src/LercLib/Lerc2.h:414, 438, 504` (`static_cast<unsigned int>(val + 0.5)` patterns instead of `std::lround`). |
| `bugprone-branch-clone` | 8 / 0 | `src/LercLib/Lerc2.cpp:2162, 2166, 2264, 2286, 2329, 2419, 2463` (repeated branch bodies such as `sizeof(int) == 4` and `sizeof(long) == 4` both returning `DT_Int` for LP64/LLP64 portability, plus repeated template/type branches); `src/LercLib/fpl_Lerc2Ext.cpp:488` (redundant nested `if (predictor == PREDICTOR_ROWS_COLS)` inside `if (predictor == PREDICTOR_ROWS_COLS)`). |
| `bugprone-suspicious-string-compare` | 1 / 0 | `src/LercLib/Lerc2.cpp:778` (`memcmp(ptr, fileKey.c_str(), keyLen)` tested implicitly in `if (...)` rather than `!= 0`). |
| `bugprone-derived-method-shadowing-base-method` | 2 / 0 | `src/LercLib/Lerc1Decode/TImage.hpp:79, 80` (`TImage::operator==` and `operator!=` shadow `Image::operator==`/`!=`). |
| `readability-suspicious-call-argument` | 1 / 0 | `src/LercLib/fpl_Lerc2Ext.cpp:755` (`extract_buffer(..., compressed_size, expected_size, ...)` parameter names `size` and `uncompressed_size` look swapped to heuristic; call order matches declaration). |
| `bugprone-implicit-widening-of-multiplication-result` | 11 / 116 | Multiplication in `int` implicitly widened to `size_t` / pointer offset (largely array indexing in `CntZImage.cpp` and unit tests). |
| `bugprone-narrowing-conversions` / `cppcoreguidelines-narrowing-conversions` | 31 / 14 | Implicit narrowing between `int`, `size_t`, `long`, `short`, `double`, and `float`. |
| `bugprone-assignment-in-if-condition` | 5 / 7 | Assignment inside `if ((hr = ...))` checks (`Lerc2.h:497`, `Lerc_c_api_impl.cpp:292, 305, 318, 324`, and `src/LercTest/main.cpp`). |
| Test-only safety/analyzer checks | 0 / 51 | `bugprone-unchecked-optional-access` (31, `Lerc_c_api_impl.cpp`), `clang-analyzer-deadcode.DeadStores` (7, `main.cpp`), `concurrency-mt-unsafe` (7, `rand()`/`strerror()`/`fopen()` patterns in `main.cpp`), `bugprone-integer-division` (4, `Lerc_c_api_impl.cpp`), `bugprone-misplaced-widening-cast` (2, `Lerc_c_api_impl.cpp`, `Lerc_test.cpp`), `cert-err33-c` (1, `main.cpp`). |

### Tier 2 — Quick-Win Modernization & Cleanup (Localized / Low Count)

- `google-readability-casting` / `modernize-avoid-c-style-cast` (1 in `LercLib`: functional cast `size_t(i1 - i0)` at `src/LercLib/Lerc2.cpp:2065`)
- `modernize-use-nullptr` (4), `modernize-use-override` / `cppcoreguidelines-explicit-virtual-functions` (3), `modernize-use-equals-default` (10), `modernize-use-default-member-init` (9), `modernize-deprecated-headers` (7), `modernize-use-emplace` (4), `modernize-loop-convert` (5), `modernize-use-transparent-functors` (1)
- `readability-redundant-access-specifiers` (3), `readability-redundant-casting` (2), `readability-redundant-inline-specifier` (1), `readability-redundant-parentheses` (1), `readability-else-after-return` (11), `readability-static-accessed-through-instance` (3), `readability-convert-member-functions-to-static` (1), `readability-use-std-min-max` (8), `readability-qualified-auto` (5), `readability-named-parameter` (3), `readability-non-const-parameter` (2), `readability-inconsistent-declaration-parameter-name` (5), `readability-use-concise-preprocessor-directives` (3)
- `misc-use-anonymous-namespace` (5), `cppcoreguidelines-avoid-do-while` (2)
- Test-only quick cleanups: `performance-avoid-endl` (19 in `main.cpp`), `performance-inefficient-vector-operation` (1), `bugprone-argument-comment` (11), `google-readability-todo` (6), `modernize-return-braced-init-list` (1), `readability-redundant-typename` (1), `cert-msc30-c` / `cert-msc50-cpp` / `misc-predictable-rand` (6 `rand()` calls in `main.cpp`), `cppcoreguidelines-pro-type-vararg` (6 `printf` calls in `main.cpp`)

### Tier 3 — Medium / Large Structural Refactors

- **Const & declaration hygiene**: `misc-const-correctness` (494), `readability-avoid-const-params-in-decls` (40), `readability-isolate-declaration` (42), `cppcoreguidelines-init-variables` (28), `cppcoreguidelines-pro-type-member-init` (12), `cppcoreguidelines-prefer-member-initializer` (12), `cppcoreguidelines-special-member-functions` (15), `cppcoreguidelines-non-private-member-variables-in-classes` / `misc-non-private-member-variables-in-classes` (56)
- **Control flow & complexity**: `readability-braces-around-statements` / `google-readability-braces-around-statements` (860), `readability-inconsistent-ifelse-braces` (41), `readability-simplify-boolean-expr` (27), `readability-avoid-nested-conditional-operator` (17), `readability-function-cognitive-complexity` (99)
- **Headers, linkage & namespaces**: `misc-include-cleaner` (106), `misc-use-internal-linkage` (38), `google-build-using-namespace` (22)
- **Modern C++ API/container idioms**: `readability-container-data-pointer` (51), `modernize-use-auto` (90), `modernize-use-nodiscard` (23), `modernize-use-integer-sign-comparison` (30), `modernize-use-ranges` (16), `modernize-use-designated-initializers` (11), `bugprone-easily-swappable-parameters` (63), `cppcoreguidelines-use-enum-class` (10)

### Tier 4 — Likely Permanent / ABI-Bound / High-Noise Suppressions

- **Public C17 ABI header constraints (`src/LercLib/include/Lerc_c_api.h` and `Lerc_types.h`)**:
  - `cppcoreguidelines-macro-usage` (includes `LERC_VERSION_*`, `LERC_COMPUTE_VERSION`, `LERC_AT_LEAST_VERSION`)
  - `modernize-use-using` (C17 `typedef` in `Lerc_c_api.h`)
  - `modernize-use-trailing-return-type` (C17 `extern "C"` declarations in `Lerc_c_api.h` and project C++ style)
  - `performance-enum-size` (`ErrCode`, `DataType`, `InfoArrOrder`, `DataRangeArrOrder` in `Lerc_types.h` cannot change underlying size without breaking C ABI)
  - `portability-avoid-pragma-once` (`Lerc_types.h` and `Lerc.h`)
- **Low-level codec & bit-packing idioms**:
  - `cppcoreguidelines-avoid-magic-numbers` / `readability-magic-numbers` (1,612)
  - `cppcoreguidelines-pro-bounds-avoid-unchecked-container-access` (1,051)
  - `cppcoreguidelines-pro-bounds-pointer-arithmetic` (649)
  - `cppcoreguidelines-pro-bounds-constant-array-index` (49), `cppcoreguidelines-pro-bounds-array-to-pointer-decay` (30), `cppcoreguidelines-avoid-c-arrays` / `modernize-avoid-c-arrays` (33)
  - `cppcoreguidelines-pro-type-reinterpret-cast` (34), `cppcoreguidelines-pro-type-const-cast` (1)
  - `cppcoreguidelines-no-malloc` (42), `cppcoreguidelines-owning-memory` (90), `cppcoreguidelines-macro-to-enum` / `modernize-macro-to-enum` (6)
  - `readability-identifier-length` (599), `readability-math-missing-parentheses` (360), `readability-uppercase-literal-suffix` (406), `readability-implicit-bool-conversion` (193), `google-runtime-int` (125), `misc-no-recursion` (2 in Huffman tree traversal)

---

## Complete Inventory of All 106 Suppressed Checks

| Check | Suppression Scope | `src/LercLib` | `src/LercTest` | Total | Aliases |
| --- | --- | ---: | ---: | ---: | --- |
| `cppcoreguidelines-avoid-magic-numbers` | `root` | 325 | 1287 | 1612 | `readability-magic-numbers` |
| `readability-magic-numbers` | `root` | 325 | 1287 | 1612 | `cppcoreguidelines-avoid-magic-numbers` |
| `cppcoreguidelines-pro-bounds-avoid-unchecked-container-access` | `root` | 246 | 805 | 1051 | — |
| `readability-braces-around-statements` | `root` | 818 | 42 | 860 | `google-readability-braces-around-statements` |
| `cppcoreguidelines-pro-bounds-pointer-arithmetic` | `root` | 524 | 125 | 649 | — |
| `readability-identifier-length` | `root` | 397 | 202 | 599 | — |
| `misc-const-correctness` | `root` | 427 | 67 | 494 | — |
| `google-readability-braces-around-statements` | `root` | 411 | 27 | 438 | `readability-braces-around-statements` |
| `modernize-use-trailing-return-type` | `root` | 364 | 68 | 432 | — |
| `readability-uppercase-literal-suffix` | `root` | 4 | 402 | 406 | — |
| `readability-math-missing-parentheses` | `root` | 91 | 269 | 360 | — |
| `readability-implicit-bool-conversion` | `root` | 163 | 30 | 193 | — |
| `bugprone-implicit-widening-of-multiplication-result` | `root` | 11 | 116 | 127 | — |
| `google-runtime-int` | `root` | 122 | 3 | 125 | — |
| `misc-include-cleaner` | `root` | 102 | 4 | 106 | — |
| `readability-function-cognitive-complexity` | `root` | 35 | 64 | 99 | — |
| `cppcoreguidelines-owning-memory` | `root` | 57 | 33 | 90 | — |
| `modernize-use-auto` | `root` | 59 | 31 | 90 | — |
| `bugprone-easily-swappable-parameters` | `root` | 52 | 11 | 63 | — |
| `misc-non-private-member-variables-in-classes` | `root` | 53 | 3 | 56 | `cppcoreguidelines-non-private-member-variables-in-classes` |
| `readability-container-data-pointer` | `root` | 47 | 4 | 51 | — |
| `cppcoreguidelines-pro-bounds-constant-array-index` | `root` | 7 | 42 | 49 | — |
| `bugprone-narrowing-conversions` | `root` | 31 | 14 | 45 | `cppcoreguidelines-narrowing-conversions` |
| `cppcoreguidelines-narrowing-conversions` | `root` | 31 | 14 | 45 | `bugprone-narrowing-conversions` |
| `cppcoreguidelines-no-malloc` | `root` | 41 | 1 | 42 | — |
| `readability-isolate-declaration` | `root` | 38 | 4 | 42 | — |
| `readability-inconsistent-ifelse-braces` | `root` | 41 | 0 | 41 | — |
| `readability-avoid-const-params-in-decls` | `root` | 40 | 0 | 40 | — |
| `misc-use-internal-linkage` | `root` | 35 | 3 | 38 | — |
| `cppcoreguidelines-pro-type-reinterpret-cast` | `root` | 25 | 9 | 34 | — |
| `cppcoreguidelines-avoid-c-arrays` | `root` | 4 | 29 | 33 | `modernize-avoid-c-arrays` |
| `modernize-avoid-c-arrays` | `root` | 4 | 29 | 33 | `cppcoreguidelines-avoid-c-arrays` |
| `bugprone-unchecked-optional-access` | `src/LercTest` | 0 | 31 | 31 | — |
| `cppcoreguidelines-pro-bounds-array-to-pointer-decay` | `root` | 4 | 26 | 30 | — |
| `modernize-use-integer-sign-comparison` | `root` | 29 | 1 | 30 | — |
| `cppcoreguidelines-init-variables` | `root` | 28 | 0 | 28 | — |
| `readability-simplify-boolean-expr` | `root` | 27 | 0 | 27 | — |
| `modernize-use-nodiscard` | `root` | 21 | 2 | 23 | — |
| `google-build-using-namespace` | `root` | 20 | 2 | 22 | — |
| `performance-avoid-endl` | `src/LercTest` | 0 | 19 | 19 | — |
| `readability-avoid-nested-conditional-operator` | `root` | 11 | 6 | 17 | — |
| `modernize-use-ranges` | `root` | 7 | 9 | 16 | — |
| `cppcoreguidelines-special-member-functions` | `root` | 14 | 1 | 15 | — |
| `performance-enum-size` | `root` | 13 | 1 | 14 | — |
| `bugprone-assignment-in-if-condition` | `root` | 5 | 7 | 12 | — |
| `cppcoreguidelines-prefer-member-initializer` | `root` | 12 | 0 | 12 | — |
| `cppcoreguidelines-pro-type-member-init` | `root` | 12 | 0 | 12 | — |
| `bugprone-argument-comment` | `src/LercTest` | 0 | 11 | 11 | — |
| `modernize-use-designated-initializers` | `root` | 2 | 9 | 11 | — |
| `readability-else-after-return` | `root` | 11 | 0 | 11 | — |
| `cppcoreguidelines-use-enum-class` | `root` | 9 | 1 | 10 | — |
| `modernize-use-equals-default` | `root` | 10 | 0 | 10 | — |
| `cppcoreguidelines-non-private-member-variables-in-classes` | `root` | 9 | 0 | 9 | `misc-non-private-member-variables-in-classes` |
| `cppcoreguidelines-use-default-member-init` | `root` | 9 | 0 | 9 | `modernize-use-default-member-init` |
| `modernize-use-default-member-init` | `root` | 9 | 0 | 9 | `cppcoreguidelines-use-default-member-init` |
| `bugprone-branch-clone` | `root` | 8 | 0 | 8 | — |
| `readability-use-std-min-max` | `root` | 5 | 3 | 8 | — |
| `clang-analyzer-deadcode.DeadStores` | `src/LercTest` | 0 | 7 | 7 | — |
| `concurrency-mt-unsafe` | `src/LercTest` | 0 | 7 | 7 | — |
| `cppcoreguidelines-macro-usage` | `root` | 7 | 0 | 7 | — |
| `modernize-deprecated-headers` | `root` | 7 | 0 | 7 | — |
| `bugprone-incorrect-roundings` | `root` | 6 | 0 | 6 | — |
| `cert-msc30-c` | `src/LercTest` | 0 | 6 | 6 | `cert-msc50-cpp`, `misc-predictable-rand` |
| `cert-msc50-cpp` | `src/LercTest` | 0 | 6 | 6 | `cert-msc30-c`, `misc-predictable-rand` |
| `cppcoreguidelines-macro-to-enum` | `root` | 6 | 0 | 6 | `modernize-macro-to-enum` |
| `cppcoreguidelines-pro-type-vararg` | `src/LercTest` | 0 | 6 | 6 | — |
| `google-readability-todo` | `src/LercTest` | 0 | 6 | 6 | — |
| `misc-predictable-rand` | `src/LercTest` | 0 | 6 | 6 | `cert-msc30-c`, `cert-msc50-cpp` |
| `modernize-macro-to-enum` | `root` | 6 | 0 | 6 | `cppcoreguidelines-macro-to-enum` |
| `misc-use-anonymous-namespace` | `root` | 4 | 1 | 5 | — |
| `modernize-loop-convert` | `root` | 5 | 0 | 5 | — |
| `readability-inconsistent-declaration-parameter-name` | `root` | 5 | 0 | 5 | — |
| `readability-qualified-auto` | `root` | 5 | 0 | 5 | — |
| `bugprone-integer-division` | `src/LercTest` | 0 | 4 | 4 | — |
| `clang-analyzer-security.ArrayBound` | `root` | 4 | 0 | 4 | — |
| `modernize-use-emplace` | `root` | 4 | 0 | 4 | — |
| `modernize-use-nullptr` | `root` | 4 | 0 | 4 | — |
| `modernize-use-using` | `root` | 2 | 2 | 4 | — |
| `cppcoreguidelines-explicit-virtual-functions` | `root` | 3 | 0 | 3 | `modernize-use-override` |
| `modernize-use-override` | `root` | 3 | 0 | 3 | `cppcoreguidelines-explicit-virtual-functions` |
| `readability-named-parameter` | `root` | 3 | 0 | 3 | — |
| `readability-redundant-access-specifiers` | `root` | 3 | 0 | 3 | — |
| `readability-static-accessed-through-instance` | `root` | 3 | 0 | 3 | — |
| `readability-use-concise-preprocessor-directives` | `root` | 1 | 2 | 3 | — |
| `bugprone-derived-method-shadowing-base-method` | `root` | 2 | 0 | 2 | — |
| `bugprone-misplaced-widening-cast` | `src/LercTest` | 0 | 2 | 2 | — |
| `cppcoreguidelines-avoid-do-while` | `root` | 1 | 1 | 2 | — |
| `misc-no-recursion` | `root` | 2 | 0 | 2 | — |
| `portability-avoid-pragma-once` | `root` | 2 | 0 | 2 | — |
| `readability-non-const-parameter` | `root` | 2 | 0 | 2 | — |
| `readability-redundant-casting` | `root` | 2 | 0 | 2 | — |
| `bugprone-suspicious-string-compare` | `root` | 1 | 0 | 1 | — |
| `cert-err33-c` | `src/LercTest` | 0 | 1 | 1 | — |
| `clang-analyzer-core.BitwiseShift` | `root` | 1 | 0 | 1 | — |
| `clang-analyzer-optin.cplusplus.VirtualCall` | `root` | 1 | 0 | 1 | — |
| `cppcoreguidelines-pro-type-const-cast` | `root` | 1 | 0 | 1 | — |
| `google-readability-casting` | `root` | 1 | 0 | 1 | `modernize-avoid-c-style-cast` |
| `modernize-avoid-c-style-cast` | `root` | 1 | 0 | 1 | `google-readability-casting` |
| `modernize-return-braced-init-list` | `src/LercTest` | 0 | 1 | 1 | — |
| `modernize-use-transparent-functors` | `root` | 1 | 0 | 1 | — |
| `performance-inefficient-vector-operation` | `src/LercTest` | 0 | 1 | 1 | — |
| `readability-convert-member-functions-to-static` | `root` | 1 | 0 | 1 | — |
| `readability-redundant-inline-specifier` | `root` | 1 | 0 | 1 | — |
| `readability-redundant-parentheses` | `root` | 1 | 0 | 1 | — |
| `readability-redundant-typename` | `src/LercTest` | 0 | 1 | 1 | — |
| `readability-suspicious-call-argument` | `root` | 1 | 0 | 1 | — |

---

## Diagnostics by File

| File | Deduplicated Diagnostics |
| --- | ---: |
| `src/LercTest/Lerc_c_api_impl.cpp` | 1704 |
| `src/LercLib/Lerc2.cpp` | 1092 |
| `src/LercTest/Lerc2_test.cpp` | 640 |
| `src/LercLib/Lerc.cpp` | 546 |
| `src/LercTest/main.cpp` | 392 |
| `src/LercTest/Lerc_test.cpp` | 364 |
| `src/LercLib/fpl_Lerc2Ext.cpp` | 349 |
| `src/LercLib/Lerc2.h` | 346 |
| `src/LercLib/Huffman.cpp` | 272 |
| `src/LercLib/BitStuffer2.cpp` | 260 |
| `src/LercLib/fpl_UnitTypes.cpp` | 256 |
| `src/LercLib/Lerc1Decode/CntZImage.cpp` | 234 |
| `src/LercTest/Lerc1Decode/CntZImage_test.cpp` | 219 |
| `src/LercLib/fpl_EsriHuffman.cpp` | 198 |
| `src/LercLib/Lerc_c_api_impl.cpp` | 154 |
| `src/LercLib/Huffman.h` | 113 |
| `src/LercLib/RLE.cpp` | 90 |
| `src/LercLib/Lerc1Decode/BitStuffer.cpp` | 87 |
| `src/LercTest/fpl_Lerc2Ext_test.cpp` | 78 |
| `src/LercTest/Huffman_test.cpp` | 66 |
| `src/LercLib/BitStuffer2.h` | 63 |
| `src/LercTest/BitStuffer2_test.cpp` | 61 |
| `src/LercLib/Lerc.h` | 57 |
| `src/LercLib/Lerc1Decode/TImage.hpp` | 56 |
| `src/LercTest/Lerc1Decode/TImage_test.cpp` | 56 |
| `src/LercTest/fpl_EsriHuffman_test.cpp` | 51 |
| `src/LercTest/lerc_test_util.h` | 51 |
| `src/LercTest/RLE_test.cpp` | 48 |
| `src/LercLib/fpl_Compression.cpp` | 40 |
| `src/LercLib/BitMask.h` | 37 |
| `src/LercLib/fpl_Lerc2Ext.h` | 36 |
| `src/LercLib/BitMask.cpp` | 35 |
| `src/LercLib/fpl_UnitTypes.h` | 34 |
| `src/LercTest/fpl_Compression_test.cpp` | 32 |
| `src/LercLib/Lerc1Decode/CntZImage.h` | 28 |
| `src/LercTest/fpl_UnitTypes_test.cpp` | 28 |
| `src/LercLib/Lerc1Decode/Image.h` | 27 |
| `src/LercLib/fpl_Predictor.cpp` | 24 |
| `src/LercLib/include/Lerc_c_api.h` | 18 |
| `src/LercTest/Lerc1Decode/BitStuffer_test.cpp` | 18 |
| `src/LercTest/lerc_private_test_util.h` | 18 |
| `src/LercLib/fpl_Predictor.h` | 17 |
| `src/LercTest/BitMask_test.cpp` | 14 |
| `src/LercLib/RLE.h` | 12 |
| `src/LercLib/fpl_Compression.h` | 10 |
| `src/LercLib/Lerc1Decode/BitStuffer.h` | 8 |
| `src/LercLib/include/Lerc_types.h` | 5 |
| `src/LercTest/fpl_Predictor_test.cpp` | 5 |
| `src/LercLib/fpl_EsriHuffman.h` | 4 |
| `src/LercLib/Defines.h` | 1 |

---

## Running `clang-tidy-22` Locally & Re-enabling Checks

### Full Repository Scan (Out-of-Tree)

```bash
tmpdir=$(mktemp -d)
CXX=clang++-22 CC=clang-22 cmake -S . -B "$tmpdir" \
  -DCMAKE_BUILD_TYPE=Release \
  -DLERC_BUILD_TESTS=ON \
  -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
run-clang-tidy-22 -clang-tidy-binary clang-tidy-22 -p "$tmpdir" -j "$(nproc)"
rm -rf "$tmpdir"
```

### Standalone `src/LercTest/main.cpp`

```bash
clang-tidy-22 src/LercTest/main.cpp -- -std=c++20 -O3 -DNDEBUG -Wall -Wextra -Isrc/LercLib/include
```

### Inline Analysis During CMake Build (`LERC_ENABLE_CLANG_TIDY`)

```bash
tmpdir=$(mktemp -d)
CXX=clang++-22 CC=clang-22 cmake -S . -B "$tmpdir" \
  -DCMAKE_BUILD_TYPE=Release \
  -DLERC_BUILD_TESTS=ON \
  -DLERC_ENABLE_CLANG_TIDY=ON
cmake --build "$tmpdir" -j
rm -rf "$tmpdir"
```

### Testing a Single Suppressed Check Before Re-enabling It

```bash
tmpdir=$(mktemp -d)
CXX=clang++-22 CC=clang-22 cmake -S . -B "$tmpdir" \
  -DCMAKE_BUILD_TYPE=Release \
  -DLERC_BUILD_TESTS=ON \
  -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
run-clang-tidy-22 -clang-tidy-binary clang-tidy-22 -p "$tmpdir" -j "$(nproc)" \
  -checks='-*,bugprone-branch-clone'
rm -rf "$tmpdir"
```

Once a check produces zero diagnostics across `src/LercLib/` (or `src/LercTest/`), remove its `-<check-name>` line from [`.clang-tidy`](../.clang-tidy) (or [`src/LercTest/.clang-tidy`](../src/LercTest/.clang-tidy)) so `WarningsAsErrors: '*'` prevents regressions.
