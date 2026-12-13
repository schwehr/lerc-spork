# AGENTS.md

Instructions for AI coding agents working in `lerc-spork`.

## Overview

`lerc-spork` is a fork of Esri's LERC (Limited Error Raster Compression) — a standalone C++20 raster compression library with a C17-compatible C API, a pure-Rust C ABI implementation (`rust/`), plus Python (`pylerc`), JavaScript/TypeScript, and C# bindings/decoders.

## Prompt & Decision Ledger (`doc/LEDGER.md`)

Agents **must** record **all user prompts** (except prompts that only ask to commit a change) and **all non-trivial engineering, design, or workflow decisions** in `doc/LEDGER.md`.

### Format

`doc/LEDGER.md` is an append-only **JSON Lines (JSONL)** file:
- One compact, single-line valid JSON object per line.
- UTF-8 encoded, LF (`\n`) line endings, with a trailing newline.
- **No** Markdown headings, prose, code fences, or multi-line pretty-printed JSON inside `doc/LEDGER.md`, so standard JSONL tools (`jq`, Python `json.loads`) can parse it directly and line-by-line appends remain safe.

### Schema

Required fields on every line:
- `date` (string): ISO-8601 UTC timestamp (`YYYY-MM-DDTHH:MM:SSZ`, e.g. `date -u +%Y-%m-%dT%H:%M:%SZ`).
- `type` (string): `"prompt"` or `"decision"`.
- `content` (string): verbatim user prompt text when `type` is `"prompt"` (redacting any secrets or credentials if pasted); concise statement of the decision when `type` is `"decision"`.

Optional fields (recommended for `"decision"`):
- `rationale` (string): brief explanation of why this option was chosen and alternatives considered.
- `files` (array of strings): repository-relative paths affected.
- `agent` (string): agent or tool identifier, if helpful.

Examples:

```json
{"date":"2026-12-12T17:16:07Z","type":"prompt","content":"Add bounds checking to Foo()."}
{"date":"2026-12-12T17:18:34Z","type":"decision","content":"Return ErrCode::WrongParam when Foo() receives a negative stride.","rationale":"Matches existing C API validation in Lerc_c_api_impl.cpp rather than throwing across the ABI boundary.","files":["src/LercLib/Lerc_c_api_impl.cpp"]}
```

### Workflow Rules

- Append a `"prompt"` line when starting work on each user prompt, except prompts that only ask to commit a change (e.g., `"Commit the changes"`).
- Append a `"decision"` line whenever making a non-trivial technical, API, compatibility, testing, or workflow decision.
- Append-only: never delete, reorder, or rewrite prior lines (except fixing invalid JSON introduced in the current uncommitted change).
- Never log secrets, credentials, tokens, or private keys.
- Validate `doc/LEDGER.md` after editing:

```bash
python3 -c 'import json; [json.loads(line) for line in open("doc/LEDGER.md", encoding="utf-8") if line.strip()]'
```

## Repository Layout

- `src/LercLib/`: C++20 core codec (`Lerc.cpp`, `Lerc2.cpp`, `BitStuffer2.cpp`, `Huffman.cpp`, `RLE.cpp`, `fpl_*.cpp`, `Lerc_c_api_impl.cpp`).
- `src/LercLib/include/`: Public C17-compatible C API header (`Lerc_c_api.h`) and C++ enum header (`Lerc_types.h`).
- `src/LercLib/Lerc1Decode/`: Legacy LERC1 decoder.
- `src/LercTest/Lerc_c_api_impl.cpp`, `src/LercTest/*_test.cpp`, `src/LercTest/Lerc1Decode/*_test.cpp`: C++20 GoogleTest unit test suites covering the public C API and internal codec modules (built and run via CMake/CTest with `-DLERC_BUILD_TESTS=ON`).
- `src/LercTest/lerc_test_util.h`, `src/LercTest/lerc_private_test_util.h`: Shared C++20 test helpers for GoogleTest suites under `src/LercTest/`.
- `src/LercTest/main.cpp`: Standalone C++ test/sample program (not built by `CMakeLists.txt`).
- `rust/`: Pure-Rust drop-in C ABI implementation (`lerc-rs`, Rust edition 2024, zero external Cargo dependencies) with unit/integration tests, `testdata/`, `header_parity_test.sh`, and `c_api_smoke_test.cpp`.
- `OtherLanguages/Python/`: `pylerc` Python wrapper (loads compiled shared library staged under `bin/<platform>/`).
- `OtherLanguages/js/`: TypeScript/JavaScript LERC decoder (`package.json`, `src/`, `tests/`).
- `OtherLanguages/CSharp/`: C# decoder wrapper.
- `build/`: **Tracked** directory for IDE/packaging project files (`windows/`, `linux/`, `macOS/`, `conda/`). Do **not** use `build/` as a CMake build output directory.
- `doc/`: Documentation, byte-stream spec PDF, benchmarks, `doc/CLANG_TIDY_ISSUES.md`, and `doc/LEDGER.md`.
- `testData/`: Sample `.lerc1` and `.lerc2` test files.

## Build & Test

### C++ Library, Unit Tests, and `LercTest`

Do **not** run `cmake -B build` because `build/` is tracked in Git (only `cmake` is in `.gitignore`). Build out-of-tree in a temporary directory.

Configure with `-DLERC_BUILD_TESTS=ON` (uses installed `GTest` such as `libgtest-dev` on Debian/Ubuntu, or falls back to CMake `FetchContent`) and run the C++20 GoogleTest suite via CTest:

```bash
tmpdir=$(mktemp -d)
cmake -S . -B "$tmpdir" -DCMAKE_BUILD_TYPE=Release -DLERC_BUILD_TESTS=ON
cmake --build "$tmpdir" -j
ctest --test-dir "$tmpdir" --output-on-failure
rm -rf "$tmpdir"
```

For local code coverage instrumentation (GCC/Clang), configure with `-DCMAKE_BUILD_TYPE=Debug -DLERC_BUILD_TESTS=ON -DLERC_ENABLE_COVERAGE=ON`. In CI, `.github/workflows/test_cpp.yml` defines a `gcovr` coverage job producing HTML/Cobertura/JSON artifacts and a GitHub Job Summary table (currently disabled with `if: false`).

To also build and run the standalone sample/test program `src/LercTest/main.cpp`, set `LERCTEST_NONINTERACTIVE=1` so it does not block waiting on `getchar()`:

```bash
tmpdir=$(mktemp -d)
cmake -S . -B "$tmpdir" -DCMAKE_BUILD_TYPE=Release
cmake --build "$tmpdir" -j
g++ -std=c++20 src/LercTest/main.cpp -L"$tmpdir" -Wl,-rpath,"$tmpdir" -lLerc -o "$tmpdir/LercTest"
LERCTEST_NONINTERACTIVE=1 "$tmpdir/LercTest"
rm -rf "$tmpdir"
```

### Static Analysis (`clang-tidy`)

`.clang-tidy` (plus `src/LercTest/.clang-tidy` using `InheritParentConfig: true`) configures `clang-tidy-22` with `WarningsAsErrors: '*'` while suppressing existing baseline issues documented in `doc/CLANG_TIDY_ISSUES.md`.

Run `clang-tidy-22` across all CMake targets out-of-tree (plus standalone `src/LercTest/main.cpp`):

```bash
tmpdir=$(mktemp -d)
CXX=clang++-22 CC=clang-22 cmake -S . -B "$tmpdir" -DCMAKE_BUILD_TYPE=Release -DLERC_BUILD_TESTS=ON -DCMAKE_EXPORT_COMPILE_COMMANDS=ON
run-clang-tidy-22 -clang-tidy-binary clang-tidy-22 -p "$tmpdir" -j "$(nproc)"
clang-tidy-22 src/LercTest/main.cpp -- -std=c++20 -O3 -DNDEBUG -Wall -Wextra -Isrc/LercLib/include
rm -rf "$tmpdir"
```

Or enable inline `clang-tidy` checks during compilation (prefers `clang-tidy-22`, falls back to `clang-tidy`):

```bash
tmpdir=$(mktemp -d)
CXX=clang++-22 CC=clang-22 cmake -S . -B "$tmpdir" -DCMAKE_BUILD_TYPE=Release -DLERC_ENABLE_CLANG_TIDY=ON
cmake --build "$tmpdir" --target Lerc -j
rm -rf "$tmpdir"
```

### Rust (`rust/`)

Run unit/integration tests, prefixed-symbol tests, Clippy, C header parity, and the C++ C ABI smoke test using an out-of-tree `CARGO_TARGET_DIR`:

```bash
tmpdir=$(mktemp -d)
CARGO_TARGET_DIR="$tmpdir/target" cargo test --manifest-path rust/Cargo.toml
CARGO_TARGET_DIR="$tmpdir/target" RUSTFLAGS="--cfg=prefixed" cargo test --manifest-path rust/Cargo.toml --lib
CARGO_TARGET_DIR="$tmpdir/target" cargo clippy --manifest-path rust/Cargo.toml --all-targets -- -D warnings
./rust/header_parity_test.sh
CARGO_TARGET_DIR="$tmpdir/target" cargo build --release --manifest-path rust/Cargo.toml
g++ -std=c++20 -O2 -Wall -Wextra -Werror -Irust/include rust/c_api_smoke_test.cpp "$tmpdir/target/release/liblerc_rs.a" -lgtest -lgtest_main -lpthread -ldl -lm -o "$tmpdir/c_api_smoke_test"
"$tmpdir/c_api_smoke_test"
rm -rf "$tmpdir"
```

### JavaScript / TypeScript (`OtherLanguages/js`)

```bash
cd OtherLanguages/js
npm ci
npm run build
npm run tests
npm run lint
```

### Python (`OtherLanguages/Python`)

See `.github/workflows/build_wheels.yml` for staging compiled `libLerc` binaries into `bin/<platform>/` and building wheels/conda packages.

## Engineering & Style Conventions

- Target standard C++20 for C++ code (`src/LercLib/` and tests) and C17 for the public C API (`src/LercLib/include/Lerc_c_api.h`), with zero external runtime dependencies for `src/LercLib/`.
- Preserve C API/ABI compatibility in `src/LercLib/include/Lerc_c_api.h` and `Lerc_types.h`, and backward decoding compatibility across LERC1 and LERC2 v1–v6. Preserve the LERC 4.2 size and overflow safety limits (2 GB/band input and compressed, 4 GB total blob).
- Keep version numbers synchronized between `src/LercLib/include/Lerc_c_api.h` and `CMakeLists.txt` (see `HOWTO-RELEASE.md`).
- Follow modern C++ hygiene when modifying code (`nullptr` instead of `NULL`, `reinterpret_cast`/`static_cast` instead of C-style pointer casts, checking allocation failures) while keeping diffs focused and consistent with surrounding code.
- Format C/C++ files under `src/` using `.clang-format` (Google style) via `pre-commit run clang-format --all-files`.
- Do not commit build artifacts into `build/` or `bin/`; do not run `git commit` unless requested.
- Always use [Conventional Commits](https://www.conventionalcommits.org/) style for commit messages (`<type>[optional scope][!]: <description>`, e.g., `feat:`, `fix:`, `docs:`, `refactor:`, `test:`, `chore:`, `build:`, `ci:`, `perf:`). Keep the description concise and imperative; note breaking changes with `!` and/or a `BREAKING CHANGE:` footer.
