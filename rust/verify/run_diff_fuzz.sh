#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.cargo/bin:$HOME/.local/bin:$HOME/.elan/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FUZZ_DIR="$REPO_ROOT/rust/verify/diff_fuzz"
OUT_JSON="$REPO_ROOT/papers/verification/data/diff_fuzz_results.json"

mkdir -p "$(dirname "$OUT_JSON")"

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

echo "=== Building Rust lerc-rs staticlib with --cfg=prefixed ==="
CARGO_TARGET_DIR="$tmpdir/rust_target" RUSTFLAGS="--cfg=prefixed" \
  cargo build --release --manifest-path "$REPO_ROOT/rust/Cargo.toml"

RS_LIB="$tmpdir/rust_target/release/liblerc_rs.a"

CPP_SRCS=(
  "$REPO_ROOT/src/LercLib/BitMask.cpp"
  "$REPO_ROOT/src/LercLib/BitStuffer2.cpp"
  "$REPO_ROOT/src/LercLib/fpl_Compression.cpp"
  "$REPO_ROOT/src/LercLib/fpl_EsriHuffman.cpp"
  "$REPO_ROOT/src/LercLib/fpl_Lerc2Ext.cpp"
  "$REPO_ROOT/src/LercLib/fpl_Predictor.cpp"
  "$REPO_ROOT/src/LercLib/fpl_UnitTypes.cpp"
  "$REPO_ROOT/src/LercLib/Huffman.cpp"
  "$REPO_ROOT/src/LercLib/Lerc1Decode/BitStuffer.cpp"
  "$REPO_ROOT/src/LercLib/Lerc1Decode/CntZImage.cpp"
  "$REPO_ROOT/src/LercLib/Lerc2.cpp"
  "$REPO_ROOT/src/LercLib/Lerc_c_api_impl.cpp"
  "$REPO_ROOT/src/LercLib/Lerc.cpp"
  "$REPO_ROOT/src/LercLib/RLE.cpp"
)

echo "=== Compiling C++20 LercLib with ASan+UBSan ==="
mkdir -p "$tmpdir/cpp_obj"
OBJS=()
for src in "${CPP_SRCS[@]}"; do
  base=$(basename "$src" .cpp)
  obj="$tmpdir/cpp_obj/${base}.o"
  clang++-22 -std=c++20 -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
    -DLERC_STATIC -I"$REPO_ROOT/src/LercLib/include" -I"$REPO_ROOT/src/LercLib" \
    -c "$src" -o "$obj"
  OBJS+=("$obj")
done

echo "=== Building structured 100k differential harness ==="
clang++-22 -std=c++20 -O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  -Wall -Wextra -Werror -DLERC_STATIC \
  -I"$REPO_ROOT/src/LercLib/include" -I"$FUZZ_DIR" \
  "$FUZZ_DIR/diff_fuzz.cpp" "${OBJS[@]}" "$RS_LIB" \
  -lpthread -ldl -lm -o "$tmpdir/diff_fuzz"

echo "=== Running 100,000 differential fuzz cases (ASan+UBSan) ==="
"$tmpdir/diff_fuzz" --json "$tmpdir/structured.json"
cat "$tmpdir/structured.json"

echo "=== Building and running 60s libFuzzer differential target ==="
LIBFUZZER_RAN=0
FUZZ_OUT="$tmpdir/libfuzzer.log"
if clang++-22 -std=c++20 -O2 -g -fsanitize=fuzzer,address,undefined -fno-omit-frame-pointer \
  -Wall -Wextra -Werror -DLERC_STATIC \
  -I"$REPO_ROOT/src/LercLib/include" -I"$FUZZ_DIR" \
  "$FUZZ_DIR/diff_libfuzzer.cpp" "${OBJS[@]}" "$RS_LIB" \
  -lpthread -ldl -lm -o "$tmpdir/diff_libfuzzer"; then
  mkdir -p "$tmpdir/corpus"
  cp -f "$REPO_ROOT"/testData/*.lerc* "$tmpdir/corpus/" 2>/dev/null || true
  cp -f "$REPO_ROOT"/rust/testdata/* "$tmpdir/corpus/" 2>/dev/null || true
  "$tmpdir/diff_libfuzzer" "$tmpdir/corpus" -max_total_time=60 -max_len=16384 -print_final_stats=1 >"$FUZZ_OUT" 2>&1 || {
    cat "$FUZZ_OUT" >&2
    exit 1
  }
  LIBFUZZER_RAN=1
  tail -n 30 "$FUZZ_OUT"
fi

python3 - "$tmpdir/structured.json" "$LIBFUZZER_RAN" "$FUZZ_OUT" "$OUT_JSON" <<'PY'
import json
import pathlib
import re
import sys

structured = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
libfuzzer_ran = sys.argv[2] == "1"
fuzz_log = pathlib.Path(sys.argv[3]).read_text(encoding="utf-8") if libfuzzer_ran else ""
out_path = pathlib.Path(sys.argv[4])

libfuzzer_stats = {
    "ran": libfuzzer_ran,
    "duration_limit_s": 60,
    "total_execs": 0,
    "exec_per_s": 0,
    "peak_rss_mb": 0,
    "cov_edges": 0,
    "features": 0,
    "corpus_units": 0,
    "crashes": 0,
}

if libfuzzer_ran:
    for line in fuzz_log.splitlines():
        if m := re.search(r"stat::number_of_executed_units:\s*(\d+)", line):
            libfuzzer_stats["total_execs"] = int(m.group(1))
        elif m := re.search(r"stat::average_exec_per_sec:\s*(\d+)", line):
            libfuzzer_stats["exec_per_s"] = int(m.group(1))
        elif m := re.search(r"stat::peak_rss_mb:\s*(\d+)", line):
            libfuzzer_stats["peak_rss_mb"] = int(m.group(1))
        elif line.startswith("#") and "DONE" in line:
            if mc := re.search(r"cov:\s*(\d+)", line):
                libfuzzer_stats["cov_edges"] = int(mc.group(1))
            if mf := re.search(r"ft:\s*(\d+)", line):
                libfuzzer_stats["features"] = int(mf.group(1))
            if mcorp := re.search(r"corp:\s*(\d+)", line):
                libfuzzer_stats["corpus_units"] = int(mcorp.group(1))

combined = {
    "cpp_sanitizers": ["address", "undefined"],
    "rust_cfg": ["prefixed"],
    "structured_differential": structured,
    "libfuzzer_differential": libfuzzer_stats,
}
out_path.write_text(json.dumps(combined, indent=2) + "\n", encoding="utf-8")
print(f"Wrote {out_path}")
PY
