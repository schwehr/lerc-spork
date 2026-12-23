#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.cargo/bin:$HOME/.local/bin:$HOME/.elan/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUT_JSON="$REPO_ROOT/papers/verification/data/llvm_cov.json"

mkdir -p "$(dirname "$OUT_JSON")"

SYSROOT="$(rustc --print sysroot)"
LLVM_BIN="$SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/bin"
LLVM_PROFDATA="$LLVM_BIN/llvm-profdata"
LLVM_COV="$LLVM_BIN/llvm-cov"

if [[ ! -x "$LLVM_PROFDATA" || ! -x "$LLVM_COV" ]]; then
  echo "ERROR: Missing sysroot llvm tools at $LLVM_BIN" >&2
  exit 1
fi

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
mkdir -p "$tmpdir/prof"

export CARGO_TARGET_DIR="$tmpdir/target"
export RUSTFLAGS="-C instrument-coverage"
export LLVM_PROFILE_FILE="$tmpdir/prof/%p-%m.profraw"

cargo test --manifest-path "$REPO_ROOT/rust/Cargo.toml" --no-run --message-format=json \
  > "$tmpdir/build_msgs.json"

mapfile -t BINS < <(python3 - "$tmpdir/build_msgs.json" <<'PY'
import json, sys
seen = set()
for line in open(sys.argv[1], encoding="utf-8"):
    line = line.strip()
    if not line:
        continue
    msg = json.loads(line)
    if msg.get("reason") == "compiler-artifact" and msg.get("profile", {}).get("test"):
        exe = msg.get("executable")
        if exe and exe not in seen:
            seen.add(exe)
            print(exe)
PY
)

if [[ ${#BINS[@]} -eq 0 ]]; then
  echo "ERROR: No test binaries discovered" >&2
  exit 1
fi

for exe in "${BINS[@]}"; do
  echo "Running coverage binary: $exe"
  "$exe"
done

"$LLVM_PROFDATA" merge -sparse "$tmpdir/prof/"*.profraw -o "$tmpdir/merged.profdata"

COV_ARGS=()
for i in "${!BINS[@]}"; do
  if [[ $i -eq 0 ]]; then
    COV_ARGS+=("${BINS[$i]}")
  else
    COV_ARGS+=("--object" "${BINS[$i]}")
  fi
done

"$LLVM_COV" export "${COV_ARGS[@]}" \
  --instr-profile="$tmpdir/merged.profdata" \
  --summary-only > "$tmpdir/cov_raw.json"

python3 - "$tmpdir/cov_raw.json" "$REPO_ROOT" "$("$LLVM_COV" --version)" "$OUT_JSON" <<'PY'
import json
import pathlib
import sys

raw = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
repo_root = str(pathlib.Path(sys.argv[2]).resolve())
llvm_cov_ver = sys.argv[3].strip()
out_path = pathlib.Path(sys.argv[4])

excluded_names = {
    "kani_proofs.rs",
    "ffi_kani.rs",
    "verus_std_specs.rs",
    "test_util_tests.rs",
}

files_out = []
prod_totals = {
    "lines_count": 0, "lines_covered": 0,
    "regions_count": 0, "regions_covered": 0,
    "functions_count": 0, "functions_covered": 0,
    "branches_count": 0, "branches_covered": 0,
}

for entry in raw["data"][0]["files"]:
    fname = entry["filename"]
    if not fname.startswith(repo_root + "/rust/src/"):
        continue
    rel = fname[len(repo_root) + 1:]
    base = pathlib.Path(rel).name
    if base.endswith("_tests.rs") or base in excluded_names:
        continue
    s = entry["summary"]
    for k in ("lines", "regions", "functions", "branches"):
        if k in s:
            prod_totals[f"{k}_count"] += s[k]["count"]
            prod_totals[f"{k}_covered"] += s[k]["covered"]
    files_out.append({
        "file": rel,
        "lines_count": s["lines"]["count"],
        "lines_covered": s["lines"]["covered"],
        "lines_pct": round(s["lines"]["percent"], 2),
        "regions_count": s["regions"]["count"],
        "regions_covered": s["regions"]["covered"],
        "regions_pct": round(s["regions"]["percent"], 2),
        "functions_count": s["functions"]["count"],
        "functions_covered": s["functions"]["covered"],
        "functions_pct": round(s["functions"]["percent"], 2),
        "branches_count": s.get("branches", {}).get("count", 0),
        "branches_covered": s.get("branches", {}).get("covered", 0),
        "branches_pct": round(s.get("branches", {}).get("percent", 0.0), 2),
    })

files_out.sort(key=lambda x: x["file"])

def pct(cov, tot):
    return round(100.0 * cov / tot, 2) if tot else 0.0

result = {
    "llvm_cov_version": llvm_cov_ver,
    "production_summary": {
        "files": len(files_out),
        "lines_count": prod_totals["lines_count"],
        "lines_covered": prod_totals["lines_covered"],
        "lines_pct": pct(prod_totals["lines_covered"], prod_totals["lines_count"]),
        "regions_count": prod_totals["regions_count"],
        "regions_covered": prod_totals["regions_covered"],
        "regions_pct": pct(prod_totals["regions_covered"], prod_totals["regions_count"]),
        "functions_count": prod_totals["functions_count"],
        "functions_covered": prod_totals["functions_covered"],
        "functions_pct": pct(prod_totals["functions_covered"], prod_totals["functions_count"]),
        "branches_count": prod_totals["branches_count"],
        "branches_covered": prod_totals["branches_covered"],
        "branches_pct": pct(prod_totals["branches_covered"], prod_totals["branches_count"]),
    },
    "files": files_out,
}
out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(
    f"Wrote {out_path}: {len(files_out)} prod files, "
    f"lines {result['production_summary']['lines_covered']}/{result['production_summary']['lines_count']} "
    f"({result['production_summary']['lines_pct']}%), "
    f"functions {result['production_summary']['functions_covered']}/{result['production_summary']['functions_count']} "
    f"({result['production_summary']['functions_pct']}%)"
)
PY
