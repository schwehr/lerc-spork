#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
# Runs independent ESBMC v8.9 SMT-backed bounded model checking cross-checks on extracted C
# reference models (`rust/verify/esbmc/`) and records `papers/verification/data/esbmc_results.json`.

set -euo pipefail

export PATH="$HOME/.local/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
OUT_JSON="${1:-$REPO_ROOT/papers/verification/data/esbmc_results.json}"
mkdir -p "$(dirname "$OUT_JSON")"

python3 - "$REPO_ROOT" "$OUT_JSON" <<'PY'
import json
import os
import subprocess
import sys
import tempfile
import time

repo_root, out_json = sys.argv[1], sys.argv[2]
esbmc_dir = os.path.join(repo_root, "rust", "verify", "esbmc")

ver = subprocess.run(["esbmc", "--version"], capture_output=True, text=True).stdout.strip()

# Probe Rust frontend first so results JSON captures the exact upstream capability state.
with tempfile.NamedTemporaryFile(suffix=".rs", mode="w", delete=False) as tf:
    tf.write("fn main() { assert!(1u32 + 1 == 2); }\n")
    probe_rs = tf.name
try:
    probe_proc = subprocess.run(["esbmc", probe_rs, "--z3"], capture_output=True, text=True, timeout=30)
    probe_out = (probe_proc.stdout + "\n" + probe_proc.stderr).strip()
finally:
    os.unlink(probe_rs)

cases = [
    {
        "name": "fletcher32_bug001_expected_fail",
        "file": "rust/verify/esbmc/fletcher32_bug001.c",
        "expected": "FAILED",
        "args": [os.path.join(esbmc_dir, "fletcher32_bug001.c"), "-DCHECK_BUG001_FINDING", "--z3", "--unwind", "520", "--overflow-check"],
    },
    {
        "name": "fletcher32_double_fold_fix",
        "file": "rust/verify/esbmc/fletcher32_bug001.c",
        "expected": "SUCCESSFUL",
        "args": [os.path.join(esbmc_dir, "fletcher32_bug001.c"), "-DCHECK_DOUBLE_FOLD_FIX", "--z3", "--unwind", "16", "--overflow-check"],
    },
    {
        "name": "fletcher32_bounded_safety_9b",
        "file": "rust/verify/esbmc/fletcher32_bug001.c",
        "expected": "SUCCESSFUL",
        "args": [os.path.join(esbmc_dir, "fletcher32_bug001.c"), "--z3", "--unwind", "16", "--overflow-check"],
    },
    {
        "name": "dimensions_check",
        "file": "rust/verify/esbmc/dimensions_check.c",
        "expected": "SUCCESSFUL",
        "args": [os.path.join(esbmc_dir, "dimensions_check.c"), "--overflow-check"],
    },
    {
        "name": "float_abs_f64",
        "file": "rust/verify/esbmc/float_math.c",
        "expected": "SUCCESSFUL",
        "args": [os.path.join(esbmc_dir, "float_math.c"), "-DCHECK_ABS", "--z3", "--floatbv"],
    },
    {
        "name": "float_floor_f64",
        "file": "rust/verify/esbmc/float_math.c",
        "expected": "SUCCESSFUL",
        "args": [os.path.join(esbmc_dir, "float_math.c"), "-DCHECK_FLOOR", "--z3", "--floatbv"],
    },
    {
        "name": "float_round_f64",
        "file": "rust/verify/esbmc/float_math.c",
        "expected": "SUCCESSFUL",
        "args": [os.path.join(esbmc_dir, "float_math.c"), "-DCHECK_ROUND", "--z3", "--floatbv"],
    },
]

results = []
mismatches = 0
for c in cases:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(["esbmc", *c["args"]], capture_output=True, text=True, timeout=90)
        wall_s = round(time.monotonic() - t0, 3)
        out = proc.stdout + "\n" + proc.stderr
        if "VERIFICATION SUCCESSFUL" in out:
            status = "SUCCESSFUL"
        elif "VERIFICATION FAILED" in out:
            status = "FAILED"
        else:
            status = "ERROR"
    except subprocess.TimeoutExpired:
        wall_s = round(time.monotonic() - t0, 3)
        status = "TIMEOUT"
        out = ""
    ok = status == c["expected"]
    if not ok:
        mismatches += 1
    tail = "\n".join(out.strip().splitlines()[-8:])
    print(f"{c['name']}: status={status} expected={c['expected']} match={ok} time={wall_s}s", flush=True)
    results.append({
        "name": c["name"],
        "file": c["file"],
        "expected": c["expected"],
        "status": status,
        "matched_expectation": ok,
        "wall_time_s": wall_s,
        "tail": tail,
    })

with open(out_json, "w", encoding="utf-8") as f:
    json.dump({
        "esbmc_version": ver,
        "rust_frontend_probe_ok": probe_proc.returncode == 0,
        "rust_frontend_probe_message": probe_out,
        "total_checks": len(cases),
        "matched_expectations": len(cases) - mismatches,
        "results": results,
    }, f, indent=2)
    f.write("\n")

if mismatches > 0:
    sys.exit(1)
PY
