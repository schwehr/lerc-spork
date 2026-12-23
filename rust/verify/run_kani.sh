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
# Runs all Kani bounded model checking harnesses (`#[kani::proof]`) across `lerc-rs` with
# `--solver cadical -Z stubbing` (never `--no-unwinding-checks`) and records structured
# per-harness results to `papers/verification/data/kani_results.json`.

set -euo pipefail

export PATH="$HOME/.cargo/bin:$HOME/.local/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
OUT_JSON="${1:-$REPO_ROOT/papers/verification/data/kani_results.json}"
TARGET_DIR="${KANI_TARGET_DIR:-/tmp/lerc_kani_target}"
mkdir -p "$TARGET_DIR" "$(dirname "$OUT_JSON")"

# Clean per-run log file.
RAW_LOG="$(mktemp)"
trap 'rm -f "$RAW_LOG"' EXIT

python3 - "$REPO_ROOT" "$TARGET_DIR" "$OUT_JSON" <<'PY'
import json
import os
import re
import subprocess
import sys
import time

repo_root, target_dir, out_json = sys.argv[1], sys.argv[2], sys.argv[3]
manifest = os.path.join(repo_root, "rust", "Cargo.toml")

harness_files = [
    ("limits/header/fpl/lerc1", os.path.join(repo_root, "rust/src/kani_proofs.rs")),
    ("huffman", os.path.join(repo_root, "rust/src/huffman.rs")),
    ("lerc2::encode", os.path.join(repo_root, "rust/src/lerc2/encode.rs")),
    ("lerc2::decode", os.path.join(repo_root, "rust/src/lerc2/decode.rs")),
    ("ffi", os.path.join(repo_root, "rust/src/ffi_kani.rs")),
]

harnesses = []
for mod_name, fpath in harness_files:
    lines = open(fpath, encoding="utf-8").read().splitlines()
    for i, line in enumerate(lines):
        if "#[kani::proof]" in line:
            attrs = []
            j = i + 1
            while j < len(lines) and (lines[j].strip().startswith("#[") or not lines[j].strip()):
                attrs.append(lines[j])
                j += 1
            m = re.search(r"fn\s+(kani_[A-Za-z0-9_]+)\s*\(", lines[j])
            if not m:
                raise RuntimeError(f"Could not parse harness name after {fpath}:{i+1}")
            stubbed = any("#[kani::stub(" in a for a in attrs)
            harnesses.append({
                "harness": m.group(1),
                "module": mod_name,
                "file": os.path.relpath(fpath, repo_root),
                "line": j + 1,
                "stubbed": stubbed,
            })

results = []
passed = 0
failed = 0
total_verif_s = 0.0
total_wall_s = 0.0

for idx, h in enumerate(harnesses, 1):
    cmd = [
        "cargo", "kani", "-Z", "stubbing",
        "--manifest-path", manifest,
        "--target-dir", target_dir,
        "--solver", "cadical",
        "--harness", h["harness"],
    ]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    wall_s = time.monotonic() - t0
    total_wall_s += wall_s
    out = proc.stdout + "\n" + proc.stderr

    m_status = re.search(r"VERIFICATION:-\s*(SUCCESSFUL|FAILED)", out)
    status = m_status.group(1) if m_status else ("ERROR" if proc.returncode != 0 else "UNKNOWN")
    m_time = re.search(r"Verification Time:\s*([0-9.]+)s", out)
    verif_s = float(m_time.group(1)) if m_time else None
    if verif_s is not None:
        total_verif_s += verif_s

    checks = [int(c) for c in re.findall(r"^Check\s+(\d+):", out, re.MULTILINE)]
    m_summary = re.search(r"\*\*\s+(\d+)\s+of\s+(\d+)\s+failed", out)
    max_check = max(checks) if checks else (int(m_summary.group(2)) if m_summary else 0)

    if status == "SUCCESSFUL" and proc.returncode == 0:
        passed += 1
    else:
        failed += 1

    print(
        f"[{idx}/{len(harnesses)}] {h['harness']} ({h['module']}): {status} "
        f"checks={max_check} verif={verif_s}s wall={wall_s:.2f}s stubbed={h['stubbed']}",
        flush=True,
    )
    results.append({
        **h,
        "status": status,
        "exit_code": proc.returncode,
        "checks_reported": max_check,
        "verification_time_s": verif_s,
        "wall_time_s": round(wall_s, 3),
    })

ver_proc = subprocess.run(["cargo", "kani", "--version"], capture_output=True, text=True)
report = {
    "kani_version": ver_proc.stdout.strip(),
    "solver": "cadical",
    "unwinding_assertions": True,
    "total_harnesses": len(harnesses),
    "passed": passed,
    "failed": failed,
    "unstubbed_harnesses": sum(1 for r in results if not r["stubbed"]),
    "stubbed_harnesses": sum(1 for r in results if r["stubbed"]),
    "total_verification_time_s": round(total_verif_s, 3),
    "total_wall_time_s": round(total_wall_s, 3),
    "results": results,
}
with open(out_json, "w", encoding="utf-8") as f:
    json.dump(report, f, indent=2)
    f.write("\n")

print(f"\nKani summary: {passed}/{len(harnesses)} passed, {failed} failed, verif_time={total_verif_s:.2f}s")
if failed > 0:
    sys.exit(1)
PY
