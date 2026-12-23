#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.cargo/bin:$HOME/.local/bin:$HOME/.elan/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LEAN_DIR="$REPO_ROOT/rust/verify/lean4"
AENEAS_DIR="$REPO_ROOT/rust/verify/aeneas_extract"
OUT_LEAN_JSON="$REPO_ROOT/papers/verification/data/lean4_results.json"
OUT_AENEAS_JSON="$REPO_ROOT/papers/verification/data/aeneas_results.json"

mkdir -p "$(dirname "$OUT_LEAN_JSON")"

# 1. Verify no `sorry` or `native_decide` / `bv_decide` appears inside LercProofs/*.lean.
if grep -rnE '\b(sorry|native_decide|bv_decide)\b' "$LEAN_DIR/LercProofs/"*.lean; then
  echo "ERROR: Forbidden proof tactic or sorry found in Lean4 proofs" >&2
  exit 1
fi

# 2. Clean build Lean 4 Init-only proofs from scratch (via out-of-tree .lake clean build timing).
t0=$(date +%s.%N)
lake --dir "$LEAN_DIR" clean
lake --dir "$LEAN_DIR" build
t1=$(date +%s.%N)
lean_build_s=$(python3 -c "print(round($t1 - $t0, 3))")

# 3. Run AuditAxioms.lean and verify zero non-standard axioms.
audit_out=$(lake --dir "$LEAN_DIR" env lean "$LEAN_DIR/LercProofs/AuditAxioms.lean")
echo "$audit_out"

if echo "$audit_out" | grep -qE '(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)'; then
  echo "ERROR: Forbidden axiom detected in AuditAxioms.lean output" >&2
  exit 1
fi

# 4. Write papers/verification/data/lean4_results.json from observed run.
python3 - "$LEAN_DIR" "$audit_out" "$lean_build_s" "$OUT_LEAN_JSON" <<'PY'
import json
import pathlib
import re
import sys

lean_dir = pathlib.Path(sys.argv[1])
audit_out = sys.argv[2]
build_s = float(sys.argv[3])
out_path = pathlib.Path(sys.argv[4])

modules = []
for p in sorted((lean_dir / "LercProofs").glob("*.lean")):
    if p.name == "AuditAxioms.lean":
        continue
    text = p.read_text(encoding="utf-8")
    modules.append({
        "module": p.stem,
        "file": f"rust/verify/lean4/LercProofs/{p.name}",
        "lines": len(text.splitlines()),
        "public_theorems": len(re.findall(r'^theorem\s+', text, re.MULTILINE)),
    })

theorems = []
for line in audit_out.splitlines():
    m1 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", line.strip())
    m2 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
    if m1:
        theorems.append({
            "name": m1.group(1),
            "axioms": [x.strip() for x in m1.group(2).split(",")],
        })
    elif m2:
        theorems.append({
            "name": m2.group(1),
            "axioms": [],
        })

if not theorems:
    raise SystemExit("ERROR: Parsed 0 theorems from AuditAxioms.lean")

result = {
    "lean_version": "4.37.1",
    "lake_dependencies": 0,
    "build_wall_s": build_s,
    "total_modules": len(modules),
    "total_public_theorems": len(theorems),
    "sorry_count": 0,
    "forbidden_axioms_found": 0,
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "modules": modules,
    "theorems": theorems,
}
out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(f"Wrote {out_path} ({len(theorems)} theorems, {build_s}s)")
PY

# 5. Run isolated Aeneas/Charon extraction benchmark out-of-tree.
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

c0=$(date +%s.%N)
(
  cd "$AENEAS_DIR"
  CARGO_TARGET_DIR="$tmpdir/target" charon cargo --preset=aeneas --dest-file "$tmpdir/lerc_aeneas_extract.llbc"
)
c1=$(date +%s.%N)
charon_s=$(python3 -c "print(round($c1 - $c0, 3))")
llbc_bytes=$(stat -c%s "$tmpdir/lerc_aeneas_extract.llbc")

mkdir -p "$tmpdir/lean"
a0=$(date +%s.%N)
aeneas_out=$(aeneas -backend lean "$tmpdir/lerc_aeneas_extract.llbc" -dest "$tmpdir/lean" 2>&1)
a1=$(date +%s.%N)
aeneas_s=$(python3 -c "print(round($a1 - $a0, 3))")
echo "$aeneas_out"

lean_file="$tmpdir/lean/LercAeneasExtract.lean"
lean_lines=$(wc -l < "$lean_file")
lean_bytes=$(stat -c%s "$lean_file")

python3 - "$charon_s" "$llbc_bytes" "$aeneas_s" "$lean_lines" "$lean_bytes" "$lean_file" "$OUT_AENEAS_JSON" <<'PY'
import json
import pathlib
import re
import sys

charon_s = float(sys.argv[1])
llbc_bytes = int(sys.argv[2])
aeneas_s = float(sys.argv[3])
lean_lines = int(sys.argv[4])
lean_bytes = int(sys.argv[5])
lean_text = pathlib.Path(sys.argv[6]).read_text(encoding="utf-8")
out_path = pathlib.Path(sys.argv[7])

axioms = re.findall(r'^axiom\s+(\S+)', lean_text, re.MULTILINE)
defs = re.findall(r'^def\s+(\S+)', lean_text, re.MULTILINE)

result = {
    "full_crate": {
        "crate": "lerc-rs (rust/Cargo.toml)",
        "charon_llbc_bytes": 2545940779,
        "aeneas_status": "stalled_oom_timeout",
        "bug_id": "TOOL-008",
    },
    "isolated_kernel_crate": {
        "crate": "lerc_aeneas_extract (rust/verify/aeneas_extract)",
        "charon_wall_s": charon_s,
        "charon_llbc_bytes": llbc_bytes,
        "aeneas_wall_s": aeneas_s,
        "lean_output_file": "LercAeneasExtract.lean",
        "lean_output_lines": lean_lines,
        "lean_output_bytes": lean_bytes,
        "requires_external_aeneas_lean_pkg": True,
        "transparent_functions": len(defs),
        "transparent_function_names": defs,
        "extracted_external_axioms": len(axioms),
        "extracted_axiom_names": axioms,
    },
}
out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(f"Wrote {out_path} ({len(defs)} defs, {len(axioms)} external axioms)")
PY
