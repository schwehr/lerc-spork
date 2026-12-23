#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.cargo/bin:$HOME/.local/bin:$HOME/.elan/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUT_JSON="$REPO_ROOT/papers/verification/data/miri_results.json"

mkdir -p "$(dirname "$OUT_JSON")"

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

export CARGO_TARGET_DIR="$tmpdir/target"

LIB_SKIPS=(
  throughput_sanity_check
  simple_round_trip_all_bit_widths_v2_and_v6
  esri_huffman_modes_roundtrip_and_reject_corrupt_streams
  fpl_edge_and_error_paths_cover_packbits_unit_types_and_small_slices
  fpl_rejects_oom_amplification_symbol_overflow_and_handles_reordered_special_planes
  fpl_roundtrips_multilevel_float_and_multiband_double_and_rejects_bad_inputs
  compute_num_bytes_rle_matches_compress_across_all_transitions
  lerc1_valid_golden_fixtures_match_cpp_manifest
  lerc2_decode_char_depth2_delta_huffman_and_float_scalar_helpers
  lerc2_golden_fpl_and_4d_nodata_decode
  lerc2_all_34_invalid_fixtures_match_rust_status
  lerc2_all_42_valid_fixtures_match_manifest_sha256
  lerc2_encoder_matches_cpp_fixtures_byte_for_byte
  lerc2_encoder_matches_fpl_cpp_fixtures
  lerc2_encoder_matches_cpp_heuristic_goldens
  lerc2_fpl_heuristic_and_boundary_goldens_match_cpp_oracle
  lerc2_encoder_write_tile_const_zero_empty_wide_and_doubling
  lerc2_encoder_round_trips_lossy_and_custom_microblock_fixtures
  lerc2_cached_tiles_parity_swap_sparse_bypass_and_setter_invalidation
  lerc2_encoder_bit_plane_compression_and_raise_max_z_error
  lerc2_encoder_bitplane_and_huffman_edge_variants
  valid_fixtures_match_manifest_blob_info_and_band_ranges
)

LIB_SKIP_ARGS=()
for s in "${LIB_SKIPS[@]}"; do
  LIB_SKIP_ARGS+=(--skip "$s")
done

MIRI_VER="$(cargo +nightly miri --version)"
RUSTC_NIGHTLY="$(rustc +nightly --version)"

run_suite() {
  local label="$1"
  local flags="$2"
  shift 2
  local log_file="$tmpdir/${label}.log"

  echo "=== Miri [$label] flags='$flags' ==="
  local t0 t1
  t0=$(date +%s.%N)
  MIRIFLAGS="$flags" cargo +nightly miri test --manifest-path "$REPO_ROOT/rust/Cargo.toml" \
    --lib -- "$@" | tee "$log_file"
  t1=$(date +%s.%N)
  python3 -c "print(round($t1 - $t0, 3))" > "$tmpdir/${label}.time"
}

run_suite "stacked_borrows_lib" "-Zmiri-disable-isolation -Zmiri-strict-provenance" "${LIB_SKIP_ARGS[@]}"
run_suite "tree_borrows_lib" "-Zmiri-disable-isolation -Zmiri-strict-provenance -Zmiri-tree-borrows" "${LIB_SKIP_ARGS[@]}"

python3 - "$tmpdir" "$MIRI_VER" "$RUSTC_NIGHTLY" "$OUT_JSON" "${LIB_SKIPS[*]}" <<'PY'
import json
import pathlib
import re
import sys

tmpdir = pathlib.Path(sys.argv[1])
miri_ver = sys.argv[2].strip()
nightly_ver = sys.argv[3].strip()
out_path = pathlib.Path(sys.argv[4])
lib_skips = sys.argv[5].split()

def parse_run(name, flags, target, skipped):
    log = (tmpdir / f"{name}.log").read_text(encoding="utf-8")
    wall_s = float((tmpdir / f"{name}.time").read_text(encoding="utf-8").strip())
    m = re.search(
        r"test result: (\w+)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out",
        log,
    )
    if not m:
        raise SystemExit(f"Failed to parse Miri summary for {name}")
    return {
        "name": name,
        "flags": flags,
        "target": target,
        "status": m.group(1),
        "passed": int(m.group(2)),
        "failed": int(m.group(3)),
        "ignored": int(m.group(4)),
        "filtered_out": int(m.group(6)),
        "wall_s": wall_s,
        "skipped_slow_filters": skipped,
    }

runs = [
    parse_run("stacked_borrows_lib", "-Zmiri-disable-isolation -Zmiri-strict-provenance", "--lib", lib_skips),
    parse_run("tree_borrows_lib", "-Zmiri-disable-isolation -Zmiri-strict-provenance -Zmiri-tree-borrows", "--lib", lib_skips),
]

result = {
    "miri_version": miri_ver,
    "nightly_rustc": nightly_ver,
    "total_passed_executions": sum(r["passed"] for r in runs),
    "total_failed": sum(r["failed"] for r in runs),
    "total_wall_s": round(sum(r["wall_s"] for r in runs), 3),
    "skipped_integration_suites": [
        "c_api_integration_test (>30s batch C ABI & 98-fixture loop; FFI already covered by 5 ffi::tests::* in --lib)",
        "concurrency_test (>20s multi-thread stress loop)",
    ],
    "runs": runs,
}
out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(f"Wrote {out_path} ({result['total_passed_executions']} passed, {result['total_failed']} failed, {result['total_wall_s']}s)")
PY
