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

# Runs Verus formal verification on `lerc-rs`.
#
# Supports two invocation modes:
#   1. Direct sysroot mode (no rustup required): set `VERUS_SYSROOT` to a
#      directory containing `rust_verify`, `z3`, `libvstd.rlib`, `vstd.vir`,
#      `libverus_builtin*`, and `lib/` (matching rustc sysroot).
#   2. Standard upstream `verus` binary mode: set `VERUS_BIN` or put `verus` on
#      `PATH` (requires matching `rustup` toolchain).
#
# Extra arguments are forwarded to `rust_verify` / `verus` (e.g.,
# `--verify-module error`, `--time-expanded`, `--rlimit 20`).

set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
CRATE_ROOT="${SCRIPT_DIR}/src/lib.rs"
LOG_DIR="${VERUS_LOG_DIR:-$(mktemp -d)}"
CLEANUP_LOG_DIR=0
if [[ -z "${VERUS_LOG_DIR:-}" ]]; then
  CLEANUP_LOG_DIR=1
  trap 'rm -rf "${LOG_DIR}"' EXIT
fi

export RUST_MIN_STACK="${RUST_MIN_STACK:-20971520}"

if [[ -n "${VERUS_SYSROOT:-}" ]]; then
  SYS="${VERUS_SYSROOT}"
  export LD_LIBRARY_PATH="${SYS}/lib${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}"
  export VERUS_ROOT="${SYS}"
  export VERUS_Z3_PATH="${VERUS_Z3_PATH:-${SYS}/z3}"
  exec "${SYS}/rust_verify" \
    --crate-name lerc_rs \
    --crate-type lib \
    --edition 2024 \
    --sysroot "${SYS}" \
    --cfg verus_keep_ghost \
    -Z proc-macro-backtrace \
    -Z crate-attr='feature(proc_macro_hygiene)' \
    --extern verus_builtin="${SYS}/libverus_builtin.rlib" \
    --extern verus_builtin_macros="${SYS}/libverus_builtin_macros.so" \
    --extern verus_state_machines_macros="${SYS}/libverus_state_machines_macros.so" \
    --extern vstd="${SYS}/libvstd.rlib" \
    -L dependency="${SYS}" \
    --log-dir "${LOG_DIR}" \
    "${CRATE_ROOT}" \
    "$@"
else
  VERUS_BIN="${VERUS_BIN:-verus}"
  exec "${VERUS_BIN}" \
    --crate-name lerc_rs \
    --crate-type lib \
    --edition 2024 \
    -Z crate-attr='feature(proc_macro_hygiene)' \
    --log-dir "${LOG_DIR}" \
    "${CRATE_ROOT}" \
    "$@"
fi
