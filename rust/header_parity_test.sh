#!/bin/bash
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

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUST_HDR="${REPO_ROOT}/rust/include/Lerc_c_api.h"
CPP_HDR="${REPO_ROOT}/src/LercLib/include/Lerc_c_api.h"

[[ -f "${RUST_HDR}" ]] || { echo "ERROR: Missing ${RUST_HDR}" >&2; exit 1; }
[[ -f "${CPP_HDR}" ]] || { echo "ERROR: Missing ${CPP_HDR}" >&2; exit 1; }

cmp -s "${RUST_HDR}" "${CPP_HDR}" || {
  echo "ERROR: Lerc_c_api.h drifted between rust/include and src/LercLib/include" >&2
  diff -u "${CPP_HDR}" "${RUST_HDR}" >&2 || true
  exit 1
}

grep -q 'defined(LERC_STATIC)' "${RUST_HDR}" || {
  echo "ERROR: Lerc_c_api.h missing defined(LERC_STATIC)" >&2
  exit 1
}
grep -q 'defined(LERC_EXPORTS)' "${RUST_HDR}" || {
  echo "ERROR: Lerc_c_api.h missing defined(LERC_EXPORTS)" >&2
  exit 1
}
echo "Lerc_c_api.h parity OK"
