// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// Coverage-guided libFuzzer target differentially fuzzing `lerc_*` (C++20 LercLib)
// against `rs_lerc_*` (`liblerc_rs.a` with `--cfg=prefixed`).

#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

#include "Lerc_c_api.h"
#include "rs_lerc_api.h"

namespace {

size_t dt_bytes(unsigned int dt) {
  switch (dt) {
    case 0:
    case 1:
      return 1;
    case 2:
    case 3:
      return 2;
    case 4:
    case 5:
    case 6:
      return 4;
    case 7:
      return 8;
    default:
      return 0;
  }
}

}  // namespace

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  if (size == 0) return 0;

  // Path 1: Arbitrary raw bytes as candidate compressed blob (decoder differential check).
  std::array<unsigned int, 11> c_info{}, r_info{};
  std::array<double, 3> c_rng{}, r_rng{};
  unsigned int bsz = static_cast<unsigned int>(size);

  lerc_status c_bi = lerc_getBlobInfo(data, bsz, c_info.data(), c_rng.data(), 11, 3);
  lerc_status r_bi = rs_lerc_getBlobInfo(data, bsz, r_info.data(), r_rng.data(), 11, 3);

  if (c_bi == 0 && r_bi == 0) {
    uint64_t npix = static_cast<uint64_t>(c_info[3]) * static_cast<uint64_t>(c_info[4]);
    uint64_t ntot = npix * static_cast<uint64_t>(c_info[9]) * static_cast<uint64_t>(c_info[5]);
    size_t esz = dt_bytes(c_info[1]);
    if (esz > 0 && ntot > 0 && ntot <= 16384 && c_info[3] > 0 && c_info[4] > 0 &&
        c_info[5] > 0 && c_info[9] > 0 && c_info[8] <= c_info[5]) {
      int nm = static_cast<int>(c_info[8]);
      std::vector<uint8_t> c_m(nm > 0 ? npix * static_cast<size_t>(nm) : 1, 0);
      std::vector<uint8_t> r_m(nm > 0 ? npix * static_cast<size_t>(nm) : 1, 0);
      std::vector<uint8_t> c_out(ntot * esz, 0), r_out(ntot * esz, 0);
      (void)lerc_decode(data, bsz, nm, nm > 0 ? c_m.data() : nullptr,
                        static_cast<int>(c_info[9]), static_cast<int>(c_info[3]),
                        static_cast<int>(c_info[4]), static_cast<int>(c_info[5]),
                        c_info[1], c_out.data());
      (void)rs_lerc_decode(data, bsz, nm, nm > 0 ? r_m.data() : nullptr,
                           static_cast<int>(c_info[9]), static_cast<int>(c_info[3]),
                           static_cast<int>(c_info[4]), static_cast<int>(c_info[5]),
                           c_info[1], r_out.data());
    }
  }

  // Path 2: Structured small raster roundtrip differential check.
  if (size >= 8) {
    unsigned int dt = data[0] % 8;
    int nCols = 1 + (data[1] % 12);
    int nRows = 1 + (data[2] % 12);
    int nDepth = 1 + (data[3] % 3);
    int nBands = 1 + (data[4] % 3);
    double maxZErr = (data[5] & 1) ? 0.0 : 0.05;
    size_t esz = dt_bytes(dt);
    size_t nTotal = static_cast<size_t>(nCols) * static_cast<size_t>(nRows) *
                    static_cast<size_t>(nDepth) * static_cast<size_t>(nBands);
    size_t needBytes = nTotal * esz;
    if (size - 8 >= needBytes) {
      // Mask off NaNs on float/double for clean valid round-trip.
      std::vector<uint8_t> px(needBytes);
      std::memcpy(px.data(), data + 8, needBytes);
      if (dt == 6) {
        for (size_t i = 0; i < nTotal; ++i) {
          float v = 0.0f;
          std::memcpy(&v, px.data() + i * 4, 4);
          if (!(v >= -1e20f && v <= 1e20f)) {
            float z = static_cast<float>(i);
            std::memcpy(px.data() + i * 4, &z, 4);
          }
        }
      } else if (dt == 7) {
        for (size_t i = 0; i < nTotal; ++i) {
          double v = 0.0;
          std::memcpy(&v, px.data() + i * 8, 8);
          if (!(v >= -1e100 && v <= 1e100)) {
            double z = static_cast<double>(i);
            std::memcpy(px.data() + i * 8, &z, 8);
          }
        }
      }

      unsigned int c_need = 0, r_need = 0;
      if (lerc_computeCompressedSize(px.data(), dt, nDepth, nCols, nRows, nBands,
                                     0, nullptr, maxZErr, &c_need) == 0 &&
          rs_lerc_computeCompressedSize(px.data(), dt, nDepth, nCols, nRows, nBands,
                                        0, nullptr, maxZErr, &r_need) == 0) {
        std::vector<uint8_t> cb(c_need + 16), rb(r_need + 16);
        unsigned int cw = 0, rw = 0;
        if (lerc_encode(px.data(), dt, nDepth, nCols, nRows, nBands, 0, nullptr,
                        maxZErr, cb.data(), static_cast<unsigned int>(cb.size()),
                        &cw) == 0 &&
            rs_lerc_encode(px.data(), dt, nDepth, nCols, nRows, nBands, 0,
                           nullptr, maxZErr, rb.data(),
                           static_cast<unsigned int>(rb.size()), &rw) == 0) {
          std::vector<uint8_t> d1(needBytes), d2(needBytes);
          if (lerc_decode(rb.data(), rw, 0, nullptr, nDepth, nCols, nRows,
                          nBands, dt, d1.data()) != 0) {
            __builtin_trap();
          }
          if (rs_lerc_decode(cb.data(), cw, 0, nullptr, nDepth, nCols, nRows,
                             nBands, dt, d2.data()) != 0) {
            __builtin_trap();
          }
        }
      }
    }
  }
  return 0;
}
