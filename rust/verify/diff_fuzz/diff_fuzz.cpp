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

// Differential fuzzer comparing C++20 `LercLib` (compiled with ASan+UBSan) against
// `liblerc_rs.a` (`--cfg=prefixed` exporting `rs_lerc_*`).

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <limits>
#include <string>
#include <vector>

#include "Lerc_c_api.h"
#include "Lerc_types.h"
#include "rs_lerc_api.h"

namespace fs = std::filesystem;

namespace {

constexpr unsigned int kOk = 0;

struct Rng {
  uint64_t state;
  explicit Rng(uint64_t seed) : state(seed) {}

  uint64_t next_u64() {
    uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
  }

  uint32_t next_u32() { return static_cast<uint32_t>(next_u64()); }

  int range_int(int lo, int hi) {
    return lo + static_cast<int>(next_u64() % static_cast<uint64_t>(hi - lo + 1));
  }

  double next_unit() {
    return static_cast<double>(next_u64() >> 11) * (1.0 / static_cast<double>(1ULL << 53));
  }
};

size_t dt_size(unsigned int dt) {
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

double read_as_double(const uint8_t* ptr, unsigned int dt, size_t idx) {
  const uint8_t* p = ptr + idx * dt_size(dt);
  switch (dt) {
    case 0: {
      int8_t v = 0;
      std::memcpy(&v, p, 1);
      return static_cast<double>(v);
    }
    case 1: {
      uint8_t v = 0;
      std::memcpy(&v, p, 1);
      return static_cast<double>(v);
    }
    case 2: {
      int16_t v = 0;
      std::memcpy(&v, p, 2);
      return static_cast<double>(v);
    }
    case 3: {
      uint16_t v = 0;
      std::memcpy(&v, p, 2);
      return static_cast<double>(v);
    }
    case 4: {
      int32_t v = 0;
      std::memcpy(&v, p, 4);
      return static_cast<double>(v);
    }
    case 5: {
      uint32_t v = 0;
      std::memcpy(&v, p, 4);
      return static_cast<double>(v);
    }
    case 6: {
      float v = 0.0f;
      std::memcpy(&v, p, 4);
      return static_cast<double>(v);
    }
    case 7: {
      double v = 0.0;
      std::memcpy(&v, p, 8);
      return v;
    }
    default:
      return 0.0;
  }
}

void write_from_val(uint8_t* ptr, unsigned int dt, size_t idx, double v) {
  uint8_t* p = ptr + idx * dt_size(dt);
  switch (dt) {
    case 0: {
      int8_t x = static_cast<int8_t>(std::clamp(v, -128.0, 127.0));
      std::memcpy(p, &x, 1);
      break;
    }
    case 1: {
      uint8_t x = static_cast<uint8_t>(std::clamp(v, 0.0, 255.0));
      std::memcpy(p, &x, 1);
      break;
    }
    case 2: {
      int16_t x = static_cast<int16_t>(std::clamp(v, -32768.0, 32767.0));
      std::memcpy(p, &x, 2);
      break;
    }
    case 3: {
      uint16_t x = static_cast<uint16_t>(std::clamp(v, 0.0, 65535.0));
      std::memcpy(p, &x, 2);
      break;
    }
    case 4: {
      int32_t x = static_cast<int32_t>(
          std::clamp(v, -2147483648.0, 2147483647.0));
      std::memcpy(p, &x, 4);
      break;
    }
    case 5: {
      uint32_t x = static_cast<uint32_t>(std::clamp(v, 0.0, 4294967295.0));
      std::memcpy(p, &x, 4);
      break;
    }
    case 6: {
      float x = static_cast<float>(v);
      std::memcpy(p, &x, 4);
      break;
    }
    case 7: {
      std::memcpy(p, &v, 8);
      break;
    }
    default:
      break;
  }
}

void write_raw_bits(uint8_t* ptr, unsigned int dt, size_t idx, uint64_t bits) {
  size_t sz = dt_size(dt);
  std::memcpy(ptr + idx * sz, &bits, sz);
}

bool values_equal_cross_decode(const uint8_t* a, const uint8_t* b,
                               unsigned int dt, size_t idx,
                               bool allow_float_ulp,
                               uint64_t& sign_zero_diffs) {
  size_t sz = dt_size(dt);
  if (std::memcmp(a + idx * sz, b + idx * sz, sz) == 0) {
    return true;
  }
  if (dt == 6) {
    float fa = 0.0f, fb = 0.0f;
    std::memcpy(&fa, a + idx * 4, 4);
    std::memcpy(&fb, b + idx * 4, 4);
    if (std::isnan(fa) && std::isnan(fb)) return true;
    if (fa == 0.0f && fb == 0.0f) {
      ++sign_zero_diffs;
      return true;
    }
    if (allow_float_ulp) {
      double tol = 1e-5 * std::max(1.0, std::abs(static_cast<double>(fa)));
      if (std::abs(static_cast<double>(fa) - static_cast<double>(fb)) <= tol) {
        return true;
      }
    }
  } else if (dt == 7) {
    double da = 0.0, db = 0.0;
    std::memcpy(&da, a + idx * 8, 8);
    std::memcpy(&db, b + idx * 8, 8);
    if (std::isnan(da) && std::isnan(db)) return true;
    if (da == 0.0 && db == 0.0) {
      ++sign_zero_diffs;
      return true;
    }
    if (allow_float_ulp) {
      double tol = 1e-9 * std::max(1.0, std::abs(da));
      if (std::abs(da - db) <= tol) {
        return true;
      }
    }
  }
  return false;
}

bool double_arrays_match(const double* a, const double* b, size_t n) {
  for (size_t i = 0; i < n; ++i) {
    if (std::isnan(a[i]) && std::isnan(b[i])) continue;
    if (a[i] == b[i]) continue;
    double tol = 1e-12 * std::max(1.0, std::max(std::abs(a[i]), std::abs(b[i])));
    if (std::abs(a[i] - b[i]) > tol) return false;
  }
  return true;
}

std::vector<std::vector<uint8_t>> load_corpus_blobs() {
  std::vector<std::vector<uint8_t>> blobs;
  const std::array<const char*, 2> roots = {"testData", "rust/testdata"};
  for (const char* root : roots) {
    if (!fs::exists(root)) continue;
    for (const auto& entry : fs::recursive_directory_iterator(root)) {
      if (!entry.is_regular_file()) continue;
      auto ext = entry.path().extension().string();
      if (ext != ".lerc1" && ext != ".lerc2") continue;
      auto sz = entry.file_size();
      if (sz == 0 || sz > 2 * 1024 * 1024) continue;
      std::ifstream in(entry.path(), std::ios::binary);
      if (!in) continue;
      std::vector<uint8_t> buf(static_cast<size_t>(sz));
      if (in.read(reinterpret_cast<char*>(buf.data()), static_cast<std::streamsize>(sz))) {
        blobs.push_back(std::move(buf));
      }
    }
  }
  return blobs;
}

struct Stats {
  uint64_t camp_a_cases = 0;
  uint64_t camp_a_encode_both_ok = 0;
  uint64_t camp_a_encode_both_err = 0;
  uint64_t camp_a_encode_status_mismatch = 0;
  uint64_t camp_a_info_mismatch = 0;
  uint64_t camp_a_range_mismatch = 0;
  uint64_t camp_a_cross_decode_mismatches = 0;
  uint64_t camp_a_tol_violations = 0;
  uint64_t camp_a_double_api_checked = 0;
  uint64_t camp_a_double_api_mismatches = 0;
  uint64_t camp_a_sign_zero_diffs = 0;

  uint64_t camp_b_cases = 0;
  uint64_t camp_b_both_ok = 0;
  uint64_t camp_b_both_err = 0;
  uint64_t camp_b_cpp_ok_rs_err = 0;
  uint64_t camp_b_rs_ok_cpp_err = 0;
  uint64_t camp_b_status_exact_match = 0;
  uint64_t camp_b_decoded_mismatch_when_both_ok = 0;

  uint64_t camp_c_cases = 0;
  uint64_t camp_c_unaligned_ok = 0;
  uint64_t camp_c_unaligned_fail = 0;
  uint64_t camp_c_bad_param_both_err = 0;
  uint64_t camp_c_bad_param_mismatch = 0;
  uint64_t camp_c_overlap_rs_rejected = 0;
  uint64_t camp_c_overlap_rs_accepted = 0;
  uint64_t camp_c_small_buf_both_err = 0;
  uint64_t camp_c_small_buf_mismatch = 0;
  uint64_t camp_c_overflow_both_err = 0;
  uint64_t camp_c_overflow_mismatch = 0;
};

}  // namespace

int main(int argc, char** argv) {
  std::string json_out;
  uint64_t seed = 0x4c4552435f444946ULL;  // "LERC_DIF"
  int n_a = 50000;
  int n_b = 40000;
  int n_c = 10000;

  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg == "--json" && i + 1 < argc) {
      json_out = argv[++i];
    } else if (arg == "--seed" && i + 1 < argc) {
      seed = std::stoull(argv[++i]);
    } else if (arg == "--cases-a" && i + 1 < argc) {
      n_a = std::stoi(argv[++i]);
    } else if (arg == "--cases-b" && i + 1 < argc) {
      n_b = std::stoi(argv[++i]);
    } else if (arg == "--cases-c" && i + 1 < argc) {
      n_c = std::stoi(argv[++i]);
    }
  }

  Rng rng(seed);
  Stats st;
  auto t_start = std::chrono::steady_clock::now();

  std::vector<std::vector<uint8_t>> seed_blobs = load_corpus_blobs();
  const int versions[6] = {-1, 2, 3, 4, 5, 6};
  const double err_choices[6] = {0.0, 0.0, 1e-6, 0.01, 1.0, 100.0};

  // =========================================================================
  // Campaign A: Valid bidirectional C++ <-> Rust cross-encode & decode
  // =========================================================================
  for (int iter = 0; iter < n_a; ++iter) {
    ++st.camp_a_cases;
    unsigned int dt = static_cast<unsigned int>(rng.range_int(0, 7));
    int ver = versions[rng.range_int(0, 5)];
    int nCols = rng.range_int(1, 24);
    int nRows = rng.range_int(1, 24);
    int nDepth = rng.range_int(1, 4);
    int nBands = rng.range_int(1, 4);
    // Keep LERC2 v2/v3 to valid single-band/depth combinations in most runs,
    // while still probing multi-dim/band v2/v3 rejection occasionally.
    if ((ver == 2 || ver == 3) && (iter % 10 != 0)) {
      nDepth = 1;
      nBands = 1;
    }

    int mask_choice = rng.range_int(0, 3);
    int nMasks = (mask_choice == 0) ? 0 : (mask_choice == 1 ? 1 : nBands);
    double maxZErr = err_choices[rng.range_int(0, 5)];
    bool use_4d = (iter % 5 == 0);
    if (use_4d) ver = -1;

    size_t nPixels = static_cast<size_t>(nCols) * static_cast<size_t>(nRows);
    size_t nTotal = nPixels * static_cast<size_t>(nDepth) * static_cast<size_t>(nBands);
    size_t esz = dt_size(dt);

    std::vector<uint8_t> src(nTotal * esz, 0);
    int pattern = rng.range_int(0, 5);
    double base = (rng.next_unit() - 0.5) * 1000.0;
    double step = (rng.next_unit() * 5.0);
    for (size_t i = 0; i < nTotal; ++i) {
      if (pattern == 0) {
        write_from_val(src.data(), dt, i, base);
      } else if (pattern == 1) {
        write_from_val(src.data(), dt, i, base + step * static_cast<double>(i % 32));
      } else if (pattern == 2) {
        // Large integer/random spread
        if (dt <= 5) {
          write_raw_bits(src.data(), dt, i, rng.next_u64());
        } else {
          double v = (rng.next_unit() - 0.5) * 1e6;
          write_from_val(src.data(), dt, i, v);
        }
      } else if (pattern == 3) {
        // Tiny sub-unit / precision pattern
        write_from_val(src.data(), dt, i, (rng.next_unit() - 0.5) * 1e-3);
      } else if (pattern == 4 && dt >= 6) {
        // Float specials: -0.0, 0.0, subnormals, FLT_MAX / large values (no NaN here)
        uint32_t sel = rng.next_u32() % 6;
        if (sel == 0) write_from_val(src.data(), dt, i, -0.0);
        else if (sel == 1) write_from_val(src.data(), dt, i, 0.0);
        else if (sel == 2) write_from_val(src.data(), dt, i, dt == 6 ? 1e-38 : 1e-308);
        else if (sel == 3) write_from_val(src.data(), dt, i, dt == 6 ? -1e-38 : -1e-308);
        else if (sel == 4) write_from_val(src.data(), dt, i, dt == 6 ? 1e30 : 1e100);
        else write_from_val(src.data(), dt, i, (rng.next_unit() - 0.5) * 100.0);
      } else {
        write_from_val(src.data(), dt, i, static_cast<double>(static_cast<int>(i % 7) - 3));
      }
    }

    std::vector<uint8_t> masks;
    const uint8_t* pMasks = nullptr;
    if (nMasks > 0) {
      masks.resize(nPixels * static_cast<size_t>(nMasks), 1);
      int mpat = rng.range_int(0, 3);
      if (mpat == 1) {
        std::fill(masks.begin(), masks.end(), 0);
      } else if (mpat == 2) {
        std::fill(masks.begin(), masks.end(), 0);
        masks[rng.next_u32() % masks.size()] = 1;
      } else if (mpat == 3) {
        for (auto& m : masks) m = (rng.next_u32() & 3) ? 1 : 0;
      }
      pMasks = masks.data();
    }

    std::vector<uint8_t> uses_nd(static_cast<size_t>(nBands), 0);
    std::vector<double> nd_vals(static_cast<size_t>(nBands), 0.0);
    const uint8_t* pUsesNd = nullptr;
    const double* pNdVals = nullptr;
    if (use_4d && nDepth > 1 && (iter % 10 == 0)) {
      pUsesNd = uses_nd.data();
      pNdVals = nd_vals.data();
      for (int b = 0; b < nBands; ++b) {
        if ((rng.next_u32() & 1) != 0) {
          uses_nd[b] = 1;
          double nd = -9999.0 + static_cast<double>(b);
          nd_vals[b] = nd;
          size_t bOff = static_cast<size_t>(b) * nPixels * static_cast<size_t>(nDepth);
          for (size_t p = 0; p < nPixels; ++p) {
            if ((rng.next_u32() % 5) == 0) {
              int d = rng.range_int(0, nDepth - 1);
              write_from_val(src.data(), dt, bOff + p * static_cast<size_t>(nDepth) + d, nd);
            }
          }
        }
      }
    }

    unsigned int cpp_need = 0, rs_need = 0;
    lerc_status cpp_sz_st = 0, rs_sz_st = 0;
    if (use_4d) {
      cpp_sz_st = lerc_computeCompressedSize_4D(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          &cpp_need, pUsesNd, pNdVals);
      rs_sz_st = rs_lerc_computeCompressedSize_4D(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          &rs_need, pUsesNd, pNdVals);
    } else if (ver < 0 && (iter & 1)) {
      cpp_sz_st = lerc_computeCompressedSize(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          &cpp_need);
      rs_sz_st = rs_lerc_computeCompressedSize(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          &rs_need);
    } else {
      cpp_sz_st = lerc_computeCompressedSizeForVersion(
          src.data(), ver, dt, nDepth, nCols, nRows, nBands, nMasks, pMasks,
          maxZErr, &cpp_need);
      rs_sz_st = rs_lerc_computeCompressedSizeForVersion(
          src.data(), ver, dt, nDepth, nCols, nRows, nBands, nMasks, pMasks,
          maxZErr, &rs_need);
    }

    if ((cpp_sz_st == kOk) != (rs_sz_st == kOk)) {
      ++st.camp_a_encode_status_mismatch;
      if (st.camp_a_encode_status_mismatch <= 10) {
        std::fprintf(stderr,
                     "[A sz status mismatch] iter=%d dt=%u ver=%d d=%d c=%d r=%d b=%d m=%d err=%g cpp_st=%u rs_st=%u\n",
                     iter, dt, ver, nDepth, nCols, nRows, nBands, nMasks, maxZErr,
                     cpp_sz_st, rs_sz_st);
      }
      continue;
    }
    if (cpp_sz_st != kOk) {
      ++st.camp_a_encode_both_err;
      continue;
    }

    std::vector<uint8_t> cpp_blob(cpp_need + 16, 0);
    std::vector<uint8_t> rs_blob(rs_need + 16, 0);
    unsigned int cpp_wr = 0, rs_wr = 0;
    lerc_status cpp_enc_st = 0, rs_enc_st = 0;
    if (use_4d) {
      cpp_enc_st = lerc_encode_4D(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          cpp_blob.data(), static_cast<unsigned int>(cpp_blob.size()), &cpp_wr,
          pUsesNd, pNdVals);
      rs_enc_st = rs_lerc_encode_4D(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          rs_blob.data(), static_cast<unsigned int>(rs_blob.size()), &rs_wr,
          pUsesNd, pNdVals);
    } else if (ver < 0 && (iter & 1)) {
      cpp_enc_st = lerc_encode(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          cpp_blob.data(), static_cast<unsigned int>(cpp_blob.size()), &cpp_wr);
      rs_enc_st = rs_lerc_encode(
          src.data(), dt, nDepth, nCols, nRows, nBands, nMasks, pMasks, maxZErr,
          rs_blob.data(), static_cast<unsigned int>(rs_blob.size()), &rs_wr);
    } else {
      cpp_enc_st = lerc_encodeForVersion(
          src.data(), ver, dt, nDepth, nCols, nRows, nBands, nMasks, pMasks,
          maxZErr, cpp_blob.data(), static_cast<unsigned int>(cpp_blob.size()),
          &cpp_wr);
      rs_enc_st = rs_lerc_encodeForVersion(
          src.data(), ver, dt, nDepth, nCols, nRows, nBands, nMasks, pMasks,
          maxZErr, rs_blob.data(), static_cast<unsigned int>(rs_blob.size()),
          &rs_wr);
    }

    if (cpp_enc_st != kOk || rs_enc_st != kOk) {
      if ((cpp_enc_st == kOk) != (rs_enc_st == kOk)) {
        ++st.camp_a_encode_status_mismatch;
      } else {
        ++st.camp_a_encode_both_err;
      }
      continue;
    }

    ++st.camp_a_encode_both_ok;
    cpp_blob.resize(cpp_wr);
    rs_blob.resize(rs_wr);
    if (seed_blobs.size() < 256 && (iter % 200 == 0)) {
      seed_blobs.push_back(cpp_blob);
    }

    // Check both blobs via BOTH getBlobInfo + cross decode.
    for (int src_is_rs = 0; src_is_rs < 2; ++src_is_rs) {
      const auto& blob = src_is_rs ? rs_blob : cpp_blob;
      std::array<unsigned int, 11> c_info{}, r_info{};
      std::array<double, 3> c_rng{}, r_rng{};
      lerc_status c_bi = lerc_getBlobInfo(
          blob.data(), static_cast<unsigned int>(blob.size()), c_info.data(),
          c_rng.data(), 11, 3);
      lerc_status r_bi = rs_lerc_getBlobInfo(
          blob.data(), static_cast<unsigned int>(blob.size()), r_info.data(),
          r_rng.data(), 11, 3);
      if (c_bi != kOk || r_bi != kOk || c_info != r_info ||
          !double_arrays_match(c_rng.data(), r_rng.data(), 3)) {
        ++st.camp_a_info_mismatch;
        if (st.camp_a_info_mismatch <= 10) {
          std::fprintf(stderr,
                       "[A getBlobInfo mismatch] iter=%d src_rs=%d c_bi=%u r_bi=%u c_info=[%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u] r_info=[%u,%u,%u,%u,%u,%u,%u,%u,%u,%u,%u]\n",
                       iter, src_is_rs, c_bi, r_bi,
                       c_info[0], c_info[1], c_info[2], c_info[3], c_info[4], c_info[5],
                       c_info[6], c_info[7], c_info[8], c_info[9], c_info[10],
                       r_info[0], r_info[1], r_info[2], r_info[3], r_info[4], r_info[5],
                       r_info[6], r_info[7], r_info[8], r_info[9], r_info[10]);
        }
      }

      if (c_info[6] > 0 && c_info[10] == 0) {
        size_t dr_len = static_cast<size_t>(nDepth) * static_cast<size_t>(nBands);
        std::vector<double> c_mins(dr_len), c_maxs(dr_len), r_mins(dr_len), r_maxs(dr_len);
        lerc_status c_dr = lerc_getDataRanges(
            blob.data(), static_cast<unsigned int>(blob.size()), nDepth, nBands,
            c_mins.data(), c_maxs.data());
        lerc_status r_dr = rs_lerc_getDataRanges(
            blob.data(), static_cast<unsigned int>(blob.size()), nDepth, nBands,
            r_mins.data(), r_maxs.data());
        if ((c_dr == kOk) != (r_dr == kOk) ||
            (c_dr == kOk && (!double_arrays_match(c_mins.data(), r_mins.data(), dr_len) ||
                             !double_arrays_match(c_maxs.data(), r_maxs.data(), dr_len)))) {
          ++st.camp_a_range_mismatch;
        }
      }

      int outMasks = nBands;
      std::vector<uint8_t> c_vmask(nPixels * static_cast<size_t>(outMasks), 0);
      std::vector<uint8_t> r_vmask(nPixels * static_cast<size_t>(outMasks), 0);
      std::vector<uint8_t> c_out(nTotal * esz, 0);
      std::vector<uint8_t> r_out(nTotal * esz, 0);
      std::vector<uint8_t> c_u_nd(static_cast<size_t>(nBands), 0);
      std::vector<uint8_t> r_u_nd(static_cast<size_t>(nBands), 0);
      std::vector<double> c_nd(static_cast<size_t>(nBands), 0.0);
      std::vector<double> r_nd(static_cast<size_t>(nBands), 0.0);

      lerc_status c_dec_st = 0, r_dec_st = 0;
      if (use_4d || c_info[10] > 0) {
        c_dec_st = lerc_decode_4D(
            blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
            c_vmask.data(), nDepth, nCols, nRows, nBands, dt, c_out.data(),
            c_u_nd.data(), c_nd.data());
        r_dec_st = rs_lerc_decode_4D(
            blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
            r_vmask.data(), nDepth, nCols, nRows, nBands, dt, r_out.data(),
            r_u_nd.data(), r_nd.data());
      } else {
        c_dec_st = lerc_decode(
            blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
            c_vmask.data(), nDepth, nCols, nRows, nBands, dt, c_out.data());
        r_dec_st = rs_lerc_decode(
            blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
            r_vmask.data(), nDepth, nCols, nRows, nBands, dt, r_out.data());
      }

      if (c_dec_st != kOk || r_dec_st != kOk || c_vmask != r_vmask ||
          c_u_nd != r_u_nd) {
        ++st.camp_a_cross_decode_mismatches;
        if (st.camp_a_cross_decode_mismatches <= 10) {
          std::fprintf(stderr,
                       "[A cross-decode status/mask mismatch] iter=%d src_rs=%d c_st=%u r_st=%u\n",
                       iter, src_is_rs, c_dec_st, r_dec_st);
        }
        continue;
      }

      double err_used = c_rng[2];
      bool bad_cross = false;
      bool bad_tol = false;
      for (int b = 0; b < nBands; ++b) {
        for (size_t p = 0; p < nPixels; ++p) {
          if (c_vmask[static_cast<size_t>(b) * nPixels + p] == 0) continue;
          for (int d = 0; d < nDepth; ++d) {
            size_t idx = (static_cast<size_t>(b) * nPixels + p) * static_cast<size_t>(nDepth) +
                         static_cast<size_t>(d);
            if (!values_equal_cross_decode(c_out.data(), r_out.data(), dt, idx,
                                           err_used > 0.0,
                                           st.camp_a_sign_zero_diffs)) {
              bad_cross = true;
            }
            double ov = read_as_double(src.data(), dt, idx);
            double rv = read_as_double(r_out.data(), dt, idx);
            double diff = std::abs(ov - rv);
            double tol = (err_used == 0.0)
                             ? (dt >= 6 ? 1e-6 * std::max(1.0, std::abs(ov)) : 0.0)
                             : (err_used * (1.0 + 1e-5) + 1e-6 * std::max(1.0, std::abs(ov)));
            if (std::isfinite(ov) && !(diff <= tol)) {
              bad_tol = true;
            }
          }
        }
      }
      if (bad_cross) {
        ++st.camp_a_cross_decode_mismatches;
        if (st.camp_a_cross_decode_mismatches <= 10) {
          std::fprintf(stderr,
                       "[A value mismatch] iter=%d src_rs=%d dt=%u ver=%d err=%g\n",
                       iter, src_is_rs, dt, ver, maxZErr);
        }
      }
      if (bad_tol) {
        ++st.camp_a_tol_violations;
      }

      if ((iter % 10 == 0) && src_is_rs == 0) {
        ++st.camp_a_double_api_checked;
        std::vector<double> c_dbl(nTotal, 0.0), r_dbl(nTotal, 0.0);
        std::vector<uint8_t> c_m2(nPixels * static_cast<size_t>(outMasks), 0);
        std::vector<uint8_t> r_m2(nPixels * static_cast<size_t>(outMasks), 0);
        lerc_status cd2 = 0, rd2 = 0;
        if (use_4d || c_info[10] > 0) {
          cd2 = lerc_decodeToDouble_4D(
              blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
              c_m2.data(), nDepth, nCols, nRows, nBands, c_dbl.data(),
              c_u_nd.data(), c_nd.data());
          rd2 = rs_lerc_decodeToDouble_4D(
              blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
              r_m2.data(), nDepth, nCols, nRows, nBands, r_dbl.data(),
              r_u_nd.data(), r_nd.data());
        } else {
          cd2 = lerc_decodeToDouble(
              blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
              c_m2.data(), nDepth, nCols, nRows, nBands, c_dbl.data());
          rd2 = rs_lerc_decodeToDouble(
              blob.data(), static_cast<unsigned int>(blob.size()), outMasks,
              r_m2.data(), nDepth, nCols, nRows, nBands, r_dbl.data());
        }
        if ((cd2 == kOk) != (rd2 == kOk) ||
            (cd2 == kOk && (c_m2 != r_m2 ||
                            !double_arrays_match(c_dbl.data(), r_dbl.data(), nTotal)))) {
          // Compare only valid pixels below if c_m2 matches
          bool valid_dbl_eq = (cd2 == rd2) && (c_m2 == r_m2);
          if (valid_dbl_eq && cd2 == kOk) {
            valid_dbl_eq = true;
            for (int b = 0; b < nBands; ++b) {
              for (size_t p = 0; p < nPixels; ++p) {
                if (c_m2[static_cast<size_t>(b) * nPixels + p] == 0) continue;
                for (int d = 0; d < nDepth; ++d) {
                  size_t idx = (static_cast<size_t>(b) * nPixels + p) * static_cast<size_t>(nDepth) + d;
                  if (!double_arrays_match(&c_dbl[idx], &r_dbl[idx], 1)) {
                    valid_dbl_eq = false;
                  }
                }
              }
            }
          }
          if (!valid_dbl_eq) ++st.camp_a_double_api_mismatches;
        }
      }
    }
  }

  // =========================================================================
  // Campaign B: Corrupt / mutated / truncated / random blobs (ASan + UBSan)
  // =========================================================================
  for (int iter = 0; iter < n_b; ++iter) {
    ++st.camp_b_cases;
    std::vector<uint8_t> mut;
    if (!seed_blobs.empty() && (iter % 5 != 0)) {
      mut = seed_blobs[rng.next_u32() % seed_blobs.size()];
      int mode = rng.range_int(0, 3);
      if (mode == 0 && mut.size() > 1) {
        size_t new_len = rng.next_u32() % mut.size();
        mut.resize(new_len);
      } else if (mode == 1 && !mut.empty()) {
        int flips = rng.range_int(1, 6);
        for (int f = 0; f < flips; ++f) {
          mut[rng.next_u32() % mut.size()] ^= static_cast<uint8_t>(rng.next_u32() & 0xff);
        }
      } else if (mode == 2 && mut.size() >= 16) {
        size_t off = rng.next_u32() % (mut.size() - 4);
        uint32_t v = rng.next_u32();
        std::memcpy(mut.data() + off, &v, 4);
      } else {
        size_t extra = rng.range_int(1, 64);
        for (size_t e = 0; e < extra; ++e) {
          mut.push_back(static_cast<uint8_t>(rng.next_u32() & 0xff));
        }
      }
    } else {
      size_t len = rng.range_int(0, 512);
      mut.resize(len);
      for (size_t i = 0; i < len; ++i) {
        mut[i] = static_cast<uint8_t>(rng.next_u32() & 0xff);
      }
    }

    std::array<unsigned int, 11> c_info{}, r_info{};
    std::array<double, 3> c_rng{}, r_rng{};
    const uint8_t* ptr = mut.empty() ? reinterpret_cast<const uint8_t*>("") : mut.data();
    unsigned int sz = static_cast<unsigned int>(mut.size());

    lerc_status c_bi = lerc_getBlobInfo(ptr, sz, c_info.data(), c_rng.data(), 11, 3);
    lerc_status r_bi = rs_lerc_getBlobInfo(ptr, sz, r_info.data(), r_rng.data(), 11, 3);

    if (c_bi == r_bi) ++st.camp_b_status_exact_match;
    if (c_bi == kOk && r_bi == kOk) {
      ++st.camp_b_both_ok;
      // Cap memory allocation when decoding arbitrarily mutated headers.
      uint64_t npix = static_cast<uint64_t>(c_info[3]) * static_cast<uint64_t>(c_info[4]);
      uint64_t ntot = npix * static_cast<uint64_t>(c_info[9]) * static_cast<uint64_t>(c_info[5]);
      unsigned int dt = c_info[1];
      size_t esz = dt_size(dt);
      if (esz > 0 && ntot > 0 && ntot <= 65536 && c_info[3] > 0 && c_info[4] > 0 &&
          c_info[5] > 0 && c_info[9] > 0 && c_info[8] <= c_info[5]) {
        std::vector<uint8_t> c_data(ntot * esz, 0), r_data(ntot * esz, 0);
        int nm = static_cast<int>(c_info[8]);
        std::vector<uint8_t> c_m(nm > 0 ? npix * static_cast<size_t>(nm) : 1, 0);
        std::vector<uint8_t> r_m(nm > 0 ? npix * static_cast<size_t>(nm) : 1, 0);
        lerc_status c_d = lerc_decode(
            ptr, sz, nm, nm > 0 ? c_m.data() : nullptr, static_cast<int>(c_info[9]),
            static_cast<int>(c_info[3]), static_cast<int>(c_info[4]),
            static_cast<int>(c_info[5]), dt, c_data.data());
        lerc_status r_d = rs_lerc_decode(
            ptr, sz, nm, nm > 0 ? r_m.data() : nullptr, static_cast<int>(c_info[9]),
            static_cast<int>(c_info[3]), static_cast<int>(c_info[4]),
            static_cast<int>(c_info[5]), dt, r_data.data());
        if (c_d == kOk && r_d == kOk && c_info == r_info) {
          for (size_t k = 0; k < ntot * esz; ++k) {
            if (c_data[k] != r_data[k]) {
              ++st.camp_b_decoded_mismatch_when_both_ok;
              break;
            }
          }
        }
      }
    } else if (c_bi != kOk && r_bi != kOk) {
      ++st.camp_b_both_err;
    } else if (c_bi == kOk && r_bi != kOk) {
      ++st.camp_b_cpp_ok_rs_err;
      if (st.camp_b_cpp_ok_rs_err <= 10) {
        std::fprintf(stderr,
                     "[B cpp_ok_rs_err] iter=%d sz=%u r_bi=%u c_info=[v=%u dt=%u d=%u c=%u r=%u b=%u]\n",
                     iter, sz, r_bi, c_info[0], c_info[1], c_info[9], c_info[3], c_info[4], c_info[5]);
      }
    } else {
      ++st.camp_b_rs_ok_cpp_err;
      if (st.camp_b_rs_ok_cpp_err <= 10) {
        std::fprintf(stderr,
                     "[B rs_ok_cpp_err] iter=%d sz=%u c_bi=%u r_info=[v=%u dt=%u d=%u c=%u r=%u b=%u]\n",
                     iter, sz, c_bi, r_info[0], r_info[1], r_info[9], r_info[3], r_info[4], r_info[5]);
      }
    }
  }

  // =========================================================================
  // Campaign C: C ABI unaligned pointers, nulls, tiny buffers, overlap, 2GiB
  // =========================================================================
  for (int iter = 0; iter < n_c; ++iter) {
    ++st.camp_c_cases;
    int sub = iter % 5;
    if (sub == 0) {
      // Unaligned data pointers at +1, +3, +5, +7
      size_t off = static_cast<size_t>(1 + (rng.next_u32() % 7));
      std::vector<uint8_t> raw_in(64 * 8 + 16, 0);
      std::vector<uint8_t> raw_out(64 * 8 + 16, 0);
      for (size_t i = 0; i < 16; ++i) {
        double v = static_cast<double>(i) * 1.25 - 4.0;
        std::memcpy(raw_in.data() + off + i * 8, &v, 8);
      }
      unsigned int need = 0;
      lerc_status rs1 = rs_lerc_computeCompressedSize(
          raw_in.data() + off, 7, 1, 4, 4, 1, 0, nullptr, 0.0, &need);
      std::vector<uint8_t> blob(need + 16, 0);
      unsigned int wr = 0;
      lerc_status rs2 = rs_lerc_encode(
          raw_in.data() + off, 7, 1, 4, 4, 1, 0, nullptr, 0.0,
          blob.data(), static_cast<unsigned int>(blob.size()), &wr);
      lerc_status rs3 = rs_lerc_decode(
          blob.data(), wr, 0, nullptr, 1, 4, 4, 1, 7, raw_out.data() + off);
      if (rs1 == kOk && rs2 == kOk && rs3 == kOk &&
          std::memcmp(raw_in.data() + off, raw_out.data() + off, 16 * 8) == 0) {
        ++st.camp_c_unaligned_ok;
      } else {
        ++st.camp_c_unaligned_fail;
      }
    } else if (sub == 1) {
      // Null/negative dimensions/invalid nMasks/invalid dataType
      unsigned int dummy = 0;
      int badCols = (iter & 1) ? 0 : -4;
      unsigned int badDt = (iter % 3 == 0) ? 99 : 4;
      const void* pData = (iter % 4 == 0) ? nullptr : &dummy;
      lerc_status cs = lerc_computeCompressedSize(
          pData, badDt, 1, badCols, 4, 1, 0, nullptr, 0.0, &dummy);
      lerc_status rs = rs_lerc_computeCompressedSize(
          pData, badDt, 1, badCols, 4, 1, 0, nullptr, 0.0, &dummy);
      if (cs != kOk && rs != kOk) ++st.camp_c_bad_param_both_err;
      else ++st.camp_c_bad_param_mismatch;
    } else if (sub == 2) {
      // Undersized output buffer
      std::array<uint32_t, 16> px{};
      for (size_t i = 0; i < 16; ++i) px[i] = static_cast<uint32_t>(i * 100);
      std::array<uint8_t, 8> tiny{};
      unsigned int wr1 = 0, wr2 = 0;
      lerc_status cs = lerc_encode(px.data(), 5, 1, 4, 4, 1, 0, nullptr, 0.0,
                                   tiny.data(), static_cast<unsigned int>(tiny.size()), &wr1);
      lerc_status rs = rs_lerc_encode(px.data(), 5, 1, 4, 4, 1, 0, nullptr, 0.0,
                                      tiny.data(), static_cast<unsigned int>(tiny.size()), &wr2);
      if (cs != kOk && rs != kOk) ++st.camp_c_small_buf_both_err;
      else ++st.camp_c_small_buf_mismatch;
    } else if (sub == 3) {
      // Overlapping input/output buffer rejection in Rust `ensure_disjoint`
      std::vector<uint8_t> shared(512, 0);
      unsigned int wr = 0;
      lerc_status rs = rs_lerc_encode(
          shared.data(), 1, 1, 4, 4, 1, 0, nullptr, 0.0,
          shared.data() + 4, 256, &wr);
      if (rs != kOk) ++st.camp_c_overlap_rs_rejected;
      else ++st.camp_c_overlap_rs_accepted;
    } else {
      // 2 GiB / i32*i32 overflow boundary
      uint64_t dummy = 0;
      unsigned int need1 = 0, need2 = 0;
      lerc_status cs = lerc_computeCompressedSize(
          &dummy, 7, 1, 50000, 50000, 1, 0, nullptr, 0.0, &need1);
      lerc_status rs = rs_lerc_computeCompressedSize(
          &dummy, 7, 1, 50000, 50000, 1, 0, nullptr, 0.0, &need2);
      if (cs != kOk && rs != kOk) ++st.camp_c_overflow_both_err;
      else ++st.camp_c_overflow_mismatch;
    }
  }

  auto t_end = std::chrono::steady_clock::now();
  double elapsed_s = std::chrono::duration<double>(t_end - t_start).count();

  std::FILE* out = stdout;
  if (!json_out.empty()) {
    out = std::fopen(json_out.c_str(), "w");
    if (!out) {
      std::perror("fopen json_out");
      return 2;
    }
  }

  std::fprintf(
      out,
      "{\n"
      "  \"seed\": %llu,\n"
      "  \"wall_s\": %.3f,\n"
      "  \"total_cases\": %llu,\n"
      "  \"campaign_a_valid_roundtrip\": {\n"
      "    \"cases\": %llu,\n"
      "    \"encode_both_ok\": %llu,\n"
      "    \"encode_both_err\": %llu,\n"
      "    \"encode_status_mismatch\": %llu,\n"
      "    \"info_mismatch\": %llu,\n"
      "    \"data_range_mismatch\": %llu,\n"
      "    \"cross_decode_mismatches\": %llu,\n"
      "    \"tolerance_violations\": %llu,\n"
      "    \"decode_to_double_checked\": %llu,\n"
      "    \"decode_to_double_mismatches\": %llu,\n"
      "    \"float_neg_zero_diffs\": %llu\n"
      "  },\n"
      "  \"campaign_b_corrupt_blobs\": {\n"
      "    \"cases\": %llu,\n"
      "    \"both_ok\": %llu,\n"
      "    \"both_err\": %llu,\n"
      "    \"cpp_ok_rs_err\": %llu,\n"
      "    \"rs_ok_cpp_err\": %llu,\n"
      "    \"status_exact_match\": %llu,\n"
      "    \"decoded_mismatch_when_both_ok\": %llu\n"
      "  },\n"
      "  \"campaign_c_c_abi_edges\": {\n"
      "    \"cases\": %llu,\n"
      "    \"unaligned_ok\": %llu,\n"
      "    \"unaligned_fail\": %llu,\n"
      "    \"bad_param_both_err\": %llu,\n"
      "    \"bad_param_mismatch\": %llu,\n"
      "    \"small_buf_both_err\": %llu,\n"
      "    \"small_buf_mismatch\": %llu,\n"
      "    \"overlap_rs_rejected\": %llu,\n"
      "    \"overlap_rs_accepted\": %llu,\n"
      "    \"overflow_both_err\": %llu,\n"
      "    \"overflow_mismatch\": %llu\n"
      "  }\n"
      "}\n",
      static_cast<unsigned long long>(seed), elapsed_s,
      static_cast<unsigned long long>(st.camp_a_cases + st.camp_b_cases + st.camp_c_cases),
      static_cast<unsigned long long>(st.camp_a_cases),
      static_cast<unsigned long long>(st.camp_a_encode_both_ok),
      static_cast<unsigned long long>(st.camp_a_encode_both_err),
      static_cast<unsigned long long>(st.camp_a_encode_status_mismatch),
      static_cast<unsigned long long>(st.camp_a_info_mismatch),
      static_cast<unsigned long long>(st.camp_a_range_mismatch),
      static_cast<unsigned long long>(st.camp_a_cross_decode_mismatches),
      static_cast<unsigned long long>(st.camp_a_tol_violations),
      static_cast<unsigned long long>(st.camp_a_double_api_checked),
      static_cast<unsigned long long>(st.camp_a_double_api_mismatches),
      static_cast<unsigned long long>(st.camp_a_sign_zero_diffs),
      static_cast<unsigned long long>(st.camp_b_cases),
      static_cast<unsigned long long>(st.camp_b_both_ok),
      static_cast<unsigned long long>(st.camp_b_both_err),
      static_cast<unsigned long long>(st.camp_b_cpp_ok_rs_err),
      static_cast<unsigned long long>(st.camp_b_rs_ok_cpp_err),
      static_cast<unsigned long long>(st.camp_b_status_exact_match),
      static_cast<unsigned long long>(st.camp_b_decoded_mismatch_when_both_ok),
      static_cast<unsigned long long>(st.camp_c_cases),
      static_cast<unsigned long long>(st.camp_c_unaligned_ok),
      static_cast<unsigned long long>(st.camp_c_unaligned_fail),
      static_cast<unsigned long long>(st.camp_c_bad_param_both_err),
      static_cast<unsigned long long>(st.camp_c_bad_param_mismatch),
      static_cast<unsigned long long>(st.camp_c_small_buf_both_err),
      static_cast<unsigned long long>(st.camp_c_small_buf_mismatch),
      static_cast<unsigned long long>(st.camp_c_overlap_rs_rejected),
      static_cast<unsigned long long>(st.camp_c_overlap_rs_accepted),
      static_cast<unsigned long long>(st.camp_c_overflow_both_err),
      static_cast<unsigned long long>(st.camp_c_overflow_mismatch));

  if (!json_out.empty()) std::fclose(out);

  return 0;
}
