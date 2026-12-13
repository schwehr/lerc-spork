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

#include <array>
#include <cstdint>
#include <vector>

#include <gtest/gtest.h>
#include "Lerc_c_api.h"

namespace {

TEST(LercRsCApiSmokeTest, LinksAndExecutesAllTwelveExportedSymbols) {
  constexpr unsigned int kOk = 0;
  const std::array<float, 8> src = {1.5f,  2.5f,  3.5f,  4.5f,
                                    -1.0f, -2.0f, -3.0f, -4.0f};
  const std::array<unsigned char, 4> masks = {1, 1, 1, 0};

  // 1-2: lerc_computeCompressedSize + lerc_encode
  unsigned int need = 0;
  ASSERT_EQ(lerc_computeCompressedSize(src.data(), 6 /* dt_float */, 1, 2, 2, 2,
                                       1, masks.data(), 0.0, &need),
            kOk);
  ASSERT_GT(need, 0u);
  std::vector<unsigned char> blob(need);
  unsigned int written = 0;
  ASSERT_EQ(
      lerc_encode(src.data(), 6, 1, 2, 2, 2, 1, masks.data(), 0.0, blob.data(),
                  static_cast<unsigned int>(blob.size()), &written),
      kOk);
  ASSERT_EQ(written, need);

  // 3-4: lerc_computeCompressedSizeForVersion + lerc_encodeForVersion
  unsigned int need_v4 = 0;
  ASSERT_EQ(lerc_computeCompressedSizeForVersion(
                src.data(), 4, 6, 1, 2, 2, 2, 1, masks.data(), 0.01, &need_v4),
            kOk);
  std::vector<unsigned char> blob_v4(need_v4);
  unsigned int written_v4 = 0;
  ASSERT_EQ(lerc_encodeForVersion(src.data(), 4, 6, 1, 2, 2, 2, 1, masks.data(),
                                  0.01, blob_v4.data(),
                                  static_cast<unsigned int>(blob_v4.size()),
                                  &written_v4),
            kOk);
  ASSERT_EQ(written_v4, need_v4);

  // 5: lerc_getBlobInfo
  std::array<unsigned int, 11> info = {};
  std::array<double, 3> range = {};
  ASSERT_EQ(
      lerc_getBlobInfo(blob.data(), written, info.data(), range.data(), 11, 3),
      kOk);
  EXPECT_EQ(info[0], 6u);
  EXPECT_EQ(info[1], 6u);
  EXPECT_EQ(info[5], 2u);
  EXPECT_EQ(info[7], written);

  // 6: lerc_getDataRanges
  std::array<double, 2> mins = {};
  std::array<double, 2> maxs = {};
  ASSERT_EQ(
      lerc_getDataRanges(blob.data(), written, 1, 2, mins.data(), maxs.data()),
      kOk);
  EXPECT_DOUBLE_EQ(mins[0], 1.5);
  EXPECT_DOUBLE_EQ(maxs[1], -1.0);

  // 7-8: lerc_decode + lerc_decodeToDouble
  std::array<float, 8> dec = {};
  std::array<unsigned char, 4> dec_mask = {};
  ASSERT_EQ(lerc_decode(blob.data(), written, 1, dec_mask.data(), 1, 2, 2, 2, 6,
                        dec.data()),
            kOk);
  EXPECT_FLOAT_EQ(dec[0], 1.5f);
  EXPECT_EQ(dec_mask[3], 0);

  std::array<double, 8> dec_dbl = {};
  ASSERT_EQ(lerc_decodeToDouble(blob.data(), written, 1, dec_mask.data(), 1, 2,
                                2, 2, dec_dbl.data()),
            kOk);
  EXPECT_DOUBLE_EQ(dec_dbl[1], 2.5);

  // 9-12: 4D APIs
  const std::array<int32_t, 8> d4 = {-999, 10, 20, 30, 40, 50, 60, 70};
  const std::array<unsigned char, 1> uses_in = {1};
  const std::array<double, 1> nd_in = {-999.0};
  unsigned int need_4d = 0;
  ASSERT_EQ(lerc_computeCompressedSize_4D(d4.data(), 4 /* dt_int */, 2, 2, 2, 1,
                                          0, nullptr, 2.0, &need_4d,
                                          uses_in.data(), nd_in.data()),
            kOk);
  std::vector<unsigned char> blob_4d(need_4d);
  unsigned int written_4d = 0;
  ASSERT_EQ(
      lerc_encode_4D(d4.data(), 4, 2, 2, 2, 1, 0, nullptr, 2.0, blob_4d.data(),
                     static_cast<unsigned int>(blob_4d.size()), &written_4d,
                     uses_in.data(), nd_in.data()),
      kOk);

  std::array<int32_t, 8> dec_4d = {};
  std::array<unsigned char, 4> dec_mask_4d = {};
  std::array<unsigned char, 1> uses_out = {};
  std::array<double, 1> nd_out = {};
  ASSERT_EQ(
      lerc_decode_4D(blob_4d.data(), written_4d, 1, dec_mask_4d.data(), 2, 2, 2,
                     1, 4, dec_4d.data(), uses_out.data(), nd_out.data()),
      kOk);
  EXPECT_EQ(uses_out[0], 1);
  EXPECT_DOUBLE_EQ(nd_out[0], -999.0);
  EXPECT_EQ(dec_4d[0], -999);

  std::array<double, 8> dec_4d_dbl = {};
  ASSERT_EQ(lerc_decodeToDouble_4D(
                blob_4d.data(), written_4d, 1, dec_mask_4d.data(), 2, 2, 2, 1,
                dec_4d_dbl.data(), uses_out.data(), nd_out.data()),
            kOk);
  EXPECT_DOUBLE_EQ(dec_4d_dbl[0], -999.0);
}

}  // namespace
