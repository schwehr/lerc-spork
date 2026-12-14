// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Unit tests for the public C API
// (src/LercLib/Lerc_c_api_impl.cpp).
//
// See also:
//   https://github.com/Esri/lerc/blob/master/src/LercLib/include/Lerc_c_api.h
//   https://github.com/Esri/lerc/blob/master/src/LercLib/include/Lerc_types.h
//   https://github.com/Esri/lerc/blob/master/src/LercLib/Lerc_c_api_impl.cpp

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <ios>
#include <limits>
#include <optional>
#include <span>
#include <string_view>
#include <thread>
#include <type_traits>
#include <utility>
#include <vector>

#include "Lerc_c_api.h"
#include "Lerc_types.h"
#include "lerc_test_util.h"

namespace lerc {
namespace {

using ::LercNS::DataRangeArrOrder;
using ::LercNS::DataType;
using ::LercNS::ErrCode;
using ::LercNS::InfoArrOrder;

constexpr lerc_status kOk = static_cast<lerc_status>(ErrCode::Ok);
constexpr lerc_status kFailed = static_cast<lerc_status>(ErrCode::Failed);
constexpr lerc_status kWrongParam =
    static_cast<lerc_status>(ErrCode::WrongParam);
constexpr lerc_status kBufferTooSmall =
    static_cast<lerc_status>(ErrCode::BufferTooSmall);
constexpr lerc_status kNaN = static_cast<lerc_status>(ErrCode::NaN);
constexpr lerc_status kHasNoData = static_cast<lerc_status>(ErrCode::HasNoData);
constexpr lerc_status kDimensionsTooLarge =
    static_cast<lerc_status>(ErrCode::DimensionsTooLarge);

// Bump on upstream codec format upgrades.
constexpr unsigned int kCurrentCodecVersion = 6U;
constexpr std::size_t kInfoArrSize =
    static_cast<std::size_t>(InfoArrOrder::_last);
constexpr std::size_t kDataRangeArrSize =
    static_cast<std::size_t>(DataRangeArrOrder::_last);

constexpr std::size_t Idx(InfoArrOrder field) noexcept {
  return static_cast<std::size_t>(field);
}
constexpr std::size_t Idx(DataRangeArrOrder field) noexcept {
  return static_cast<std::size_t>(field);
}

static_assert(LERC_VERSION_MAJOR >= 4);
static_assert(LERC_COMPUTE_VERSION(4, 2, 0) == 40200);
static_assert(LERC_VERSION_NUMBER == LERC_COMPUTE_VERSION(LERC_VERSION_MAJOR,
                                                          LERC_VERSION_MINOR,
                                                          LERC_VERSION_PATCH));
static_assert(LERC_AT_LEAST_VERSION(4, 2, 0));
static_assert(LERC_AT_LEAST_VERSION(LERC_VERSION_MAJOR, LERC_VERSION_MINOR,
                                    LERC_VERSION_PATCH));
static_assert(!LERC_AT_LEAST_VERSION(LERC_VERSION_MAJOR, LERC_VERSION_MINOR,
                                     LERC_VERSION_PATCH + 1));
static_assert(kOk == 0U);
static_assert(kInfoArrSize == 11U);
static_assert(kDataRangeArrSize == 3U);

template <typename T>
constexpr unsigned int CApiDataType() {
  if constexpr (std::is_same_v<T, signed char>) {
    return static_cast<unsigned int>(DataType::dt_char);
  } else if constexpr (std::is_same_v<T, unsigned char>) {
    return static_cast<unsigned int>(DataType::dt_uchar);
  } else if constexpr (std::is_same_v<T, std::int16_t>) {
    return static_cast<unsigned int>(DataType::dt_short);
  } else if constexpr (std::is_same_v<T, std::uint16_t>) {
    return static_cast<unsigned int>(DataType::dt_ushort);
  } else if constexpr (std::is_same_v<T, int>) {
    return static_cast<unsigned int>(DataType::dt_int);
  } else if constexpr (std::is_same_v<T, unsigned int>) {
    return static_cast<unsigned int>(DataType::dt_uint);
  } else if constexpr (std::is_same_v<T, float>) {
    return static_cast<unsigned int>(DataType::dt_float);
  } else {
    static_assert(std::is_same_v<T, double>);
    return static_cast<unsigned int>(DataType::dt_double);
  }
}

// LERC2 v1/v2 headers omit both the 4-byte Fletcher-32 checksum and the
// 4-byte nDepth field, so blobSize sits at offset 26 rather than
// kLerc2BlobSizeOffset (34, which is for v4+ headers).
constexpr std::size_t kLerc2V1V2BlobSizeOffset = kLerc2BlobSizeOffset - 8U;
constexpr std::size_t kLerc2V5HeaderBytes = kLerc2V4HeaderBytes;
constexpr std::string_view kLerc2Magic = "Lerc2 ";
static_assert(kLerc2Magic.size() == 6U);

// Inline RLE mask serializer emitting a literal run + EOF sentinel (-32768)
// without depending on private LercLib::RLE headers.
[[nodiscard]] bool AppendRleMaskBytes(
    std::vector<unsigned char>& out, std::span<const unsigned char> mask_bits) {
  if (mask_bits.size() > 32767U) {
    return false;
  }
  if (!mask_bits.empty()) {
    const std::int16_t lit_cnt = static_cast<std::int16_t>(mask_bits.size());
    AppendPod(out, lit_cnt);
    out.insert(out.end(), mask_bits.begin(), mask_bits.end());
  }
  const std::int16_t eof_marker = -32768;
  AppendPod(out, eof_marker);
  return true;
}

// Inline LERC1 BitStuffer::read compatible serializer (matches BitStuffer.cpp
// MSB-first packing into little-endian uint32_t words and tail-byte shift).
// count_bytes == 0 selects 1B (<256) or 2B (<65536) automatically; passing 1,
// 2, or 4 forces the corresponding count header width.
[[nodiscard]] bool AppendLerc1BitStuffer(std::vector<unsigned char>& out,
                                         std::span<const unsigned int> values,
                                         int num_bits, int count_bytes = 0) {
  if (num_bits < 0 || num_bits >= 32) {
    return false;
  }
  const std::size_t num_elems = values.size();
  int width = count_bytes;
  if (width == 0) {
    width = (num_elems < 256U) ? 1 : (num_elems < 65536U ? 2 : 4);
  }
  unsigned char count_flag = kBitStufferOneByteCount;
  if (width == 2) {
    if (num_elems >= 65536U) {
      return false;
    }
    count_flag = kBitStufferTwoByteCount;
  } else if (width == 4) {
    if (num_elems > std::numeric_limits<std::uint32_t>::max()) {
      return false;
    }
    count_flag = kBitStufferFourByteCount;
  } else if (width != 1 || num_elems >= 256U) {
    return false;
  }

  out.push_back(static_cast<unsigned char>(static_cast<unsigned int>(num_bits) |
                                           count_flag));
  if (width == 1) {
    out.push_back(static_cast<unsigned char>(num_elems));
  } else if (width == 2) {
    AppendPod(out, static_cast<std::uint16_t>(num_elems));
  } else {
    AppendPod(out, static_cast<std::uint32_t>(num_elems));
  }
  if (num_bits == 0 || values.empty()) {
    return true;
  }

  const std::size_t num_uints =
      ((num_elems * static_cast<std::size_t>(num_bits)) + 31U) / 32U;
  std::vector<std::uint32_t> words(num_uints, 0U);
  std::size_t word_idx = 0;
  int bit_pos = 0;
  const std::uint32_t mask = (1U << num_bits) - 1U;
  for (const unsigned int v : values) {
    if (v > mask) {
      return false;
    }
    const std::uint32_t masked = v;
    if (32 - bit_pos >= num_bits) {
      words[word_idx] |= masked << (32 - bit_pos - num_bits);
      bit_pos += num_bits;
      if (bit_pos == 32) {
        bit_pos = 0;
        ++word_idx;
      }
    } else {
      const int hi_bits = 32 - bit_pos;
      const int lo_bits = num_bits - hi_bits;
      words[word_idx] |= masked >> lo_bits;
      ++word_idx;
      words[word_idx] |= masked << (32 - lo_bits);
      bit_pos = lo_bits;
    }
  }

  for (std::size_t i = 0; i + 1 < words.size(); ++i) {
    AppendPod(out, words[i]);
  }
  const int num_bits_tail =
      static_cast<int>((num_elems * static_cast<std::size_t>(num_bits)) & 31U);
  const int num_bytes_tail = (num_bits_tail + 7) >> 3;
  const int tail_not_needed = (num_bytes_tail > 0) ? (4 - num_bytes_tail) : 0;
  const int bytes_to_write = 4 - tail_not_needed;
  // BitStuffer::read copies bytes_to_write little-endian bytes and shifts the
  // reconstructed uint32_t left by 8 * tail_not_needed.
  const std::uint32_t shifted_last = words.back() >> (8 * tail_not_needed);
  for (int b = 0; b < bytes_to_write; ++b) {
    out.push_back(
        static_cast<unsigned char>((shifted_last >> (8 * b)) & 0xFFU));
  }
  return true;
}

void AppendLerc1FltOffset(std::vector<unsigned char>& out, float offset,
                          int num_bytes) {
  if (num_bytes == 1) {
    out.push_back(static_cast<unsigned char>(static_cast<int>(offset)));
  } else if (num_bytes == 2) {
    const std::int16_t s = static_cast<std::int16_t>(offset);
    AppendPod(out, s);
  } else {
    AppendPod(out, offset);
  }
}

// Builds a 2-band 4x4 LERC1 blob with 15 valid pixels (pixel (3,3) masked out)
// and Band 0 Z-tiles exercising all 4 LERC1 comprFlag modes (0: raw floats
// including negative fractional values, 1: offset+bit-stuffed clamped to
// maxVal, 2: const 0, 3: 1B const offset) plus Band 1 onlyZPart (> 51B
// header+Z) with comprFlag 2 and 3 (4B offset).
std::vector<unsigned char> BuildTwoBandMaskedLerc1Blob() {
  std::vector<unsigned char> blob;
  constexpr int kCntZType = 8;
  AppendLerc1Header(blob, /*version=*/11, kCntZType, /*height=*/4, /*width=*/4,
                    /*max_z_error=*/0.25);

  // Untiled RLE cnt part: 4x4 bitmask -> 2 bytes {0xFF, 0xFE} (pixel 15
  // invalid).
  const std::array<unsigned char, 2> mask_bytes = {0xFF, 0xFE};
  std::vector<unsigned char> rle_bytes;
  if (!AppendRleMaskBytes(rle_bytes, mask_bytes)) {
    return {};
  }
  AppendLerc1PartHeader(blob, /*tiles_v=*/0, /*tiles_h=*/0,
                        static_cast<int>(rle_bytes.size()), /*max_val=*/1.0F);
  blob.insert(blob.end(), rle_bytes.begin(), rle_bytes.end());

  // Band 0 Z part: 2x2 tiles -> 4 2x2 tiles, max_val = 50.0f.
  const std::size_t z0_nb_off = AppendLerc1PartHeader(
      blob, /*tiles_v=*/2, /*tiles_h=*/2, /*num_bytes=*/0, /*max_val=*/50.0F);
  const std::size_t z0_payload = blob.size();
  // Tile (0,0): comprFlag 0 (4 raw floats, including negative fractional
  // values -4.3f and -4.7f to test (T)floor(z + 0.5) negative rounding).
  blob.push_back(0);
  for (const float z : {10.2F, -4.3F, -4.7F, 20.7F}) {
    AppendPod(blob, z);
  }
  // Tile (0,1): comprFlag 2 (const 0).
  blob.push_back(2);
  // Tile (1,0): comprFlag 3 with bits67=2 -> 1B offset (25.0f).
  blob.push_back(static_cast<unsigned char>(3U | kBitStufferOneByteCount));
  AppendLerc1FltOffset(blob, 25.0F, 1);
  // Tile (1,1): pixel (3,3) is invalid -> 3 valid pixels. comprFlag 1 with
  // bits67=1 -> 2B offset (-5.0f) + bit-stuffed {2, 12, 300}; invScale = 0.5
  // -> {-4.0, 1.0, 145->clamped 50.0}. Requires 9 bits/elem -> 27 tail bits.
  blob.push_back(static_cast<unsigned char>(1U | kBitStufferTwoByteCount));
  AppendLerc1FltOffset(blob, -5.0F, 2);
  const std::array<unsigned int, 3> stuffed_vals = {2U, 12U, 300U};
  if (!AppendLerc1BitStuffer(blob, stuffed_vals, /*num_bits=*/9)) {
    return {};
  }
  PatchLerc1PartNumBytes(blob, z0_nb_off, z0_payload);

  // Band 1: 34B header + 16B Z part (> 51B triggers onlyZPart).
  AppendLerc1Header(blob, /*version=*/11, kCntZType, /*height=*/4, /*width=*/4,
                    /*max_z_error=*/0.25);
  const std::size_t z1_nb_off = AppendLerc1PartHeader(
      blob, /*tiles_v=*/2, /*tiles_h=*/2, /*num_bytes=*/0, /*max_val=*/10.25F);
  const std::size_t z1_payload = blob.size();
  blob.push_back(2);  // Tile (0,0): const 0.
  for (int t = 1; t < 4; ++t) {
    blob.push_back(3);  // bits67 = 0 -> 4B float offset.
    AppendLerc1FltOffset(blob, 7.25F + static_cast<float>(t), 4);
  }
  PatchLerc1PartNumBytes(blob, z1_nb_off, z1_payload);
  return blob;
}

// Builds a 1-band 4x4 all-valid LERC1 blob (untiled const cnt=1.0f, 1x1 Z
// tile).
std::vector<unsigned char> BuildUntiledAllValidLerc1Blob(int count_bytes = 1) {
  std::vector<unsigned char> blob;
  AppendLerc1Header(blob, /*version=*/11, /*type=*/8, /*height=*/4, /*width=*/4,
                    /*max_z_error=*/0.5);
  AppendLerc1PartHeader(blob, 0, 0, 0, /*max_val=*/1.0F);  // untiled valid cnt
  const std::size_t z_off = AppendLerc1PartHeader(blob, 1, 1, 0, 12.0F);
  const std::size_t z_start = blob.size();
  if (count_bytes == 4) {
    // 1x1 bit-stuffed Z tile using explicit 4B BitStuffer element count.
    blob.push_back(static_cast<unsigned char>(1U | kBitStufferOneByteCount));
    AppendLerc1FltOffset(blob, 10.0F, 1);
    const std::array<unsigned int, 16> deltas = {
        2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U, 2U};
    if (!AppendLerc1BitStuffer(blob, deltas, /*num_bits=*/2,
                               /*count_bytes=*/4)) {
      return {};
    }
  } else {
    blob.push_back(3);  // 4B const offset
    AppendLerc1FltOffset(blob, 12.0F, 4);
  }
  PatchLerc1PartNumBytes(blob, z_off, z_start);
  return blob;
}

// Builds a 4x4 all-valid LERC1 blob with 1x1 bit-stuffed 9-bit Z-tile so
// reads cross 32-bit word boundaries while m_bDecoderCanIgnoreMask == true.
std::vector<unsigned char> BuildUntiledAllValidStraddleLerc1Blob() {
  std::vector<unsigned char> blob;
  AppendLerc1Header(blob, /*version=*/11, /*type=*/8, /*height=*/4, /*width=*/4,
                    /*max_z_error=*/0.5);
  AppendLerc1PartHeader(blob, 0, 0, 0, /*max_val=*/1.0F);
  const std::size_t z_off = AppendLerc1PartHeader(blob, 1, 1, 0, 310.0F);
  const std::size_t z_start = blob.size();
  blob.push_back(static_cast<unsigned char>(1U | kBitStufferOneByteCount));
  AppendLerc1FltOffset(blob, 10.0F, 1);
  std::array<unsigned int, 16> vals{};
  for (int i = 0; i < 16; ++i) {
    vals[i] = static_cast<unsigned int>(i * 20);  // max 300 -> 9 bits
  }
  if (!AppendLerc1BitStuffer(blob, vals, /*num_bits=*/9)) {
    return {};
  }
  PatchLerc1PartNumBytes(blob, z_off, z_start);
  return blob;
}

// Builds a 16x17 (272-pixel) all-valid LERC1 blob with 8-bit stuffed Z-values
// to exercise BitStuffer::readUInt 2-byte count and bitPos == 32 word refill.
std::vector<unsigned char> BuildTwoByteCountLerc1Blob() {
  constexpr int kCols = 16;
  constexpr int kRows = 17;
  constexpr int kPix = kCols * kRows;
  std::vector<unsigned char> blob;
  AppendLerc1Header(blob, /*version=*/11, /*type=*/8, kRows, kCols,
                    /*max_z_error=*/0.5);
  AppendLerc1PartHeader(blob, 0, 0, 0, /*max_val=*/1.0F);
  const std::size_t z_off = AppendLerc1PartHeader(blob, 1, 1, 0, 260.0F);
  const std::size_t z_start = blob.size();
  blob.push_back(static_cast<unsigned char>(1U | kBitStufferOneByteCount));
  AppendLerc1FltOffset(blob, 5.0F, 1);
  std::vector<unsigned int> vals(kPix);
  for (int i = 0; i < kPix; ++i) {
    vals[i] = static_cast<unsigned int>(i % 256);
  }
  if (!AppendLerc1BitStuffer(blob, vals, /*num_bits=*/8, /*count_bytes=*/2)) {
    return {};
  }
  PatchLerc1PartNumBytes(blob, z_off, z_start);
  return blob;
}

std::vector<unsigned char> BuildTiledBitStuffedCntLerc1Blob() {
  std::vector<unsigned char> blob;
  AppendLerc1Header(blob, /*version=*/11, /*type=*/8, /*height=*/2, /*width=*/2,
                    /*max_z_error=*/0.5);
  const std::size_t cnt_off =
      AppendLerc1PartHeader(blob, 1, 1, 0, /*max_val=*/2.0F);
  const std::size_t cnt_start = blob.size();
  // comprFlag = 1 | kBitStufferOneByteCount -> 1B offset (0.0f) + 2-bit counts.
  blob.push_back(static_cast<unsigned char>(1U | kBitStufferOneByteCount));
  AppendLerc1FltOffset(blob, 0.0F, 1);
  // Pixel (0,0)=1, (0,1)=0 (invalid), (1,0)=2, (1,1)=1.
  const std::array<unsigned int, 4> cnt_vals = {1U, 0U, 2U, 1U};
  if (!AppendLerc1BitStuffer(blob, cnt_vals, /*num_bits=*/2)) {
    return {};
  }
  PatchLerc1PartNumBytes(blob, cnt_off, cnt_start);

  const std::size_t z_off =
      AppendLerc1PartHeader(blob, 1, 1, 0, /*max_val=*/9.0F);
  const std::size_t z_start = blob.size();
  blob.push_back(0);  // raw floats for the 3 valid pixels (cnt > 0)
  for (const float z : {4.5F, 7.0F, 9.0F}) {
    AppendPod(blob, z);
  }
  PatchLerc1PartNumBytes(blob, z_off, z_start);
  return blob;
}

// Builds a 4x4 LERC1 blob with 2x2 tiled cnt modes 0 (raw floats), 2 (const 0),
// 3 (const -1), and 4 (const 1).
std::vector<unsigned char> BuildTiledAllCntModesLerc1Blob() {
  std::vector<unsigned char> blob;
  AppendLerc1Header(blob, /*version=*/11, /*type=*/8, /*height=*/4, /*width=*/4,
                    /*max_z_error=*/0.5);
  const std::size_t cnt_off =
      AppendLerc1PartHeader(blob, 2, 2, 0, /*max_val=*/2.0F);
  const std::size_t cnt_start = blob.size();
  // Tile (0,0): comprFlag 0 (4 raw cnt floats: {1.0, 0.0, -1.0, 2.0}).
  blob.push_back(0);
  for (const float c : {1.0F, 0.0F, -1.0F, 2.0F}) {
    AppendPod(blob, c);
  }
  blob.push_back(2);  // Tile (0,1): const 0 (all invalid).
  blob.push_back(3);  // Tile (1,0): const -1 (all invalid).
  blob.push_back(4);  // Tile (1,1): const 1 (all valid).
  PatchLerc1PartNumBytes(blob, cnt_off, cnt_start);

  const std::size_t z_off =
      AppendLerc1PartHeader(blob, 2, 2, 0, /*max_val=*/30.0F);
  const std::size_t z_start = blob.size();
  blob.push_back(0);  // Tile (0,0): raw floats for 2 valid pixels.
  AppendPod(blob, 10.5F);
  AppendPod(blob, 20.5F);
  blob.push_back(
      2);  // Tile (0,1): empty valid set -> const 0 (avoids empty Z).
  blob.push_back(2);  // Tile (1,0): empty valid set -> const 0.
  blob.push_back(3);  // Tile (1,1): 4B const offset 30.0f.
  AppendLerc1FltOffset(blob, 30.0F, 4);
  PatchLerc1PartNumBytes(blob, z_off, z_start);
  return blob;
}

// Appends the 58-byte LERC2 v1 header (no checksum, no nDepth, no v6
// extensions).
void AppendLerc2V1Header(std::vector<unsigned char>& out, int rows, int cols,
                         int num_valid, int micro_block_size, int dt,
                         double max_z_err, double z_min, double z_max) {
  out.insert(out.end(), kLerc2Magic.begin(), kLerc2Magic.end());
  AppendPod(out, 1);                 // version = 1
  AppendPod(out, rows);              // nRows
  AppendPod(out, cols);              // nCols
  AppendPod(out, num_valid);         // numValidPixel
  AppendPod(out, micro_block_size);  // microBlockSize
  AppendPod(out, 0);                 // placeholder blobSize at offset 26
  AppendPod(out, dt);                // dataType
  AppendPod(out, max_z_err);         // maxZError
  AppendPod(out, z_min);             // zMin
  AppendPod(out, z_max);             // zMax
}

// Synthesizes a 4x4 DT_Byte LERC2 v1 tiled blob with maxZError=0.5 that omits
// the v2+ imageEncodeMode byte (because Lerc2::HeaderInfo::TryHuffmanInt
// requires version >= 2).
std::vector<unsigned char> BuildLerc2V1ByteNoModeFlagBlob(
    std::span<const unsigned char> data) {
  if (data.size() != 16U) {
    return {};
  }
  std::vector<unsigned char> blob;
  const auto [min_it, max_it] = std::minmax_element(data.begin(), data.end());
  AppendLerc2V1Header(blob, /*rows=*/4, /*cols=*/4, /*num_valid=*/16,
                      /*micro_block_size=*/8,
                      static_cast<int>(DataType::dt_uchar), /*max_z_err=*/0.5,
                      static_cast<double>(*min_it),
                      static_cast<double>(*max_it));
  AppendPod(blob, 0);  // numBytesMask = 0 (all valid)
  blob.push_back(0);   // readDataOneSweep = 0 (tiled; no imageEncodeMode byte!)
  blob.push_back(0);   // comprFlag = 0 (BEM_RawBinary, j0=0)
  blob.insert(blob.end(), data.begin(), data.end());
  WritePodAt(blob, kLerc2V1V2BlobSizeOffset, static_cast<int>(blob.size()));
  return blob;
}

// Synthesizes a 4x4 DT_Float LERC2 v1 one-sweep blob (readDataOneSweep = 1).
std::vector<unsigned char> BuildLerc2V1FloatOneSweepBlob(
    std::span<const float> data) {
  if (data.size() != 16U) {
    return {};
  }
  std::vector<unsigned char> blob;
  const auto [min_it, max_it] = std::minmax_element(data.begin(), data.end());
  AppendLerc2V1Header(blob, /*rows=*/4, /*cols=*/4, /*num_valid=*/16,
                      /*micro_block_size=*/8,
                      static_cast<int>(DataType::dt_float), /*max_z_err=*/0.0,
                      static_cast<double>(*min_it),
                      static_cast<double>(*max_it));
  AppendPod(blob, 0);  // numBytesMask = 0
  blob.push_back(1);   // readDataOneSweep = 1
  for (const float v : data) {
    AppendPod(blob, v);
  }
  WritePodAt(blob, kLerc2V1V2BlobSizeOffset, static_cast<int>(blob.size()));
  return blob;
}

// Synthesizes a pure byte-constructed masked 4x4 DT_Int LERC2 v1 blob
// (pixel (3,3) invalid, BEM_RawBinary), completely decoupled from the encoder.
std::vector<unsigned char> BuildLerc2V1IntMaskedRawBlob(
    std::span<const int> data) {
  if (data.size() != 16U) {
    return {};
  }
  std::vector<unsigned char> blob;
  const auto [min_it, max_it] =
      std::minmax_element(data.begin(), data.begin() + 15);
  AppendLerc2V1Header(blob, /*rows=*/4, /*cols=*/4, /*num_valid=*/15,
                      /*micro_block_size=*/8,
                      static_cast<int>(DataType::dt_int), /*max_z_err=*/0.5,
                      static_cast<double>(*min_it),
                      static_cast<double>(*max_it));
  // Emit two 1-byte literal runs (8B RLE total: 58+4+8+1+1 = 72B, 4-byte
  // aligned) so BEM_RawBinary avoids unaligned DT_Int read UB.
  // TODO: Also test unaligned BEM_RawBinary DT_Int decode once
  // Lerc2::ReadTile alignment UB is fixed.
  std::vector<unsigned char> rle;
  AppendPod(rle, static_cast<std::int16_t>(1));
  rle.push_back(0xFF);
  AppendPod(rle, static_cast<std::int16_t>(1));
  rle.push_back(0xFE);
  AppendPod(rle, static_cast<std::int16_t>(-32768));
  AppendPod(blob, static_cast<int>(rle.size()));
  blob.insert(blob.end(), rle.begin(), rle.end());
  blob.push_back(0);  // readDataOneSweep = 0
  blob.push_back(0);  // comprFlag = 0 (BEM_RawBinary, j0=0)
  for (int i = 0; i < 15; ++i) {
    AppendPod(blob, data[i]);
  }
  WritePodAt(blob, kLerc2V1V2BlobSizeOffset, static_cast<int>(blob.size()));
  return blob;
}

// Encodes using an exact-sized 0xA5-prefilled buffer for version != 2 so ASan
// detects any 1-byte tail overrun.
std::vector<unsigned char> EncodeExactForVersion(
    const void* data, int version, unsigned int dt, int depth, int cols,
    int rows, int bands, int n_masks, const unsigned char* valid_bytes,
    double max_z_err) {
  if (version == 2) {
    ADD_FAILURE() << "EncodeExactForVersion does not support version 2";
    return {};
  }
  unsigned int needed = 0;
  const lerc_status size_status = lerc_computeCompressedSizeForVersion(
      data, version, dt, depth, cols, rows, bands, n_masks, valid_bytes,
      max_z_err, &needed);
  if (size_status != kOk || needed == 0U) {
    ADD_FAILURE() << "lerc_computeCompressedSizeForVersion(version=" << version
                  << ") failed: status=" << size_status
                  << ", needed=" << needed;
    return {};
  }
  std::vector<unsigned char> blob(needed, 0xA5);
  unsigned int written = 0;
  const lerc_status enc_status = lerc_encodeForVersion(
      data, version, dt, depth, cols, rows, bands, n_masks, valid_bytes,
      max_z_err, blob.data(), needed, &written);
  if (enc_status != kOk || written != needed) {
    ADD_FAILURE() << "lerc_encodeForVersion(version=" << version
                  << ") failed: status=" << enc_status
                  << ", written=" << written << ", needed=" << needed;
    return {};
  }
  return blob;
}

// Encodes using the 4D API with an exact-sized 0xA5-prefilled buffer.
std::vector<unsigned char> Encode4DExact(
    const void* data, unsigned int dt, int depth, int cols, int rows, int bands,
    int n_masks, const unsigned char* valid_bytes, double max_z_err,
    const unsigned char* uses_no_data, const double* no_data_values) {
  unsigned int needed = 0;
  const lerc_status size_status = lerc_computeCompressedSize_4D(
      data, dt, depth, cols, rows, bands, n_masks, valid_bytes, max_z_err,
      &needed, uses_no_data, no_data_values);
  if (size_status != kOk || needed == 0U) {
    ADD_FAILURE() << "lerc_computeCompressedSize_4D failed: status="
                  << size_status << ", needed=" << needed;
    return {};
  }
  std::vector<unsigned char> blob(needed, 0xA5);
  unsigned int written = 0;
  const lerc_status enc_status = lerc_encode_4D(
      data, dt, depth, cols, rows, bands, n_masks, valid_bytes, max_z_err,
      blob.data(), needed, &written, uses_no_data, no_data_values);
  if (enc_status != kOk || written != needed) {
    ADD_FAILURE() << "lerc_encode_4D failed: status=" << enc_status
                  << ", written=" << written << ", needed=" << needed;
    return {};
  }
  return blob;
}

// Version-2-only helper providing 4-byte alignment and +4B headroom because
// BitStuffer2::BitStuff_Before_Lerc2v3 requires 4-byte alignment and clears
// full uint32_t words up to 3 bytes beyond ComputeCompressedSize.
// TODO: Switch version 2 tests to EncodeExactForVersion once v2
// BitStuff_Before_Lerc2v3 alignment UB and 1-3 byte tail overwrite on
// exact-size v2 buffers are fixed.
std::vector<unsigned char> EncodeVersion2WithHeadroom(
    const void* data, unsigned int dt, int depth, int cols, int rows, int bands,
    int n_masks, const unsigned char* valid_bytes, double max_z_err) {
  unsigned int needed = 0;
  const lerc_status size_status = lerc_computeCompressedSizeForVersion(
      data, /*version=*/2, dt, depth, cols, rows, bands, n_masks, valid_bytes,
      max_z_err, &needed);
  if (size_status != kOk || needed == 0U) {
    ADD_FAILURE() << "lerc_computeCompressedSizeForVersion(version=2) failed: "
                  << "status=" << size_status << ", needed=" << needed;
    return {};
  }
  const unsigned int out_buf_size = needed + 4U;
  std::vector<std::uint32_t> aligned_storage((out_buf_size + 3U) / 4U,
                                             0xA5A5A5A5U);
  unsigned char* out_ptr =
      reinterpret_cast<unsigned char*>(aligned_storage.data());
  unsigned int written = 0;
  const lerc_status enc_status = lerc_encodeForVersion(
      data, /*version=*/2, dt, depth, cols, rows, bands, n_masks, valid_bytes,
      max_z_err, out_ptr, out_buf_size, &written);
  if (enc_status != kOk || written != needed) {
    ADD_FAILURE() << "lerc_encodeForVersion(version=2) failed: status="
                  << enc_status << ", written=" << written
                  << ", needed=" << needed;
    return {};
  }
  for (unsigned int i = written; i < out_buf_size; ++i) {
    if (out_ptr[i] != 0U) {
      ADD_FAILURE() << "v2 tail byte at offset " << i << " was not zeroed: "
                    << static_cast<unsigned int>(out_ptr[i]);
      return {};
    }
  }
  return std::vector<unsigned char>(out_ptr, out_ptr + written);
}

// Returns the offset of writeDataOneSweep inside a single-band, non-empty,
// non-constant LERC2 blob, or std::nullopt if bounds are invalid. (For v4+,
// WriteMinMaxRanges always emits 2 * depth * sizeof(T) bytes even when
// depth == 1.)
template <typename T>
std::optional<std::size_t> Lerc2PayloadFlagOffset(
    std::span<const unsigned char> blob, int version, int depth) {
  if (version < 1 || version > 6 || depth <= 0) {
    return std::nullopt;
  }
  std::size_t hdr = kLerc2V6HeaderBytes;
  if (version <= 2) {
    hdr = kLerc2V2HeaderBytes;
  } else if (version == 3) {
    hdr = kLerc2V3HeaderBytes;
  } else if (version <= 5) {
    hdr = kLerc2V5HeaderBytes;
  }
  if (blob.size() < hdr + sizeof(int)) {
    return std::nullopt;
  }
  const int num_bytes_mask = ReadPod<int>(blob, hdr);
  if (num_bytes_mask < 0) {
    return std::nullopt;
  }
  const std::size_t mask_bytes = static_cast<std::size_t>(num_bytes_mask);
  const std::size_t after_mask_len = hdr + sizeof(int);
  if (mask_bytes > blob.size() - after_mask_len) {
    return std::nullopt;
  }
  std::size_t off = after_mask_len + mask_bytes;
  if (version >= 4) {
    const std::size_t min_max_bytes =
        2U * static_cast<std::size_t>(depth) * sizeof(T);
    if (min_max_bytes > blob.size() - off) {
      return std::nullopt;
    }
    off += min_max_bytes;
  }
  if (off >= blob.size()) {
    return std::nullopt;
  }
  return off;
}

struct FplWireModes {
  unsigned char predictor_code = 0;
  unsigned int huffman_mode_mask = 0;
};

// Inspects a single-band v6 FPL (IEM_DeltaDeltaHuffman) wire payload and
// records the predictor code (0..2) plus a bitmask of observed HuffmanFirstByte
// modes across all num_planes planes (bit 0=NORMAL, 1=RLE, 2=NO_ENCODING,
// 3=PACKBITS).
std::optional<FplWireModes> InspectFplWireModes(
    std::span<const unsigned char> blob, int depth, std::size_t num_planes,
    std::size_t elem_size) {
  if (depth <= 0 || (elem_size != 4U && elem_size != 8U)) {
    return std::nullopt;
  }
  // Lerc2PayloadFlagOffset depends only on sizeof(T) (4 or 8).
  const std::optional<std::size_t> flag_off =
      (elem_size == 4U)
          ? Lerc2PayloadFlagOffset<float>(blob, /*version=*/6, depth)
          : Lerc2PayloadFlagOffset<double>(blob, /*version=*/6, depth);
  if (!flag_off.has_value() || *flag_off + 3U > blob.size()) {
    return std::nullopt;
  }
  if (blob[*flag_off] != 0U || blob[*flag_off + 1U] != 3U) {
    return std::nullopt;
  }
  FplWireModes modes;
  modes.predictor_code = blob[*flag_off + 2U];
  if (modes.predictor_code > 2U) {
    return std::nullopt;
  }
  std::size_t pos = *flag_off + 3U;
  for (std::size_t p = 0; p < num_planes; ++p) {
    if (pos + 6U > blob.size()) {
      return std::nullopt;
    }
    const std::uint32_t comp_size = ReadPod<std::uint32_t>(blob, pos + 2U);
    pos += 6U;
    if (comp_size == 0U || comp_size > blob.size() - pos) {
      return std::nullopt;
    }
    const unsigned char first_byte = blob[pos];
    if (first_byte > 3U) {
      return std::nullopt;
    }
    modes.huffman_mode_mask |= (1U << first_byte);
    pos += comp_size;
  }
  if (pos != blob.size()) {
    return std::nullopt;
  }
  return modes;
}

// Returns the byte offset size used by Lerc2::GetDataTypeUsed for integer
// types (dt in 0..5).
std::optional<std::size_t> Lerc2ReducedIntOffsetBytes(int dt, int bits67,
                                                      bool diff_enc) {
  if (dt < 0 || dt > 5 || bits67 < 0 || bits67 > 3) {
    return std::nullopt;
  }
  const int base_dt = diff_enc ? 4 : dt;  // DT_Int == 4
  int reduced = -1;
  switch (base_dt) {
    case 2:  // DT_Short
    case 4:  // DT_Int
      reduced = base_dt - bits67;
      break;
    case 3:  // DT_UShort
    case 5:  // DT_UInt
      reduced = base_dt - (2 * bits67);
      break;
    default:  // DT_Char (0), DT_Byte (1)
      reduced = base_dt;
      break;
  }
  switch (reduced) {
    case 0:
    case 1:
      return 1U;
    case 2:
    case 3:
      return 2U;
    case 4:
    case 5:
      return 4U;
    default:
      return std::nullopt;
  }
}

// Parses a LERC2 integer tile at tile_offset and returns its comprFlag,
// optional BitStuffer2 numBitsByte (when mode == 1), and the byte offset of the
// next tile. Only supports simple bit-stuffing (doLut == false) for v3+
// payloads.
struct ParsedLerc2IntTile {
  unsigned char compr_flag = 0;
  std::optional<unsigned char> num_bits_byte;
  std::size_t next_offset = 0;
};

std::optional<ParsedLerc2IntTile> ParseLerc2SimpleIntTile(
    std::span<const unsigned char> blob, std::size_t tile_offset, int version,
    int dt) {
  if (tile_offset >= blob.size()) {
    return std::nullopt;
  }
  ParsedLerc2IntTile parsed;
  parsed.compr_flag = blob[tile_offset];
  const int bits67 = static_cast<int>(parsed.compr_flag >> 6);
  const unsigned int mode = parsed.compr_flag & 3U;
  const bool diff_enc = (version >= 5) && ((parsed.compr_flag & 4U) != 0U);
  if (mode == 2U) {
    parsed.next_offset = tile_offset + 1U;
    return parsed;
  }
  if (mode != 1U && mode != 3U) {
    return std::nullopt;
  }
  const std::optional<std::size_t> off_bytes =
      Lerc2ReducedIntOffsetBytes(dt, bits67, diff_enc);
  if (!off_bytes.has_value() || *off_bytes > blob.size() - (tile_offset + 1U)) {
    return std::nullopt;
  }
  std::size_t pos = tile_offset + 1U + *off_bytes;
  if (mode == 3U) {
    parsed.next_offset = pos;
    return parsed;
  }
  if (pos >= blob.size()) {
    return std::nullopt;
  }
  const unsigned char nb_byte = blob[pos++];
  parsed.num_bits_byte = nb_byte;
  if ((nb_byte & kBitStufferLutFlag) != 0U || version < 3) {
    return parsed;  // Callers inspecting LUT or v2 stop after reading nb_byte.
  }
  const int nb_bits67 = static_cast<int>(nb_byte >> 6);
  if (nb_bits67 == 3) {
    return std::nullopt;
  }
  const std::size_t count_bytes =
      (nb_bits67 == 0) ? 4U : static_cast<std::size_t>(3 - nb_bits67);
  if (count_bytes > blob.size() - pos) {
    return std::nullopt;
  }
  std::uint32_t num_elem = 0;
  if (count_bytes == 1U) {
    num_elem = blob[pos];
  } else if (count_bytes == 2U) {
    num_elem = ReadPod<std::uint16_t>(blob, pos);
  } else {
    num_elem = ReadPod<std::uint32_t>(blob, pos);
  }
  pos += count_bytes;
  const std::size_t num_bits = static_cast<std::size_t>(nb_byte & 31U);
  const std::size_t payload_bytes =
      ((static_cast<std::size_t>(num_elem) * num_bits) + 7U) >> 3;
  if (payload_bytes > blob.size() - pos) {
    return std::nullopt;
  }
  parsed.next_offset = pos + payload_bytes;
  return parsed;
}

template <typename T>
std::optional<FplWireModes> ExpectFplRoundTrip(std::span<const T> src,
                                               int depth, int cols, int rows) {
  using Bits = std::conditional_t<sizeof(T) == 4, std::uint32_t, std::uint64_t>;
  const unsigned int dt = CApiDataType<T>();
  unsigned int needed = 0;
  const lerc_status size_status = lerc_computeCompressedSize(
      src.data(), dt, depth, cols, rows, 1, 0, nullptr, 0.0, &needed);
  EXPECT_EQ(kOk, size_status);
  if (size_status != kOk || needed == 0U) {
    EXPECT_GT(needed, 0U);
    return std::nullopt;
  }
  std::vector<unsigned char> blob(needed, 0xA5);
  unsigned int written = 0;
  const lerc_status enc_status =
      lerc_encode(src.data(), dt, depth, cols, rows, 1, 0, nullptr, 0.0,
                  blob.data(), needed, &written);
  EXPECT_EQ(kOk, enc_status);
  EXPECT_EQ(needed, written);
  if (enc_status != kOk || written == 0U) {
    return std::nullopt;
  }
  std::array<double, kDataRangeArrSize> ranges{};
  const lerc_status info_status =
      lerc_getBlobInfo(blob.data(), written, nullptr, ranges.data(), 0,
                       static_cast<int>(kDataRangeArrSize));
  EXPECT_EQ(kOk, info_status);
  EXPECT_DOUBLE_EQ(0.0, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
  const std::optional<FplWireModes> modes =
      InspectFplWireModes(blob, depth, sizeof(T), sizeof(T));
  EXPECT_TRUE(modes.has_value()) << "Expected v6 FPL (IEM_DeltaDeltaHuffman)";

  const Bits sentinel_bits = sizeof(T) == 4
                                 ? static_cast<Bits>(0xA5A5A5A5U)
                                 : static_cast<Bits>(0xA5A5A5A5A5A5A5A5ULL);
  std::vector<T> dst(src.size(), std::bit_cast<T>(sentinel_bits));
  const lerc_status dec_status = lerc_decode(
      blob.data(), written, 0, nullptr, depth, cols, rows, 1, dt, dst.data());
  EXPECT_EQ(kOk, dec_status);
  for (std::size_t i = 0; i < src.size(); ++i) {
    const Bits expected_bits = std::bit_cast<Bits>(src[i]);
    const Bits actual_bits = std::bit_cast<Bits>(dst[i]);
    if (expected_bits != actual_bits) {
      ADD_FAILURE() << "FPL round-trip mismatch at index " << i
                    << ": expected 0x" << std::hex << expected_bits
                    << ", got 0x" << actual_bits << std::dec;
      break;
    }
  }
  return modes;
}

template <typename T>
void ExpectCApiRoundTripForType() {
  constexpr int kDepth = 2;
  constexpr int kCols = 6;
  constexpr int kRows = 5;
  constexpr int kBands = 2;
  const std::size_t n_pix = static_cast<std::size_t>(kCols) * kRows;
  std::vector<T> src(n_pix * kDepth * kBands);
  for (std::size_t b = 0; b < kBands; ++b) {
    for (std::size_t k = 0; k < n_pix; ++k) {
      for (int m = 0; m < kDepth; ++m) {
        const std::size_t idx = (((b * n_pix) + k) * kDepth) + m;
        if constexpr (std::is_signed_v<T>) {
          src[idx] = static_cast<T>(static_cast<int>(k) - 8 +
                                    (static_cast<int>(b) * 4) + (m * 3));
        } else {
          src[idx] = static_cast<T>(k + (b * 5) +
                                    (static_cast<std::size_t>(m) * 2) + 1);
        }
      }
    }
  }

  // Band 0 masks pixel 0 (valid k in [1..29]); band 1 masks pixel 3 (valid k in
  // [0..2, 4..29]).
  std::vector<unsigned char> valid_bytes(n_pix * kBands, 1);
  valid_bytes[0] = 0;
  valid_bytes[n_pix + 3] = 0;

  const unsigned int dt = CApiDataType<T>();
  unsigned int num_bytes = 0;
  ASSERT_EQ(kOk, lerc_computeCompressedSize(
                     src.data(), dt, kDepth, kCols, kRows, kBands, kBands,
                     valid_bytes.data(), /*maxZErr=*/0.0, &num_bytes));
  ASSERT_GT(num_bytes, 0U);

  std::vector<unsigned char> blob(num_bytes, 0);
  unsigned int n_written = 0;
  ASSERT_EQ(kOk, lerc_encode(src.data(), dt, kDepth, kCols, kRows, kBands,
                             kBands, valid_bytes.data(), 0.0, blob.data(),
                             num_bytes, &n_written));
  EXPECT_EQ(num_bytes, n_written);

  std::array<unsigned int, kInfoArrSize> info{};
  info.fill(0xCAFEBABEU);
  std::array<double, kDataRangeArrSize> ranges{};
  ranges.fill(777.0);
  ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), n_written, info.data(),
                                  ranges.data(), static_cast<int>(info.size()),
                                  static_cast<int>(ranges.size())));
  EXPECT_EQ(kCurrentCodecVersion, info[Idx(InfoArrOrder::version)]);
  EXPECT_EQ(dt, info[Idx(InfoArrOrder::dataType)]);
  EXPECT_EQ(static_cast<unsigned int>(kDepth), info[Idx(InfoArrOrder::nDim)]);
  EXPECT_EQ(static_cast<unsigned int>(kDepth), info[Idx(InfoArrOrder::nDepth)]);
  EXPECT_EQ(static_cast<unsigned int>(kCols), info[Idx(InfoArrOrder::nCols)]);
  EXPECT_EQ(static_cast<unsigned int>(kRows), info[Idx(InfoArrOrder::nRows)]);
  EXPECT_EQ(static_cast<unsigned int>(kBands), info[Idx(InfoArrOrder::nBands)]);
  EXPECT_EQ(static_cast<unsigned int>(n_pix - 1),
            info[Idx(InfoArrOrder::nValidPixels)]);
  EXPECT_EQ(n_written, info[Idx(InfoArrOrder::blobSize)]);
  EXPECT_EQ(static_cast<unsigned int>(kBands), info[Idx(InfoArrOrder::nMasks)]);
  EXPECT_EQ(0U, info[Idx(InfoArrOrder::nUsesNoDataValue)]);

  const double expected_global_min = std::is_signed_v<T> ? -7.0 : 2.0;
  const double expected_global_max = std::is_signed_v<T> ? 28.0 : 37.0;
  EXPECT_DOUBLE_EQ(expected_global_min, ranges[Idx(DataRangeArrOrder::zMin)]);
  EXPECT_DOUBLE_EQ(expected_global_max, ranges[Idx(DataRangeArrOrder::zMax)]);
  // Integer types and all-integer float/double rasters map maxZErr == 0.0 to
  // 0.5 (integer lossless quantization) in Lerc::FilterNoDataAndNaN / Lerc2.
  EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);

  std::array<double, kDepth * kBands> mins{};
  mins.fill(777.0);
  std::array<double, kDepth * kBands> maxs{};
  maxs.fill(777.0);
  ASSERT_EQ(kOk, lerc_getDataRanges(blob.data(), n_written, kDepth, kBands,
                                    mins.data(), maxs.data()));
  for (int b = 0; b < kBands; ++b) {
    for (int m = 0; m < kDepth; ++m) {
      const std::size_t idx = static_cast<std::size_t>((b * kDepth) + m);
      if constexpr (std::is_signed_v<T>) {
        EXPECT_DOUBLE_EQ(b == 0 ? (-7.0 + (3.0 * m)) : (-4.0 + (3.0 * m)),
                         mins[idx]);
        EXPECT_DOUBLE_EQ(21.0 + (4.0 * b) + (3.0 * m), maxs[idx]);
      } else {
        EXPECT_DOUBLE_EQ(b == 0 ? (2.0 + (2.0 * m)) : (6.0 + (2.0 * m)),
                         mins[idx]);
        EXPECT_DOUBLE_EQ(30.0 + (5.0 * b) + (2.0 * m), maxs[idx]);
      }
    }
  }

  auto verify_valid_pixels = [&](const auto& decoded, auto check_eq) {
    for (std::size_t b = 0; b < kBands; ++b) {
      for (std::size_t k = 0; k < n_pix; ++k) {
        if (valid_bytes[(b * n_pix) + k] != 0) {
          for (int m = 0; m < kDepth; ++m) {
            const std::size_t idx = (((b * n_pix) + k) * kDepth) + m;
            check_eq(src[idx], decoded[idx]);
          }
        }
      }
    }
  };

  // Typed decode with sentinel-prefilled output buffer.
  // MSan safety for lossless float/double depends on upstream EncodeHuffman's
  // heuristic and stream termination for this test data.
  std::vector<T> dst(src.size(), static_cast<T>(55));
  std::vector<unsigned char> out_masks(valid_bytes.size(), 0xAA);
  ASSERT_EQ(kOk, lerc_decode(blob.data(), n_written, kBands, out_masks.data(),
                             kDepth, kCols, kRows, kBands, dt, dst.data()));
  EXPECT_EQ(valid_bytes, out_masks);
  verify_valid_pixels(dst, [](const T& expected, const T& actual) {
    EXPECT_EQ(expected, actual);
  });

  // decodeToDouble exercises both in-place offset conversion (T != double)
  // and direct double decoding (T == double).
  std::vector<double> dbl_dst(src.size(), -9999.0);
  std::vector<unsigned char> dbl_masks(valid_bytes.size(), 0x55);
  ASSERT_EQ(
      kOk, lerc_decodeToDouble(blob.data(), n_written, kBands, dbl_masks.data(),
                               kDepth, kCols, kRows, kBands, dbl_dst.data()));
  EXPECT_EQ(valid_bytes, dbl_masks);
  verify_valid_pixels(dbl_dst, [](const T& expected, double actual) {
    EXPECT_DOUBLE_EQ(static_cast<double>(expected), actual);
  });
}

TEST(LercCApiImplTest, RoundTripsAllEightTypesAndVersionedEncode) {
  ExpectCApiRoundTripForType<signed char>();
  ExpectCApiRoundTripForType<unsigned char>();
  ExpectCApiRoundTripForType<std::int16_t>();
  ExpectCApiRoundTripForType<std::uint16_t>();
  ExpectCApiRoundTripForType<int>();
  ExpectCApiRoundTripForType<unsigned int>();
  ExpectCApiRoundTripForType<float>();
  ExpectCApiRoundTripForType<double>();

  // Explicit codec versions 3..6 via ForVersion entry points.
  std::vector<int> src(24);
  for (int i = 0; i < 24; ++i) {
    src[i] = (i * 2) - 5;
  }
  const unsigned int dt_int = CApiDataType<int>();
  for (const int ver : {3, 4, 5, 6}) {
    unsigned int needed = 0;
    ASSERT_EQ(kOk, lerc_computeCompressedSizeForVersion(src.data(), ver, dt_int,
                                                        1, 6, 4, 1, 0, nullptr,
                                                        0.5, &needed));
    std::vector<unsigned char> blob(needed, 0);
    unsigned int written = 0;
    ASSERT_EQ(kOk, lerc_encodeForVersion(src.data(), ver, dt_int, 1, 6, 4, 1, 0,
                                         nullptr, 0.5, blob.data(), needed,
                                         &written));
    EXPECT_EQ(needed, written);

    std::array<unsigned int, kInfoArrSize> info{};
    ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), written, info.data(), nullptr,
                                    static_cast<int>(info.size()), 0));
    EXPECT_EQ(static_cast<unsigned int>(ver), info[Idx(InfoArrOrder::version)]);

    std::vector<int> dst(24, -1);
    ASSERT_EQ(kOk, lerc_decode(blob.data(), written, 0, nullptr, 1, 6, 4, 1,
                               dt_int, dst.data()));
    EXPECT_EQ(src, dst);
  }
}

TEST(LercCApiImplTest, BlobInfoPartialOversizedArraysAnd4DNoDataApi) {
  // 2-band, nDepth=2 int image where Band 0 has no noData and Band 1 has a
  // mixed valid/noData pixel -> bUsesNoData triggers zMin/zMax = -1 reset.
  constexpr int kDepth = 2;
  constexpr int kCols = 4;
  constexpr int kRows = 4;
  constexpr int kBands = 2;
  std::vector<int> src(
      static_cast<std::size_t>(kBands) * kRows * kCols * kDepth, 100);
  src[5] = 200;
  // Band 1 pixel 0: mixed (-9999, 100).
  src[(kRows * kCols * kDepth) + 0] = -9999;
  src[(kRows * kCols * kDepth) + 3] = 250;

  const std::array<unsigned char, kBands> use_nd = {0, 1};
  const std::array<double, kBands> nd_vals = {0.0, -9999.0};
  const unsigned int dt_int = CApiDataType<int>();

  unsigned int needed = 0;
  ASSERT_EQ(kOk, lerc_computeCompressedSize_4D(
                     src.data(), dt_int, kDepth, kCols, kRows, kBands, 0,
                     nullptr, 2.0, &needed, use_nd.data(), nd_vals.data()));
  std::vector<unsigned char> blob(needed, 0);
  unsigned int written = 0;
  ASSERT_EQ(kOk, lerc_encode_4D(src.data(), dt_int, kDepth, kCols, kRows,
                                kBands, 0, nullptr, 2.0, blob.data(), needed,
                                &written, use_nd.data(), nd_vals.data()));
  EXPECT_EQ(needed, written);

  // Check lerc_getBlobInfo resets dataRangeArray[zMin/zMax] to -1 when
  // nDepth > 1 && nUsesNoDataValue > 0, and supports dataRangeArray-only,
  // partial sizes, and oversized sentinel arrays without overwriting past size.
  {
    std::array<double, 6> ranges{};
    ranges.fill(777.0);
    ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), written, nullptr,
                                    ranges.data(), 0, 3));
    EXPECT_DOUBLE_EQ(-1.0, ranges[Idx(DataRangeArrOrder::zMin)]);
    EXPECT_DOUBLE_EQ(-1.0, ranges[Idx(DataRangeArrOrder::zMax)]);
    EXPECT_DOUBLE_EQ(2.0, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
    EXPECT_DOUBLE_EQ(777.0, ranges[3]);
    EXPECT_DOUBLE_EQ(777.0, ranges[5]);
  }
  {
    std::array<unsigned int, 16> info{};
    info.fill(0xCAFEBABEU);
    std::array<double, 2> small_ranges{};
    small_ranges.fill(777.0);
    ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), written, info.data(),
                                    small_ranges.data(), 3, 2));
    EXPECT_EQ(kCurrentCodecVersion, info[Idx(InfoArrOrder::version)]);
    EXPECT_EQ(dt_int, info[Idx(InfoArrOrder::dataType)]);
    EXPECT_EQ(2U, info[Idx(InfoArrOrder::nDim)]);
    EXPECT_EQ(0xCAFEBABEU, info[3]);
    EXPECT_EQ(0xCAFEBABEU, info[15]);
    EXPECT_DOUBLE_EQ(-1.0, small_ranges[0]);
    EXPECT_DOUBLE_EQ(-1.0, small_ranges[1]);

    // Populate full infoArray via exact kInfoArrSize call.
    ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), written, info.data(), nullptr,
                                    static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(2U, info[Idx(InfoArrOrder::nUsesNoDataValue)]);
    EXPECT_EQ(0xCAFEBABEU, info[kInfoArrSize]);

    // infoArraySize=0 with non-null infoArray leaves info unchanged while
    // dataRangeArraySize=1 returns only zMin.
    const auto info_snapshot = info;
    std::array<double, 2> one_range = {99.0, 88.0};
    ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), written, info.data(),
                                    one_range.data(), 0, 1));
    EXPECT_EQ(info_snapshot, info);
    EXPECT_DOUBLE_EQ(-1.0, one_range[0]);
    EXPECT_DOUBLE_EQ(88.0, one_range[1]);
  }

  // Non-4D getDataRanges / decode / decodeToDouble reject 4D mixed noData
  // with ErrCode::HasNoData, while _4D variants succeed and restore noData.
  std::array<double, static_cast<std::size_t>(kDepth) * kBands> mins{};
  std::array<double, static_cast<std::size_t>(kDepth) * kBands> maxs{};
  EXPECT_EQ(kHasNoData, lerc_getDataRanges(blob.data(), written, kDepth, kBands,
                                           mins.data(), maxs.data()));
  std::vector<int> dst_i(src.size(), 0);
  EXPECT_EQ(kHasNoData,
            lerc_decode(blob.data(), written, 0, nullptr, kDepth, kCols, kRows,
                        kBands, dt_int, dst_i.data()));
  std::vector<double> dst_d(src.size(), 0.0);
  EXPECT_EQ(kHasNoData,
            lerc_decodeToDouble(blob.data(), written, 0, nullptr, kDepth, kCols,
                                kRows, kBands, dst_d.data()));

  std::array<unsigned char, kBands> dec_uses_nd{};
  std::array<double, kBands> dec_nd_vals{};
  ASSERT_EQ(kOk, lerc_decode_4D(blob.data(), written, 0, nullptr, kDepth, kCols,
                                kRows, kBands, dt_int, dst_i.data(),
                                dec_uses_nd.data(), dec_nd_vals.data()));
  EXPECT_EQ(0, dec_uses_nd[0]);
  EXPECT_EQ(1, dec_uses_nd[1]);
  EXPECT_DOUBLE_EQ(-9999.0, dec_nd_vals[1]);
  EXPECT_EQ(-9999, dst_i[(kRows * kCols * kDepth) + 0]);

  dec_uses_nd.fill(9);
  dec_nd_vals.fill(123.0);
  ASSERT_EQ(kOk,
            lerc_decodeToDouble_4D(blob.data(), written, 0, nullptr, kDepth,
                                   kCols, kRows, kBands, dst_d.data(),
                                   dec_uses_nd.data(), dec_nd_vals.data()));
  EXPECT_EQ(0, dec_uses_nd[0]);
  EXPECT_EQ(1, dec_uses_nd[1]);
  EXPECT_DOUBLE_EQ(-9999.0, dec_nd_vals[1]);
  EXPECT_DOUBLE_EQ(-9999.0, dst_d[(kRows * kCols * kDepth) + 0]);
}

TEST(LercCApiImplTest, RejectsInvalidParametersSmallBuffersAndCorruptBlobs) {
  std::vector<int> src(16, 5);
  src[1] = 12;
  std::vector<double> dbl_src(16, 2.5);
  dbl_src[2] = 9.5;
  std::array<unsigned char, 16> mask{};
  mask.fill(1);
  unsigned int num_bytes = 999;
  unsigned int written = 999;
  std::vector<unsigned char> out_buf(256);

  // lerc_computeCompressedSize[_ForVersion / _4D] WrongParam guards.
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(src.data(), 4, 1, 4, 4, 1, 0, nullptr,
                                       0.5, nullptr));  // blobSize out invalid
  EXPECT_EQ(kWrongParam, lerc_computeCompressedSizeForVersion(
                             nullptr, -1, 4, 1, 4, 4, 1, 0, nullptr, 0.5,
                             &num_bytes));  // pData null
  EXPECT_EQ(0U, num_bytes);
  EXPECT_EQ(kWrongParam, lerc_computeCompressedSizeForVersion(
                             src.data(), -1, 8, 1, 4, 4, 1, 0, nullptr, 0.5,
                             &num_bytes));  // dataType=8 invalid
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSizeForVersion(
                src.data(), -1, 4, 1, 4, 4, 2, 1, nullptr, 0.5,
                &num_bytes));  // validBytes null with nMasks=1 invalid
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSizeForVersion(
                src.data(), -1, 4, 1, 4, 4, 3, 2, mask.data(), 0.5,
                &num_bytes));  // nMasks=2 != {0,1,nBands=3} invalid
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize_4D(src.data(), 4, 1, 4, 4, 1, 0, nullptr,
                                          0.5, nullptr, nullptr,
                                          nullptr));  // blobSize out null
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize_4D(src.data(), 99, 1, 4, 4, 1, 0,
                                          nullptr, 0.5, &num_bytes, nullptr,
                                          nullptr));  // dataType=99 invalid
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize_4D(
                src.data(), 4, 1, 4, 4, 2, 1, nullptr, 0.5, &num_bytes, nullptr,
                nullptr));  // validBytes null with nMasks=1 invalid

  // lerc_encode[_ForVersion / _4D] WrongParam & BufferTooSmall guards.
  EXPECT_EQ(kWrongParam,
            lerc_encodeForVersion(src.data(), -1, 4, 1, 4, 4, 1, 0, nullptr,
                                  0.5, out_buf.data(), 256,
                                  nullptr));  // nBytesWritten out null invalid
  EXPECT_EQ(kWrongParam,
            lerc_encodeForVersion(src.data(), -1, 4, 1, 4, 4, 1, 0, nullptr,
                                  0.5, nullptr, 256,
                                  &written));  // pOutBuffer null invalid
  EXPECT_EQ(0U, written);
  EXPECT_EQ(kWrongParam,
            lerc_encodeForVersion(src.data(), -1, 4, 1, 4, 4, 2, 1, nullptr,
                                  0.5, out_buf.data(), 256,
                                  &written));  // validBytes null invalid
  EXPECT_EQ(kWrongParam,
            lerc_encode_4D(src.data(), 4, 1, 4, 4, 1, 0, nullptr, 0.5,
                           out_buf.data(), 256, nullptr, nullptr,
                           nullptr));  // nBytesWritten out null invalid
  EXPECT_EQ(kWrongParam,
            lerc_encode_4D(src.data(), 8, 1, 4, 4, 1, 0, nullptr, 0.5,
                           out_buf.data(), 256, &written, nullptr,
                           nullptr));  // dataType=8 invalid
  EXPECT_EQ(kWrongParam,
            lerc_encode_4D(src.data(), 4, 1, 4, 4, 2, 1, nullptr, 0.5,
                           out_buf.data(), 256, &written, nullptr,
                           nullptr));  // validBytes null invalid
  EXPECT_EQ(
      kBufferTooSmall,
      lerc_encode(src.data(), 4, 1, 4, 4, 1, 0, nullptr, 0.5, out_buf.data(), 4,
                  &written));  // outBufferSize=4 too small

  // Build valid int and double blobs to test decode / info / range failures.
  ASSERT_EQ(kOk, lerc_computeCompressedSize(src.data(), 4, 1, 4, 4, 1, 0,
                                            nullptr, 0.5, &num_bytes));
  std::vector<unsigned char> int_blob(num_bytes);
  ASSERT_EQ(kOk, lerc_encode(src.data(), 4, 1, 4, 4, 1, 0, nullptr, 0.5,
                             int_blob.data(), num_bytes, &written));
  ASSERT_EQ(
      kOk, lerc_computeCompressedSize(dbl_src.data(), CApiDataType<double>(), 1,
                                      4, 4, 1, 0, nullptr, 0.0, &num_bytes));
  std::vector<unsigned char> dbl_blob(num_bytes);
  ASSERT_EQ(kOk,
            lerc_encode(dbl_src.data(), CApiDataType<double>(), 1, 4, 4, 1, 0,
                        nullptr, 0.0, dbl_blob.data(), num_bytes, &written));

  // lerc_getBlobInfo & lerc_getDataRanges guards.
  std::array<unsigned int, kInfoArrSize> info{};
  std::array<double, kDataRangeArrSize> ranges{};
  constexpr int kInfoSize = static_cast<int>(kInfoArrSize);
  constexpr int kRangeSize = static_cast<int>(kDataRangeArrSize);
  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(nullptr, 10, info.data(), ranges.data(), kInfoSize,
                             kRangeSize));  // pLercBlob null invalid
  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(int_blob.data(), 0, info.data(), ranges.data(),
                             kInfoSize, kRangeSize));  // blobSize=0 invalid
  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(int_blob.data(), 10, nullptr, nullptr, kInfoSize,
                             kRangeSize));  // both outputs null invalid
  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(int_blob.data(), 10, info.data(), ranges.data(), 0,
                             0));  // both output sizes 0 invalid
  const std::array<unsigned char, 16> junk = {1, 2, 3, 4};
  EXPECT_EQ(kFailed, lerc_getBlobInfo(junk.data(), 16, info.data(),
                                      ranges.data(), kInfoSize, kRangeSize));

  std::array<double, 2> mins{};
  std::array<double, 2> maxs{};
  EXPECT_EQ(kWrongParam,
            lerc_getDataRanges(nullptr, 10, 1, 1, mins.data(),
                               maxs.data()));  // pLercBlob null invalid
  EXPECT_EQ(kWrongParam,
            lerc_getDataRanges(int_blob.data(), 10, 0, 1, mins.data(),
                               maxs.data()));  // nDepth=0 invalid
  EXPECT_EQ(kFailed, lerc_getDataRanges(junk.data(), 16, 1, 1, mins.data(),
                                        maxs.data()));

  // lerc_decode_4D & lerc_decodeToDouble_4D WrongParam and Failed guards.
  std::vector<int> dst_i(16, 0);
  std::vector<double> dst_d(20, 0.0);  // sized for max requested 5x4 dims
  EXPECT_EQ(kWrongParam,
            lerc_decode_4D(nullptr, 10, 0, nullptr, 1, 4, 4, 1, 4, dst_i.data(),
                           nullptr, nullptr));  // pLercBlob null invalid
  EXPECT_EQ(kWrongParam,
            lerc_decode_4D(int_blob.data(),
                           static_cast<unsigned int>(int_blob.size()), 0,
                           nullptr, 1, 4, 4, 1, 8, dst_i.data(), nullptr,
                           nullptr));  // dataType=8 invalid
  EXPECT_EQ(kWrongParam,
            lerc_decode_4D(int_blob.data(),
                           static_cast<unsigned int>(int_blob.size()), 1,
                           nullptr, 1, 4, 4, 1, 4, dst_i.data(), nullptr,
                           nullptr));  // validBytes null with nMasks=1 invalid

  EXPECT_EQ(kWrongParam,
            lerc_decodeToDouble_4D(nullptr, 10, 0, nullptr, 1, 4, 4, 1,
                                   dst_d.data(), nullptr,
                                   nullptr));  // pLercBlob null invalid
  EXPECT_EQ(kWrongParam,
            lerc_decodeToDouble_4D(
                int_blob.data(), static_cast<unsigned int>(int_blob.size()), 1,
                nullptr, 1, 4, 4, 1, dst_d.data(), nullptr,
                nullptr));  // validBytes null with nMasks=1 invalid
  EXPECT_EQ(kFailed, lerc_decodeToDouble_4D(junk.data(), 16, 0, nullptr, 1, 4,
                                            4, 1, dst_d.data(), nullptr,
                                            nullptr));  // corrupt header
  // Wrong expected dimensions vs header fails in lerc_decodeToDouble_4D.
  EXPECT_EQ(kFailed,
            lerc_decodeToDouble_4D(
                int_blob.data(), static_cast<unsigned int>(int_blob.size()), 0,
                nullptr, 1, 5, 4, 1, dst_d.data(), nullptr, nullptr));

  // Valid header + corrupted payload checksum triggers Decode failure on both
  // dt == DT_Double and dt != DT_Double paths.
  // MSan safety on dbl_blob decode depends on upstream EncodeHuffman's
  // heuristic for this data.
  auto bad_dbl = dbl_blob;
  ASSERT_FALSE(bad_dbl.empty());
  bad_dbl.back() ^= 0xFF;
  EXPECT_EQ(kFailed,
            lerc_decodeToDouble_4D(
                bad_dbl.data(), static_cast<unsigned int>(bad_dbl.size()), 0,
                nullptr, 1, 4, 4, 1, dst_d.data(), nullptr, nullptr));

  auto bad_int = int_blob;
  ASSERT_FALSE(bad_int.empty());
  bad_int.back() ^= 0xFF;
  EXPECT_EQ(kFailed,
            lerc_decodeToDouble_4D(
                bad_int.data(), static_cast<unsigned int>(bad_int.size()), 0,
                nullptr, 1, 4, 4, 1, dst_d.data(), nullptr, nullptr));
}

TEST(LercCApiImplTest, DecodesInlineLerc1Blobs) {
  // 1. 2-band masked 4x4 LERC1 blob (pixel (3,3) invalid) with all 4 Z modes.
  const std::vector<unsigned char> blob = BuildTwoBandMaskedLerc1Blob();
  ASSERT_FALSE(blob.empty());
  const unsigned int blob_size = static_cast<unsigned int>(blob.size());

  std::array<unsigned int, kInfoArrSize> info{};
  std::array<double, kDataRangeArrSize> ranges{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(), blob_size, info.data(),
                                  ranges.data(), static_cast<int>(info.size()),
                                  static_cast<int>(ranges.size())));
  EXPECT_EQ(0U, info[Idx(InfoArrOrder::version)]);
  EXPECT_EQ(static_cast<unsigned int>(DataType::dt_float),
            info[Idx(InfoArrOrder::dataType)]);
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nDim)]);
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nDepth)]);
  EXPECT_EQ(4U, info[Idx(InfoArrOrder::nCols)]);
  EXPECT_EQ(4U, info[Idx(InfoArrOrder::nRows)]);
  EXPECT_EQ(2U, info[Idx(InfoArrOrder::nBands)]);
  EXPECT_EQ(15U, info[Idx(InfoArrOrder::nValidPixels)]);
  EXPECT_EQ(blob_size, info[Idx(InfoArrOrder::blobSize)]);
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nMasks)]);
  EXPECT_EQ(0U, info[Idx(InfoArrOrder::nUsesNoDataValue)]);
  EXPECT_FLOAT_EQ(-4.7F,
                  static_cast<float>(ranges[Idx(DataRangeArrOrder::zMin)]));
  EXPECT_FLOAT_EQ(50.0F,
                  static_cast<float>(ranges[Idx(DataRangeArrOrder::zMax)]));
  EXPECT_DOUBLE_EQ(0.25, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);

  std::array<double, 2> mins{};
  std::array<double, 2> maxs{};
  ASSERT_EQ(kOk, lerc_getDataRanges(blob.data(), blob_size, /*nDepth=*/1,
                                    /*nBands=*/2, mins.data(), maxs.data()));
  EXPECT_FLOAT_EQ(-4.7F, static_cast<float>(mins[0]));
  EXPECT_FLOAT_EQ(50.0F, static_cast<float>(maxs[0]));
  EXPECT_FLOAT_EQ(0.0F, static_cast<float>(mins[1]));
  EXPECT_FLOAT_EQ(10.25F, static_cast<float>(maxs[1]));

  std::array<double, 1> small_l1_mins{};
  std::array<double, 1> small_l1_maxs{};
  EXPECT_EQ(kBufferTooSmall,
            lerc_getDataRanges(blob.data(), blob_size, /*nDepth=*/1,
                               /*nBands=*/1, small_l1_mins.data(),
                               small_l1_maxs.data()));

  // Decode into DT_Float with sentinel untouched at invalid pixel (3,3) =
  // idx 15.
  std::vector<float> dst_f(32, -99.0F);
  std::vector<unsigned char> out_mask(16, 0xAA);
  ASSERT_EQ(
      kOk, lerc_decode(blob.data(), blob_size, /*nMasks=*/1, out_mask.data(), 1,
                       4, 4, 2, CApiDataType<float>(), dst_f.data()));
  for (int k = 0; k < 15; ++k) {
    EXPECT_EQ(1, out_mask[k]);
  }
  EXPECT_EQ(0, out_mask[15]);
  // Band 0 Tile (0,0): {10.2, -4.3, -4.7, 20.7}
  EXPECT_FLOAT_EQ(10.2F, dst_f[(0 * 4) + 0]);
  EXPECT_FLOAT_EQ(-4.3F, dst_f[(0 * 4) + 1]);
  EXPECT_FLOAT_EQ(-4.7F, dst_f[(1 * 4) + 0]);
  EXPECT_FLOAT_EQ(20.7F, dst_f[(1 * 4) + 1]);
  // Band 0 Tile (0,1): const 0
  EXPECT_FLOAT_EQ(0.0F, dst_f[(0 * 4) + 2]);
  EXPECT_FLOAT_EQ(0.0F, dst_f[(1 * 4) + 3]);
  // Band 0 Tile (1,0): 1B offset 25.0f
  EXPECT_FLOAT_EQ(25.0F, dst_f[(2 * 4) + 0]);
  EXPECT_FLOAT_EQ(25.0F, dst_f[(3 * 4) + 1]);
  // Band 0 Tile (1,1): {-4.0, 1.0, clamped 50.0}, invalid pixel (3,3)
  // untouched.
  EXPECT_FLOAT_EQ(-4.0F, dst_f[(2 * 4) + 2]);
  EXPECT_FLOAT_EQ(1.0F, dst_f[(2 * 4) + 3]);
  EXPECT_FLOAT_EQ(50.0F, dst_f[(3 * 4) + 2]);
  EXPECT_FLOAT_EQ(-99.0F, dst_f[15]);
  // Band 1: onlyZPart reuses mask -> Tile (0,0) = 0, remaining
  // tiles 8.25..10.25.
  EXPECT_FLOAT_EQ(0.0F, dst_f[16 + 0]);
  EXPECT_FLOAT_EQ(8.25F, dst_f[16 + (0 * 4) + 2]);
  EXPECT_FLOAT_EQ(9.25F, dst_f[16 + (2 * 4) + 0]);
  EXPECT_FLOAT_EQ(10.25F, dst_f[16 + (2 * 4) + 2]);
  EXPECT_FLOAT_EQ(-99.0F, dst_f[16 + 15]);

  // Decode into DT_Int rounds float Z via (T)floor(z + 0.5), including negative
  // fractional inputs (-4.3 -> -4, -4.7 -> -5).
  std::fill(out_mask.begin(), out_mask.end(), 0xAA);
  std::vector<int> dst_i(32, -77);
  ASSERT_EQ(
      kOk, lerc_decode(blob.data(), blob_size, /*nMasks=*/1, out_mask.data(), 1,
                       4, 4, 2, CApiDataType<int>(), dst_i.data()));
  for (int k = 0; k < 15; ++k) {
    EXPECT_EQ(1, out_mask[k]);
  }
  EXPECT_EQ(0, out_mask[15]);
  EXPECT_EQ(10, dst_i[0]);         // 10.2 -> 10
  EXPECT_EQ(-4, dst_i[1]);         // -4.3 -> -4
  EXPECT_EQ(0, dst_i[2]);          // Band 0 const 0 tile
  EXPECT_EQ(-5, dst_i[4]);         // -4.7 -> -5
  EXPECT_EQ(21, dst_i[5]);         // 20.7 -> 21
  EXPECT_EQ(25, dst_i[8]);         // Band 0 1B offset tile
  EXPECT_EQ(-4, dst_i[10]);        // -4.0 -> -4
  EXPECT_EQ(50, dst_i[14]);        // 50.0 -> 50
  EXPECT_EQ(-77, dst_i[15]);       // Band 0 invalid pixel untouched
  EXPECT_EQ(0, dst_i[16 + 0]);     // Band 1 const 0 tile
  EXPECT_EQ(8, dst_i[16 + 2]);     // 8.25 -> 8
  EXPECT_EQ(10, dst_i[16 + 14]);   // 10.25 -> 10
  EXPECT_EQ(-77, dst_i[16 + 15]);  // Band 1 invalid pixel untouched

  // DecodeToDouble also works on multi-band LERC1 blobs.
  // TODO: lerc_decodeToDouble* reads and overwrites invalid
  // pixel slots on masked LERC1 blobs during in-place ConvertToDouble.
  std::fill(out_mask.begin(), out_mask.end(), 0xAA);
  std::vector<double> dst_d(32, -555.0);
  ASSERT_EQ(kOk,
            lerc_decodeToDouble(blob.data(), blob_size, /*nMasks=*/1,
                                out_mask.data(), 1, 4, 4, 2, dst_d.data()));
  for (int k = 0; k < 15; ++k) {
    EXPECT_EQ(1, out_mask[k]);
  }
  EXPECT_EQ(0, out_mask[15]);
  for (int b = 0; b < 2; ++b) {
    for (int k = 0; k < 15; ++k) {
      EXPECT_DOUBLE_EQ(static_cast<double>(dst_f[(b * 16) + k]),
                       dst_d[(b * 16) + k]);
    }
  }

  // 2. Untiled all-valid LERC1 decodes (nMasks=0/1, 4B count, 9-bit word
  // straddle, and 2B count with bitPos == 32 word refill).
  for (const int cnt_bytes : {1, 4}) {
    const std::vector<unsigned char> all_valid =
        BuildUntiledAllValidLerc1Blob(cnt_bytes);
    ASSERT_FALSE(all_valid.empty());
    std::vector<float> valid_dst(16, 0.0F);
    EXPECT_EQ(kOk, lerc_decode(all_valid.data(),
                               static_cast<unsigned int>(all_valid.size()), 0,
                               nullptr, 1, 4, 4, 1, CApiDataType<float>(),
                               valid_dst.data()));
    EXPECT_EQ(std::vector<float>(16, 12.0F), valid_dst);
    std::fill(valid_dst.begin(), valid_dst.end(), -1.0F);
    std::vector<unsigned char> all_valid_mask(16, 0);
    EXPECT_EQ(kOk, lerc_decode(all_valid.data(),
                               static_cast<unsigned int>(all_valid.size()), 1,
                               all_valid_mask.data(), 1, 4, 4, 1,
                               CApiDataType<float>(), valid_dst.data()));
    EXPECT_EQ(std::vector<unsigned char>(16, 1), all_valid_mask);
    EXPECT_EQ(std::vector<float>(16, 12.0F), valid_dst);
  }

  const std::vector<unsigned char> straddle_blob =
      BuildUntiledAllValidStraddleLerc1Blob();
  ASSERT_FALSE(straddle_blob.empty());
  std::vector<float> straddle_dst(16, -1.0F);
  ASSERT_EQ(kOk, lerc_decode(straddle_blob.data(),
                             static_cast<unsigned int>(straddle_blob.size()), 0,
                             nullptr, 1, 4, 4, 1, CApiDataType<float>(),
                             straddle_dst.data()));
  for (int i = 0; i < 16; ++i) {
    EXPECT_FLOAT_EQ(10.0F + static_cast<float>(i * 20), straddle_dst[i]);
  }

  const std::vector<unsigned char> two_byte_cnt_blob =
      BuildTwoByteCountLerc1Blob();
  ASSERT_FALSE(two_byte_cnt_blob.empty());
  std::vector<float> two_byte_dst(std::size_t{16} * 17, -1.0F);
  ASSERT_EQ(kOk,
            lerc_decode(two_byte_cnt_blob.data(),
                        static_cast<unsigned int>(two_byte_cnt_blob.size()), 0,
                        nullptr, 1, 16, 17, 1, CApiDataType<float>(),
                        two_byte_dst.data()));
  for (int i = 0; i < 16 * 17; ++i) {
    EXPECT_FLOAT_EQ(5.0F + static_cast<float>(i % 256), two_byte_dst[i]);
  }

  // 3. Tiled cnt LERC1 blobs: bit-stuffed cnt plus all tiled cnt modes {0, 2,
  // 3, 4}.
  const std::vector<unsigned char> tiled_cnt =
      BuildTiledBitStuffedCntLerc1Blob();
  ASSERT_FALSE(tiled_cnt.empty());
  std::vector<float> tc_dst(4, -1.0F);
  std::vector<unsigned char> tc_mask(4, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(tiled_cnt.data(),
                             static_cast<unsigned int>(tiled_cnt.size()), 1,
                             tc_mask.data(), 1, 2, 2, 1, CApiDataType<float>(),
                             tc_dst.data()));
  EXPECT_EQ((std::vector<unsigned char>{1, 0, 1, 1}), tc_mask);
  EXPECT_FLOAT_EQ(4.5F, tc_dst[0]);
  EXPECT_FLOAT_EQ(-1.0F, tc_dst[1]);
  EXPECT_FLOAT_EQ(7.0F, tc_dst[2]);
  EXPECT_FLOAT_EQ(9.0F, tc_dst[3]);

  const std::vector<unsigned char> all_cnt_modes =
      BuildTiledAllCntModesLerc1Blob();
  ASSERT_FALSE(all_cnt_modes.empty());
  std::vector<float> acm_dst(16, -99.0F);
  std::vector<unsigned char> acm_mask(16, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(all_cnt_modes.data(),
                             static_cast<unsigned int>(all_cnt_modes.size()), 1,
                             acm_mask.data(), 1, 4, 4, 1, CApiDataType<float>(),
                             acm_dst.data()));
  const std::vector<unsigned char> expected_acm_mask = {1, 0, 0, 0, 0, 1, 0, 0,
                                                        0, 0, 1, 1, 0, 0, 1, 1};
  EXPECT_EQ(expected_acm_mask, acm_mask);
  EXPECT_FLOAT_EQ(10.5F, acm_dst[0]);
  EXPECT_FLOAT_EQ(-99.0F, acm_dst[1]);
  EXPECT_FLOAT_EQ(-99.0F, acm_dst[4]);
  EXPECT_FLOAT_EQ(20.5F, acm_dst[5]);
  EXPECT_FLOAT_EQ(30.0F, acm_dst[10]);
  EXPECT_FLOAT_EQ(30.0F, acm_dst[15]);
}

TEST(LercCApiImplTest, RejectsMalformedLerc1BlobsAndHandlesTrailingJunk) {
  const std::vector<unsigned char> blob = BuildTwoBandMaskedLerc1Blob();
  ASSERT_FALSE(blob.empty());
  const unsigned int blob_size = static_cast<unsigned int>(blob.size());
  std::array<unsigned int, kInfoArrSize> info{};
  std::vector<unsigned char> out_mask(16, 0xAA);
  std::vector<float> dst_f(32, -99.0F);

  // nMasks=0 fails when invalid pixels exist (bMustFillMask).
  EXPECT_EQ(kFailed,
            lerc_decode(blob.data(), blob_size, /*nMasks=*/0, nullptr, 1, 4, 4,
                        2, CApiDataType<float>(), dst_f.data()));

  // TODO: Add empty Z-tile LERC1 malformed-input test once
  // CntZImage::readZTile empty-vector indexing is fixed.
  const std::vector<unsigned char> all_valid = BuildUntiledAllValidLerc1Blob();
  ASSERT_FALSE(all_valid.empty());
  {
    std::vector<unsigned char> bad_dim = all_valid;
    WritePodAt(bad_dim, kLerc1HeightOffset, 50000);  // > 40000
    EXPECT_EQ(kFailed,
              lerc_getBlobInfo(
                  bad_dim.data(), static_cast<unsigned int>(bad_dim.size()),
                  info.data(), nullptr, static_cast<int>(kInfoArrSize), 0));

    // 20000x20000 satisfies w,h <= 40000 individually but overflows
    // sizeof(CntZ)*w*h > INT_MAX.
    std::vector<unsigned char> huge_dim = all_valid;
    WritePodAt(huge_dim, kLerc1HeightOffset, 20000);
    WritePodAt(huge_dim, kLerc1WidthOffset, 20000);
    EXPECT_EQ(kFailed,
              lerc_getBlobInfo(
                  huge_dim.data(), static_cast<unsigned int>(huge_dim.size()),
                  info.data(), nullptr, static_cast<int>(kInfoArrSize), 0));
  }
  EXPECT_EQ(kFailed, lerc_decode(blob.data(), blob_size, 1, out_mask.data(), 1,
                                 5, 4, 1, CApiDataType<float>(), dst_f.data()));
  EXPECT_EQ(kFailed, lerc_decode(blob.data(), blob_size, 1, out_mask.data(), 1,
                                 4, 4, 3, CApiDataType<float>(), dst_f.data()));
  EXPECT_EQ(kFailed,
            lerc_decode(blob.data(), blob_size - 4U, 1, out_mask.data(), 1, 4,
                        4, 2, CApiDataType<float>(), dst_f.data()));

  // Trailing non-LERC1 bytes after a valid 1-band LERC1 blob are ignored.
  std::vector<unsigned char> with_junk = all_valid;
  with_junk.resize(with_junk.size() + 60, 0);
  ASSERT_EQ(kOk, lerc_getBlobInfo(with_junk.data(),
                                  static_cast<unsigned int>(with_junk.size()),
                                  info.data(), nullptr,
                                  static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nBands)]);
  EXPECT_EQ(static_cast<unsigned int>(all_valid.size()),
            info[Idx(InfoArrOrder::blobSize)]);
  std::vector<float> junk_dst(16, -1.0F);
  EXPECT_EQ(kOk,
            lerc_decode(with_junk.data(),
                        static_cast<unsigned int>(with_junk.size()), 0, nullptr,
                        1, 4, 4, 1, CApiDataType<float>(), junk_dst.data()));
  EXPECT_EQ(std::vector<float>(16, 12.0F), junk_dst);
}

TEST(LercCApiImplTest, DecodesInlineLerc2Version1Blobs) {
  // 1. Byte 4x4 LERC2 v1 with maxZError=0.5 (no imageEncodeMode byte on v1).
  const std::vector<unsigned char> byte_src = {
      10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160};
  const std::vector<unsigned char> v1_byte_blob =
      BuildLerc2V1ByteNoModeFlagBlob(byte_src);
  ASSERT_FALSE(v1_byte_blob.empty());
  std::array<unsigned int, kInfoArrSize> info{};
  std::array<double, kDataRangeArrSize> ranges{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     v1_byte_blob.data(),
                     static_cast<unsigned int>(v1_byte_blob.size()),
                     info.data(), ranges.data(), static_cast<int>(kInfoArrSize),
                     static_cast<int>(kDataRangeArrSize)));
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::version)]);
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nDepth)]);
  EXPECT_DOUBLE_EQ(10.0, ranges[Idx(DataRangeArrOrder::zMin)]);
  EXPECT_DOUBLE_EQ(160.0, ranges[Idx(DataRangeArrOrder::zMax)]);
  std::vector<unsigned char> byte_dst(16, 0);
  ASSERT_EQ(kOk, lerc_decode(v1_byte_blob.data(),
                             static_cast<unsigned int>(v1_byte_blob.size()), 0,
                             nullptr, 1, 4, 4, 1, CApiDataType<unsigned char>(),
                             byte_dst.data()));
  EXPECT_EQ(byte_src, byte_dst);

  // LERC2 v0 header: getBlobInfo accepts version==0 while decode rejects it.
  {
    std::vector<unsigned char> v0_blob = v1_byte_blob;
    WritePodAt(v0_blob, kLerc2VersionOffset, 0);
    std::array<unsigned int, kInfoArrSize> v0_info{};
    ASSERT_EQ(kOk, lerc_getBlobInfo(v0_blob.data(),
                                    static_cast<unsigned int>(v0_blob.size()),
                                    v0_info.data(), nullptr,
                                    static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(0U, v0_info[Idx(InfoArrOrder::version)]);
    std::vector<unsigned char> v0_dst(16, 0xCC);
    EXPECT_EQ(
        kFailed,
        lerc_decode(v0_blob.data(), static_cast<unsigned int>(v0_blob.size()),
                    0, nullptr, 1, 4, 4, 1, CApiDataType<unsigned char>(),
                    v0_dst.data()));
  }

  // 2. Float 4x4 LERC2 v1 one-sweep raw blob + decodeToDouble.
  const std::vector<float> flt_src = {-1.5F, 2.25F, 3.5F,  4.0F,  5.0F,  6.5F,
                                      7.0F,  8.0F,  9.25F, 10.0F, 11.5F, 12.0F,
                                      13.0F, 14.5F, 15.0F, 16.75F};
  const std::vector<unsigned char> v1_flt_blob =
      BuildLerc2V1FloatOneSweepBlob(flt_src);
  ASSERT_FALSE(v1_flt_blob.empty());
  double rng_min = -1.0;
  double rng_max = -1.0;
  ASSERT_EQ(kOk,
            lerc_getDataRanges(v1_flt_blob.data(),
                               static_cast<unsigned int>(v1_flt_blob.size()), 1,
                               1, &rng_min, &rng_max));
  EXPECT_DOUBLE_EQ(-1.5, rng_min);
  EXPECT_DOUBLE_EQ(16.75, rng_max);
  std::vector<double> dbl_dst(16, -999.0);
  ASSERT_EQ(
      kOk, lerc_decodeToDouble(v1_flt_blob.data(),
                               static_cast<unsigned int>(v1_flt_blob.size()), 0,
                               nullptr, 1, 4, 4, 1, dbl_dst.data()));
  for (std::size_t i = 0; i < flt_src.size(); ++i) {
    EXPECT_DOUBLE_EQ(static_cast<double>(flt_src[i]), dbl_dst[i]);
  }

  // 3. Pure byte-constructed masked 4x4 DT_Int LERC2 v1 blob (pixel (3,3)
  // invalid, zeroed in decoded output per Lerc2.cpp).
  std::vector<int> raw_int_src(16);
  for (int i = 0; i < 16; ++i) {
    raw_int_src[i] = -1000 + (i * 200);
  }
  const std::vector<unsigned char> v1_raw_int_blob =
      BuildLerc2V1IntMaskedRawBlob(raw_int_src);
  ASSERT_FALSE(v1_raw_int_blob.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     v1_raw_int_blob.data(),
                     static_cast<unsigned int>(v1_raw_int_blob.size()),
                     info.data(), ranges.data(), static_cast<int>(kInfoArrSize),
                     static_cast<int>(kDataRangeArrSize)));
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::version)]);
  EXPECT_EQ(15U, info[Idx(InfoArrOrder::nValidPixels)]);
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nMasks)]);
  std::vector<int> raw_int_dst(16, -99);
  std::vector<unsigned char> raw_int_mask(16, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(v1_raw_int_blob.data(),
                             static_cast<unsigned int>(v1_raw_int_blob.size()),
                             1, raw_int_mask.data(), 1, 4, 4, 1,
                             CApiDataType<int>(), raw_int_dst.data()));
  for (int i = 0; i < 15; ++i) {
    EXPECT_EQ(1, raw_int_mask[i]);
    EXPECT_EQ(raw_int_src[i], raw_int_dst[i]);
  }
  EXPECT_EQ(0, raw_int_mask[15]);
  EXPECT_EQ(0, raw_int_dst[15]);

  // 4. Bit-stuffed LERC2 v1 decode path (header.version=1 with BitStuffer2
  // before LERC2 v3 wire layout).
  std::vector<int> int_src(16);
  for (int i = 0; i < 16; ++i) {
    int_src[i] = 1000 + (i * 3);
  }
  std::vector<unsigned char> v1_int_blob = EncodeVersion2WithHeadroom(
      int_src.data(), CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(v1_int_blob.empty());
  WritePodAt(v1_int_blob, kLerc2VersionOffset, 1);
  ASSERT_EQ(kOk, lerc_getBlobInfo(v1_int_blob.data(),
                                  static_cast<unsigned int>(v1_int_blob.size()),
                                  info.data(), ranges.data(),
                                  static_cast<int>(kInfoArrSize),
                                  static_cast<int>(kDataRangeArrSize)));
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::version)]);
  EXPECT_EQ(16U, info[Idx(InfoArrOrder::nValidPixels)]);
  std::vector<int> int_dst(16, -99);
  ASSERT_EQ(kOk, lerc_decode(v1_int_blob.data(),
                             static_cast<unsigned int>(v1_int_blob.size()), 0,
                             nullptr, 1, 4, 4, 1, CApiDataType<int>(),
                             int_dst.data()));
  EXPECT_EQ(int_src, int_dst);
}

TEST(LercCApiImplTest, RoundTripsLerc2Versions2To6AndVersionGuards) {
  std::vector<int> src_v2(16);
  for (int i = 0; i < 16; ++i) {
    src_v2[i] = 1000 + (i * 2);
  }
  const std::vector<unsigned char> v2_blob = EncodeVersion2WithHeadroom(
      src_v2.data(), CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(v2_blob.empty());
  std::array<unsigned int, kInfoArrSize> v2_info{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(v2_blob.data(),
                                  static_cast<unsigned int>(v2_blob.size()),
                                  v2_info.data(), nullptr,
                                  static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(2U, v2_info[Idx(InfoArrOrder::version)]);
  double v2_min = 0.0;
  double v2_max = 0.0;
  ASSERT_EQ(kOk, lerc_getDataRanges(v2_blob.data(),
                                    static_cast<unsigned int>(v2_blob.size()),
                                    1, 1, &v2_min, &v2_max));
  EXPECT_DOUBLE_EQ(1000.0, v2_min);
  EXPECT_DOUBLE_EQ(1030.0, v2_max);
  std::vector<int> dst_v2(16, -99);
  ASSERT_EQ(
      kOk,
      lerc_decode(v2_blob.data(), static_cast<unsigned int>(v2_blob.size()), 0,
                  nullptr, 1, 4, 4, 1, CApiDataType<int>(), dst_v2.data()));
  EXPECT_EQ(src_v2, dst_v2);

  std::vector<int> src_v2_masked(16);
  for (int i = 0; i < 16; ++i) {
    src_v2_masked[i] = 100000 + (i * 5);
  }
  std::vector<unsigned char> v2_mask(16, 1);
  v2_mask[0] = 0;
  const std::vector<unsigned char> v2_masked_blob =
      EncodeVersion2WithHeadroom(src_v2_masked.data(), CApiDataType<int>(), 1,
                                 4, 4, 1, 1, v2_mask.data(), 0.5);
  ASSERT_FALSE(v2_masked_blob.empty());
  std::vector<int> dst_v2_masked(16, -99);
  std::vector<unsigned char> out_v2_mask(16, 0x77);
  ASSERT_EQ(kOk, lerc_decode(v2_masked_blob.data(),
                             static_cast<unsigned int>(v2_masked_blob.size()),
                             1, out_v2_mask.data(), 1, 4, 4, 1,
                             CApiDataType<int>(), dst_v2_masked.data()));
  EXPECT_EQ(0, out_v2_mask[0]);
  EXPECT_EQ(0, dst_v2_masked[0]);
  for (int i = 1; i < 16; ++i) {
    EXPECT_EQ(1, out_v2_mask[i]);
    EXPECT_EQ(src_v2_masked[i], dst_v2_masked[i]);
  }

  // Masked 20x20 DT_Byte v2 (IEM_DeltaHuffman): alternating 50-byte mask
  // yields 54B RLE so Huffman::WriteCodeTable's BitStuff_Before_Lerc2v3 sits
  // on a 4-byte-aligned offset (136B % 4 == 0).
  // TODO: Also test unmasked DT_Byte v2 IEM_DeltaHuffman once
  // BitStuff_Before_Lerc2v3 alignment UB is fixed.
  std::vector<unsigned char> v2_byte_src(std::size_t{20} * 20);
  std::vector<unsigned char> v2_byte_mask(std::size_t{20} * 20);
  for (int r = 0; r < 20; ++r) {
    for (int c = 0; c < 20; ++c) {
      const int idx = (r * 20) + c;
      v2_byte_src[idx] = static_cast<unsigned char>(10 + ((r + c) / 2));
      const unsigned char pat = ((idx / 8) % 2 == 0) ? 0x55U : 0x66U;
      v2_byte_mask[idx] = static_cast<unsigned char>((pat >> (idx % 8)) & 1U);
    }
  }
  const std::vector<unsigned char> v2_byte_blob = EncodeVersion2WithHeadroom(
      v2_byte_src.data(), CApiDataType<unsigned char>(), 1, 20, 20, 1, 1,
      v2_byte_mask.data(), 0.5);
  ASSERT_FALSE(v2_byte_blob.empty());
  const std::optional<std::size_t> v2_flag_off =
      Lerc2PayloadFlagOffset<unsigned char>(v2_byte_blob, /*version=*/2, 1);
  ASSERT_TRUE(v2_flag_off.has_value());
  ASSERT_LT(*v2_flag_off + 1U, v2_byte_blob.size());
  EXPECT_EQ(0U, v2_byte_blob[*v2_flag_off]);
  EXPECT_EQ(1U, v2_byte_blob[*v2_flag_off + 1U]);  // IEM_DeltaHuffman
  std::vector<unsigned char> v2_byte_dst(std::size_t{20} * 20, 99);
  std::vector<unsigned char> v2_byte_out_m(std::size_t{20} * 20, 0xAA);
  ASSERT_EQ(kOk,
            lerc_decode(v2_byte_blob.data(),
                        static_cast<unsigned int>(v2_byte_blob.size()), 1,
                        v2_byte_out_m.data(), 1, 20, 20, 1,
                        CApiDataType<unsigned char>(), v2_byte_dst.data()));
  EXPECT_EQ(v2_byte_mask, v2_byte_out_m);
  for (std::size_t i = 0; i < v2_byte_src.size(); ++i) {
    EXPECT_EQ(
        v2_byte_mask[i] != 0 ? v2_byte_src[i] : static_cast<unsigned char>(0),
        v2_byte_dst[i]);
  }

  std::vector<int> src_1band(16);
  for (int i = 0; i < 16; ++i) {
    src_1band[i] = 20 + (i * 2);
  }
  std::vector<unsigned char> mask_nonzero(16, 255);
  mask_nonzero[0] = 0;
  mask_nonzero[5] = 42;
  for (const int ver : {3, 4, 5, 6, -1, -5}) {
    const std::vector<unsigned char> blob =
        EncodeExactForVersion(src_1band.data(), ver, CApiDataType<int>(), 1, 4,
                              4, 1, 1, mask_nonzero.data(), 0.5);
    ASSERT_FALSE(blob.empty());
    std::array<unsigned int, kInfoArrSize> info{};
    ASSERT_EQ(kOk, lerc_getBlobInfo(blob.data(),
                                    static_cast<unsigned int>(blob.size()),
                                    info.data(), nullptr,
                                    static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(static_cast<unsigned int>(ver < 0 ? 6 : ver),
              info[Idx(InfoArrOrder::version)]);
    double r_min = 0.0;
    double r_max = 0.0;
    ASSERT_EQ(kOk, lerc_getDataRanges(blob.data(),
                                      static_cast<unsigned int>(blob.size()), 1,
                                      1, &r_min, &r_max));
    EXPECT_DOUBLE_EQ(22.0, r_min);
    EXPECT_DOUBLE_EQ(50.0, r_max);

    std::vector<int> dst(16, -99);
    std::vector<unsigned char> out_mask(16, 0x77);
    ASSERT_EQ(
        kOk, lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()), 1,
                         out_mask.data(), 1, 4, 4, 1, CApiDataType<int>(),
                         dst.data()));
    EXPECT_EQ(0, out_mask[0]);
    EXPECT_EQ(0, dst[0]);
    for (int i = 1; i < 16; ++i) {
      EXPECT_EQ(1, out_mask[i]);  // non-zero input bytes 255/42 decode as 1
      EXPECT_EQ(src_1band[i], dst[i]);
    }
  }

  // Oversized output buffer passed to lerc_encode must have tail zeroed.
  {
    unsigned int needed = 0;
    ASSERT_EQ(kOk,
              lerc_computeCompressedSize(src_1band.data(), CApiDataType<int>(),
                                         1, 4, 4, 1, 0, nullptr, 0.5, &needed));
    std::vector<unsigned char> over_buf(needed + 8U, 0xA5);
    unsigned int written = 0;
    ASSERT_EQ(
        kOk, lerc_encode(src_1band.data(), CApiDataType<int>(), 1, 4, 4, 1, 0,
                         nullptr, 0.5, over_buf.data(),
                         static_cast<unsigned int>(over_buf.size()), &written));
    EXPECT_EQ(needed, written);
    for (std::size_t i = written; i < over_buf.size(); ++i) {
      EXPECT_EQ(0U, over_buf[i]);
    }
  }

  // Version guards: v2/v3 with nDepth > 1 -> kFailed; positive out-of-range
  // codecVersion {0, 1, 7, 99} -> kWrongParam.
  std::vector<int> d2_src(32, 3);
  d2_src[0] = 9;
  unsigned int num_bytes = 0;
  std::vector<unsigned char> out_buf(256);
  unsigned int written = 0;
  for (const int old_ver : {2, 3}) {
    EXPECT_EQ(kFailed, lerc_computeCompressedSizeForVersion(
                           d2_src.data(), old_ver, CApiDataType<int>(), 2, 4, 4,
                           1, 0, nullptr, 0.5, &num_bytes));
    EXPECT_EQ(kFailed,
              lerc_encodeForVersion(d2_src.data(), old_ver, CApiDataType<int>(),
                                    2, 4, 4, 1, 0, nullptr, 0.5, out_buf.data(),
                                    static_cast<unsigned int>(out_buf.size()),
                                    &written));
  }
  for (const int bad_ver : {0, 1, 7, 99}) {
    EXPECT_EQ(kWrongParam, lerc_computeCompressedSizeForVersion(
                               src_1band.data(), bad_ver, CApiDataType<int>(),
                               1, 4, 4, 1, 0, nullptr, 0.5, &num_bytes));
    EXPECT_EQ(kWrongParam,
              lerc_encodeForVersion(
                  src_1band.data(), bad_ver, CApiDataType<int>(), 1, 4, 4, 1, 0,
                  nullptr, 0.5, out_buf.data(),
                  static_cast<unsigned int>(out_buf.size()), &written));
  }
}

TEST(LercCApiImplTest, HandlesMultiBandMasksCarryOverAndPartialBands) {
  constexpr int kPix = 16;
  constexpr int kBands = 3;
  std::vector<int> src_3b(static_cast<std::size_t>(kPix) * kBands);
  for (int i = 0; i < kPix * kBands; ++i) {
    src_3b[i] = 50 + i;
  }
  std::vector<unsigned char> identical_masks(
      static_cast<std::size_t>(kPix) * kBands, 255);
  identical_masks[2] = 0;
  identical_masks[kPix + 2] = 0;
  identical_masks[(2 * kPix) + 2] = 0;
  const std::vector<unsigned char> identical_blob = EncodeExactForVersion(
      src_3b.data(), /*version=*/6, CApiDataType<int>(), 1, 4, 4, kBands,
      kBands, identical_masks.data(), 0.5);
  ASSERT_FALSE(identical_blob.empty());
  std::array<unsigned int, kInfoArrSize> info{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     identical_blob.data(),
                     static_cast<unsigned int>(identical_blob.size()),
                     info.data(), nullptr, static_cast<int>(kInfoArrSize), 0));
  // MasksDiffer compresses identical per-band masks down to shared nMasks=1.
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nMasks)]);

  // Explicit shared-mask encode (nMasks=1, nBands=3) decodes all 3 bands.
  {
    const std::vector<unsigned char> shared_blob = EncodeExactForVersion(
        src_3b.data(), /*version=*/6, CApiDataType<int>(), 1, 4, 4, kBands,
        /*n_masks=*/1, identical_masks.data(), 0.5);
    ASSERT_FALSE(shared_blob.empty());
    ASSERT_EQ(kOk,
              lerc_getBlobInfo(shared_blob.data(),
                               static_cast<unsigned int>(shared_blob.size()),
                               info.data(), nullptr,
                               static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(1U, info[Idx(InfoArrOrder::nMasks)]);
    std::vector<int> shared_dst(static_cast<std::size_t>(kPix) * kBands, -1);
    std::vector<unsigned char> out_shared_mask(kPix, 0xAA);
    ASSERT_EQ(kOk, lerc_decode(shared_blob.data(),
                               static_cast<unsigned int>(shared_blob.size()),
                               /*nMasks=*/1, out_shared_mask.data(), 1, 4, 4,
                               kBands, CApiDataType<int>(), shared_dst.data()));
    for (int k = 0; k < kPix; ++k) {
      EXPECT_EQ(k == 2 ? 0 : 1, out_shared_mask[k]);
    }
    for (int b = 0; b < kBands; ++b) {
      for (int k = 0; k < kPix; ++k) {
        EXPECT_EQ(k == 2 ? 0 : src_3b[(b * kPix) + k],
                  shared_dst[(b * kPix) + k]);
      }
    }
  }

  // MasksDiffer compares raw mask bytes via memcmp, so 1 vs 255 across bands
  // promotes nMasks to nBands even when the boolean masks match.
  {
    std::vector<unsigned char> raw_diff_masks(
        static_cast<std::size_t>(kPix) * 2, 1);
    std::fill(raw_diff_masks.begin() + kPix, raw_diff_masks.end(), 255);
    raw_diff_masks[4] = 0;
    raw_diff_masks[kPix + 4] = 0;
    const std::vector<unsigned char> raw_diff_blob = EncodeExactForVersion(
        src_3b.data(), /*version=*/6, CApiDataType<int>(), 1, 4, 4,
        /*bands=*/2, /*n_masks=*/2, raw_diff_masks.data(), 0.5);
    ASSERT_FALSE(raw_diff_blob.empty());
    ASSERT_EQ(kOk,
              lerc_getBlobInfo(raw_diff_blob.data(),
                               static_cast<unsigned int>(raw_diff_blob.size()),
                               info.data(), nullptr,
                               static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(2U, info[Idx(InfoArrOrder::nMasks)]);
  }

  // Decode 3-band shared-mask blob with nMasks=3 (band-0 mask carries over)
  // and with partial nBands=2; decodeToDouble[_4D] strictly rejects nBands=2.
  std::vector<int> partial_dst(static_cast<std::size_t>(kPix) * 2, -1);
  std::vector<unsigned char> out_masks_3b(
      static_cast<std::size_t>(kPix) * kBands, 0xAA);
  std::vector<int> full_dst(static_cast<std::size_t>(kPix) * kBands, -1);
  ASSERT_EQ(kOk, lerc_decode(identical_blob.data(),
                             static_cast<unsigned int>(identical_blob.size()),
                             3, out_masks_3b.data(), 1, 4, 4, kBands,
                             CApiDataType<int>(), full_dst.data()));
  for (int b = 0; b < kBands; ++b) {
    for (int k = 0; k < kPix; ++k) {
      if (k == 2) {
        EXPECT_EQ(0, out_masks_3b[(b * kPix) + k]);
        EXPECT_EQ(0, full_dst[(b * kPix) + k]);
      } else {
        EXPECT_EQ(1, out_masks_3b[(b * kPix) + k]);
        EXPECT_EQ(src_3b[(b * kPix) + k], full_dst[(b * kPix) + k]);
      }
    }
  }
  std::vector<unsigned char> out_mask_1b(kPix, 0xAA);
  EXPECT_EQ(kOk, lerc_decode(identical_blob.data(),
                             static_cast<unsigned int>(identical_blob.size()),
                             1, out_mask_1b.data(), 1, 4, 4, /*nBands=*/2,
                             CApiDataType<int>(), partial_dst.data()));
  for (int b = 0; b < 2; ++b) {
    for (int k = 0; k < kPix; ++k) {
      EXPECT_EQ(k == 2 ? 0 : src_3b[(b * kPix) + k],
                partial_dst[(b * kPix) + k]);
    }
  }
  EXPECT_EQ(kWrongParam,
            lerc_decode(identical_blob.data(),
                        static_cast<unsigned int>(identical_blob.size()), 1,
                        out_mask_1b.data(), 1, 4, 4, /*nBands=*/4,
                        CApiDataType<int>(), full_dst.data()));
  std::vector<double> partial_dbl(static_cast<std::size_t>(kPix) * 2, 0.0);
  EXPECT_EQ(kFailed,
            lerc_decodeToDouble(
                identical_blob.data(),
                static_cast<unsigned int>(identical_blob.size()), /*nMasks=*/1,
                out_mask_1b.data(), 1, 4, 4, /*nBands=*/2, partial_dbl.data()));
  EXPECT_EQ(kFailed, lerc_decodeToDouble_4D(
                         identical_blob.data(),
                         static_cast<unsigned int>(identical_blob.size()),
                         /*nMasks=*/1, out_mask_1b.data(), 1, 4, 4,
                         /*nBands=*/2, partial_dbl.data(), nullptr, nullptr));

  // Differing masks -> nMasks == nBands and decoding with nMasks=1 fails.
  std::vector<unsigned char> diff_masks = identical_masks;
  diff_masks[kPix + 5] = 0;
  const std::vector<unsigned char> diff_blob =
      EncodeExactForVersion(src_3b.data(), 6, CApiDataType<int>(), 1, 4, 4,
                            kBands, kBands, diff_masks.data(), 0.5);
  ASSERT_FALSE(diff_blob.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(diff_blob.data(),
                                  static_cast<unsigned int>(diff_blob.size()),
                                  info.data(), nullptr,
                                  static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(static_cast<unsigned int>(kBands), info[Idx(InfoArrOrder::nMasks)]);
  EXPECT_EQ(
      kWrongParam,
      lerc_decode(diff_blob.data(), static_cast<unsigned int>(diff_blob.size()),
                  1, out_mask_1b.data(), 1, 4, 4, kBands, CApiDataType<int>(),
                  full_dst.data()));
}

TEST(LercCApiImplTest, HandlesEmptyAndConstantEdgeRasters) {
  std::vector<int> src_1band(16);
  for (int i = 0; i < 16; ++i) {
    src_1band[i] = 20 + (i * 2);
  }
  std::vector<unsigned char> all_invalid(16, 0);
  const std::vector<unsigned char> empty_blob =
      EncodeExactForVersion(src_1band.data(), 6, CApiDataType<int>(), 1, 4, 4,
                            1, 1, all_invalid.data(), 0.5);
  ASSERT_FALSE(empty_blob.empty());
  std::array<unsigned int, kInfoArrSize> info{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(empty_blob.data(),
                                  static_cast<unsigned int>(empty_blob.size()),
                                  info.data(), nullptr,
                                  static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(0U, info[Idx(InfoArrOrder::nValidPixels)]);
  EXPECT_EQ(1U, info[Idx(InfoArrOrder::nMasks)]);
  std::vector<int> empty_dst(16, -99);
  std::vector<unsigned char> empty_out_mask(16, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(empty_blob.data(),
                             static_cast<unsigned int>(empty_blob.size()), 1,
                             empty_out_mask.data(), 1, 4, 4, 1,
                             CApiDataType<int>(), empty_dst.data()));
  EXPECT_EQ(std::vector<unsigned char>(16, 0), empty_out_mask);
  EXPECT_EQ(std::vector<int>(16, 0), empty_dst);
  double empty_min = -1.0;
  double empty_max = -1.0;
  ASSERT_EQ(kOk,
            lerc_getDataRanges(empty_blob.data(),
                               static_cast<unsigned int>(empty_blob.size()), 1,
                               1, &empty_min, &empty_max));
  EXPECT_DOUBLE_EQ(0.0, empty_min);
  EXPECT_DOUBLE_EQ(0.0, empty_max);

  std::vector<int> constant(16, 42);
  const std::vector<unsigned char> const_blob = EncodeExactForVersion(
      constant.data(), 6, CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(const_blob.empty());
  std::vector<int> dst_const(16, -1);
  ASSERT_EQ(
      kOk, lerc_decode(const_blob.data(),
                       static_cast<unsigned int>(const_blob.size()), 0, nullptr,
                       1, 4, 4, 1, CApiDataType<int>(), dst_const.data()));
  EXPECT_EQ(constant, dst_const);

  std::vector<int> depth_const(32);
  for (int k = 0; k < 16; ++k) {
    depth_const[(k * 2) + 0] = 7;
    depth_const[(k * 2) + 1] = 99;
  }
  const std::vector<unsigned char> dconst_blob = EncodeExactForVersion(
      depth_const.data(), 6, CApiDataType<int>(), 2, 4, 4, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(dconst_blob.empty());
  std::vector<int> dst_dconst(32, -1);
  ASSERT_EQ(kOk, lerc_decode(dconst_blob.data(),
                             static_cast<unsigned int>(dconst_blob.size()), 0,
                             nullptr, 2, 4, 4, 1, CApiDataType<int>(),
                             dst_dconst.data()));
  EXPECT_EQ(depth_const, dst_dconst);
}

TEST(LercCApiImplTest, BlobInfoAsymmetricSizesAndTrailingBytes) {
  std::vector<int> src(16, 5);
  src[1] = 25;
  const std::vector<unsigned char> valid_blob = EncodeExactForVersion(
      src.data(), 6, CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(valid_blob.empty());
  const unsigned int orig_size = static_cast<unsigned int>(valid_blob.size());

  std::array<unsigned int, 16> big_info{};
  std::array<double, 6> big_ranges{};
  big_info.fill(0xCAFEBABEU);
  big_ranges.fill(777.0);
  ASSERT_EQ(kOk, lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                                  big_ranges.data(), /*infoArraySize=*/0,
                                  /*dataRangeArraySize=*/3));
  EXPECT_EQ(0xCAFEBABEU, big_info[0]);
  EXPECT_DOUBLE_EQ(5.0, big_ranges[Idx(DataRangeArrOrder::zMin)]);
  EXPECT_DOUBLE_EQ(25.0, big_ranges[Idx(DataRangeArrOrder::zMax)]);

  // Negative infoArraySize with positive dataRangeArraySize succeeds and leaves
  // infoArray untouched.
  big_info.fill(0xCAFEBABEU);
  big_ranges.fill(777.0);
  ASSERT_EQ(kOk, lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                                  big_ranges.data(), /*infoArraySize=*/-1,
                                  /*dataRangeArraySize=*/3));
  EXPECT_EQ(0xCAFEBABEU, big_info[0]);
  EXPECT_DOUBLE_EQ(5.0, big_ranges[Idx(DataRangeArrOrder::zMin)]);
  EXPECT_DOUBLE_EQ(25.0, big_ranges[Idx(DataRangeArrOrder::zMax)]);

  big_ranges.fill(777.0);
  ASSERT_EQ(kOk, lerc_getBlobInfo(valid_blob.data(), orig_size, nullptr,
                                  big_ranges.data(), /*infoArraySize=*/11,
                                  /*dataRangeArraySize=*/2));
  EXPECT_DOUBLE_EQ(5.0, big_ranges[0]);
  EXPECT_DOUBLE_EQ(25.0, big_ranges[1]);
  EXPECT_DOUBLE_EQ(777.0, big_ranges[2]);

  big_info.fill(0xCAFEBABEU);
  ASSERT_EQ(kOk, lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                                  nullptr, /*infoArraySize=*/4,
                                  /*dataRangeArraySize=*/3));
  EXPECT_EQ(6U, big_info[Idx(InfoArrOrder::version)]);
  EXPECT_EQ(4U, big_info[Idx(InfoArrOrder::nCols)]);
  EXPECT_EQ(0xCAFEBABEU, big_info[4]);

  // Both array sizes == 0 returns kWrongParam and leaves caller arrays
  // untouched.
  big_info.fill(0xCAFEBABEU);
  big_ranges.fill(777.0);
  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                             big_ranges.data(), /*infoArraySize=*/0,
                             /*dataRangeArraySize=*/0));
  EXPECT_EQ(0xCAFEBABEU, big_info[0]);
  EXPECT_DOUBLE_EQ(777.0, big_ranges[0]);

  // Oversized arrays zero elements beyond kInfoArrSize / kDataRangeArrSize.
  ASSERT_EQ(kOk, lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                                  big_ranges.data(), /*infoArraySize=*/16,
                                  /*dataRangeArraySize=*/6));
  EXPECT_EQ(0U, big_info[11]);
  EXPECT_EQ(0U, big_info[15]);
  EXPECT_DOUBLE_EQ(0.0, big_ranges[3]);
  EXPECT_DOUBLE_EQ(0.0, big_ranges[5]);

  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                             big_ranges.data(), /*infoArraySize=*/-1,
                             /*dataRangeArraySize=*/0));
  EXPECT_EQ(kWrongParam,
            lerc_getBlobInfo(valid_blob.data(), orig_size, big_info.data(),
                             big_ranges.data(), /*infoArraySize=*/0,
                             /*dataRangeArraySize=*/-1));

  // Trailing bytes past declared blobSize are ignored cleanly.
  std::vector<unsigned char> with_trailing = valid_blob;
  with_trailing.insert(with_trailing.end(), 17, 0xAB);
  big_info.fill(0);
  ASSERT_EQ(kOk,
            lerc_getBlobInfo(with_trailing.data(),
                             static_cast<unsigned int>(with_trailing.size()),
                             big_info.data(), nullptr,
                             static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(orig_size, big_info[Idx(InfoArrOrder::blobSize)]);
  EXPECT_EQ(1U, big_info[Idx(InfoArrOrder::nBands)]);
  std::vector<int> dst_trailing(16, 0);
  EXPECT_EQ(kOk, lerc_decode(with_trailing.data(),
                             static_cast<unsigned int>(with_trailing.size()), 0,
                             nullptr, 1, 4, 4, 1, CApiDataType<int>(),
                             dst_trailing.data()));
  EXPECT_EQ(src, dst_trailing);
}

TEST(LercCApiImplTest, EnforcesCapiErrorCodesAndBoundaries) {
  std::vector<int> src(16, 5);
  src[1] = 25;
  const std::vector<unsigned char> valid_blob = EncodeExactForVersion(
      src.data(), 6, CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(valid_blob.empty());
  const unsigned int orig_size = static_cast<unsigned int>(valid_blob.size());

  // Explicit coverage of all 7 ErrCode values (0..=6) + untouched outputs on
  // failure.
  static_assert(kOk == 0U);
  std::array<unsigned int, kInfoArrSize> info{};
  std::array<double, kDataRangeArrSize> ranges{};
  EXPECT_EQ(kOk, lerc_getBlobInfo(valid_blob.data(), orig_size, info.data(),
                                  nullptr, static_cast<int>(kInfoArrSize), 0));
  const std::array<unsigned char, 8> bad_blob = {1, 2, 3, 4, 5, 6, 7, 8};
  info.fill(0xCAFEBABEU);
  ranges.fill(777.0);
  EXPECT_EQ(kFailed,
            lerc_getBlobInfo(bad_blob.data(), 8, info.data(), ranges.data(),
                             static_cast<int>(kInfoArrSize),
                             static_cast<int>(kDataRangeArrSize)));
  EXPECT_EQ(0xCAFEBABEU, info[0]);
  EXPECT_DOUBLE_EQ(777.0, ranges[0]);

  unsigned int num_bytes = 0;
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(nullptr, CApiDataType<int>(), 1, 4, 4, 1,
                                       0, nullptr, 0.5, &num_bytes));
  // Zero / negative dimensions fail across compute/encode/decode/ranges.
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(src.data(), CApiDataType<int>(), 0, 4, 4,
                                       1, 0, nullptr, 0.5, &num_bytes));
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(src.data(), CApiDataType<int>(), 1, 0, 4,
                                       1, 0, nullptr, 0.5, &num_bytes));
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(src.data(), CApiDataType<int>(), 1, 4, 0,
                                       1, 0, nullptr, 0.5, &num_bytes));
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(src.data(), CApiDataType<int>(), 1, 4, 4,
                                       0, 0, nullptr, 0.5, &num_bytes));
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(src.data(), CApiDataType<int>(), 1, -4,
                                       4, 1, 0, nullptr, 0.5, &num_bytes));

  std::vector<int> bad_dec_dst(16, -1);
  EXPECT_EQ(kWrongParam,
            lerc_decode(valid_blob.data(), 0, 0, nullptr, 1, 4, 4, 1,
                        CApiDataType<int>(), bad_dec_dst.data()));
  EXPECT_EQ(kWrongParam,
            lerc_decode(valid_blob.data(), orig_size, 0, nullptr, 0, 4, 4, 1,
                        CApiDataType<int>(), bad_dec_dst.data()));
  EXPECT_EQ(kWrongParam,
            lerc_decode_4D(valid_blob.data(), orig_size, 0, nullptr, 1, -4, 4,
                           1, CApiDataType<int>(), bad_dec_dst.data(), nullptr,
                           nullptr));
  std::vector<double> bad_dbl_dst(16, -1.0);
  EXPECT_EQ(kWrongParam, lerc_decodeToDouble_4D(
                             valid_blob.data(), orig_size, 0, nullptr, 1, 4, 0,
                             1, bad_dbl_dst.data(), nullptr, nullptr));

  std::array<double, 2> mins{};
  std::array<double, 2> maxs{};
  EXPECT_EQ(kWrongParam, lerc_getDataRanges(valid_blob.data(), 0, 1, 1,
                                            mins.data(), maxs.data()));
  EXPECT_EQ(kWrongParam, lerc_getDataRanges(valid_blob.data(), orig_size, 1, 0,
                                            mins.data(), maxs.data()));
  EXPECT_EQ(kWrongParam, lerc_getDataRanges(valid_blob.data(), orig_size, 1, 1,
                                            nullptr, maxs.data()));
  EXPECT_EQ(kWrongParam, lerc_getDataRanges(valid_blob.data(), orig_size, 1, 1,
                                            mins.data(), nullptr));

  // outBufferSize == 0 -> kWrongParam with *nBytesWritten == 0.
  std::vector<unsigned char> out_buf(orig_size + 16U, 0);
  unsigned int written = 999U;
  EXPECT_EQ(kWrongParam,
            lerc_encode(src.data(), CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr,
                        0.5, out_buf.data(), 0, &written));
  EXPECT_EQ(0U, written);
  written = 999U;
  EXPECT_EQ(kWrongParam, lerc_encodeForVersion(
                             src.data(), 6, CApiDataType<int>(), 1, 4, 4, 1, 0,
                             nullptr, 0.5, out_buf.data(), 0, &written));
  EXPECT_EQ(0U, written);
  written = 999U;
  EXPECT_EQ(kWrongParam, lerc_encode_4D(src.data(), CApiDataType<int>(), 1, 4,
                                        4, 1, 0, nullptr, 0.5, out_buf.data(),
                                        0, &written, nullptr, nullptr));
  EXPECT_EQ(0U, written);

  // Off-by-1 outBufferSize -> kBufferTooSmall with *nBytesWritten == 0.
  written = 999U;
  EXPECT_EQ(kBufferTooSmall,
            lerc_encode(src.data(), CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr,
                        0.5, out_buf.data(), orig_size - 1U, &written));
  EXPECT_EQ(0U, written);

  // Truncated LERC2 blob and mismatched decode dimensions fail cleanly.
  EXPECT_EQ(kFailed,
            lerc_decode(valid_blob.data(), orig_size - 1U, 0, nullptr, 1, 4, 4,
                        1, CApiDataType<int>(), bad_dec_dst.data()));
  EXPECT_EQ(kFailed,
            lerc_decode(valid_blob.data(), orig_size, 0, nullptr, 2, 4, 4, 1,
                        CApiDataType<int>(), bad_dec_dst.data()));
  EXPECT_EQ(kFailed,
            lerc_decode(valid_blob.data(), orig_size, 0, nullptr, 1, 5, 4, 1,
                        CApiDataType<int>(), bad_dec_dst.data()));
  EXPECT_EQ(kFailed,
            lerc_decode(valid_blob.data(), orig_size, 0, nullptr, 1, 4, 5, 1,
                        CApiDataType<int>(), bad_dec_dst.data()));

  // Cross-datatype decode (DT_Byte encoded, decoded as DT_Int).
  // TODO: Lerc::DecodeTempl does not validate blob header
  // dataType against caller dataType on LERC2 blobs.
  {
    const std::vector<unsigned char> byte_src = {1, 2,  3,  4,  5,  6,  7,  8,
                                                 9, 10, 11, 12, 13, 14, 15, 16};
    const std::vector<unsigned char> byte_blob =
        EncodeExactForVersion(byte_src.data(), 6, CApiDataType<unsigned char>(),
                              1, 4, 4, 1, 0, nullptr, 0.5);
    ASSERT_FALSE(byte_blob.empty());
    std::vector<int> promoted_dst(16, -1);
    const lerc_status st = lerc_decode(
        byte_blob.data(), static_cast<unsigned int>(byte_blob.size()), 0,
        nullptr, 1, 4, 4, 1, CApiDataType<int>(), promoted_dst.data());
    EXPECT_TRUE(st == kFailed || st == kWrongParam) << "status=" << st;
  }

  // lerc_getDataRanges BufferTooSmall check when caller nBands < blob bands.
  std::vector<int> two_band(32, 1);
  two_band[1] = 9;
  two_band[17] = 15;
  const std::vector<unsigned char> blob_2b = EncodeExactForVersion(
      two_band.data(), 6, CApiDataType<int>(), 1, 4, 4, 2, 0, nullptr, 0.5);
  ASSERT_FALSE(blob_2b.empty());
  std::array<double, 1> small_mins{};
  std::array<double, 1> small_maxs{};
  EXPECT_EQ(kBufferTooSmall,
            lerc_getDataRanges(blob_2b.data(),
                               static_cast<unsigned int>(blob_2b.size()), 1, 1,
                               small_mins.data(), small_maxs.data()));

  // Mismatched 2-band dimensions (Band 0 from blob_2b with nBlobsMore==1 +
  // 3x4 Band 1) fail cleanly in getBlobInfo and decode.
  {
    std::vector<int> src_3x4(12, 7);
    src_3x4[1] = 20;
    const std::vector<unsigned char> blob_3x4 = EncodeExactForVersion(
        src_3x4.data(), 6, CApiDataType<int>(), 1, 3, 4, 1, 0, nullptr, 0.5);
    ASSERT_FALSE(blob_3x4.empty());
    const int band0_size = ReadPod<int>(blob_2b, kLerc2BlobSizeOffset);
    ASSERT_GT(band0_size, static_cast<int>(kLerc2V6HeaderBytes));
    ASSERT_LT(static_cast<std::size_t>(band0_size), blob_2b.size());
    std::vector<unsigned char> mismatched_2b(blob_2b.begin(),
                                             blob_2b.begin() + band0_size);
    mismatched_2b.insert(mismatched_2b.end(), blob_3x4.begin(), blob_3x4.end());
    EXPECT_EQ(kFailed,
              lerc_getBlobInfo(mismatched_2b.data(),
                               static_cast<unsigned int>(mismatched_2b.size()),
                               info.data(), nullptr,
                               static_cast<int>(kInfoArrSize), 0));
    std::vector<int> dst_2b(32, -1);
    EXPECT_EQ(
        kFailed,
        lerc_decode(mismatched_2b.data(),
                    static_cast<unsigned int>(mismatched_2b.size()), 0, nullptr,
                    1, 4, 4, 2, CApiDataType<int>(), dst_2b.data()));
  }

  // ErrCode::NaN (4): nDepth=2 mixed NaN without noData on float.
  std::vector<float> mixed_nan(32, 1.0F);
  mixed_nan[0] = std::numeric_limits<float>::quiet_NaN();
  EXPECT_EQ(kNaN, lerc_computeCompressedSize(mixed_nan.data(),
                                             CApiDataType<float>(), 2, 4, 4, 1,
                                             0, nullptr, 0.1, &num_bytes));

  // ErrCode::HasNoData (5): regular decode rejects 4D mixed noData.
  const std::array<unsigned char, 1> use_nd = {1};
  const std::array<double, 1> nd_vals = {-999.0};
  std::vector<int> mixed_nd(32, 10);
  mixed_nd[0] = -999;
  const std::vector<unsigned char> nd_blob =
      Encode4DExact(mixed_nd.data(), CApiDataType<int>(), 2, 4, 4, 1, 0,
                    nullptr, 0.5, use_nd.data(), nd_vals.data());
  ASSERT_FALSE(nd_blob.empty());
  std::vector<int> nd_dst(32, 0);
  EXPECT_EQ(
      kHasNoData,
      lerc_decode(nd_blob.data(), static_cast<unsigned int>(nd_blob.size()), 0,
                  nullptr, 2, 4, 4, 1, CApiDataType<int>(), nd_dst.data()));

  // ErrCode::DimensionsTooLarge (6): 50000 x 50000 double > 2GB per band.
  double dummy_dbl = 1.0;
  std::array<unsigned char, 32> dummy_blob{};
  EXPECT_EQ(
      kDimensionsTooLarge,
      lerc_computeCompressedSize(&dummy_dbl, CApiDataType<double>(), 1, 50000,
                                 50000, 1, 0, nullptr, 0.0, &num_bytes));
  EXPECT_EQ(kDimensionsTooLarge,
            lerc_encode(&dummy_dbl, CApiDataType<double>(), 1, 50000, 50000, 1,
                        0, nullptr, 0.0, dummy_blob.data(), 32, &written));
  EXPECT_EQ(kDimensionsTooLarge,
            lerc_decode(dummy_blob.data(), 32, 0, nullptr, 1, 50000, 50000, 1,
                        CApiDataType<double>(), &dummy_dbl));
  // lerc_decodeToDouble reads GetLercInfo before Decode, so header/dimension
  // mismatches return kFailed rather than kDimensionsTooLarge.
  EXPECT_EQ(kFailed,
            lerc_decodeToDouble(valid_blob.data(), orig_size, 0, nullptr, 1,
                                50000, 50000, 1, &dummy_dbl));
}

TEST(LercCApiImplTest, FourDNoDataValidationAndIntegerRemapping) {
  const unsigned char use_nd_flag = 1;

  // Out-of-range integer noDataValue rejected for all 6 integer types, plus
  // pUsesNoData[0]==1 with null noDataValues -> kWrongParam.
  // TODO: Add negative in-range signed char noData test once
  // Lerc::GetTypeRange uses SCHAR_MIN/SCHAR_MAX.
  {
    const std::vector<signed char> i8_src(16, 1);
    const std::vector<unsigned char> u8_src(16, 1);
    const std::vector<std::int16_t> i16_src(16, 1);
    const std::vector<std::uint16_t> u16_src(16, 1);
    const std::vector<int> i32_src(16, 1);
    const std::vector<unsigned int> u32_src(16, 1);
    unsigned int needed = 0;
    const double high_oob = 1e12;
    const double low_oob = -200.0;
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(
                  i8_src.data(), CApiDataType<signed char>(), 1, 4, 4, 1, 0,
                  nullptr, 0.5, &needed, &use_nd_flag, &low_oob));
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(
                  u8_src.data(), CApiDataType<unsigned char>(), 1, 4, 4, 1, 0,
                  nullptr, 0.5, &needed, &use_nd_flag, &high_oob));
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(
                  i16_src.data(), CApiDataType<std::int16_t>(), 1, 4, 4, 1, 0,
                  nullptr, 0.5, &needed, &use_nd_flag, &high_oob));
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(
                  u16_src.data(), CApiDataType<std::uint16_t>(), 1, 4, 4, 1, 0,
                  nullptr, 0.5, &needed, &use_nd_flag, &low_oob));
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(i32_src.data(), CApiDataType<int>(),
                                            1, 4, 4, 1, 0, nullptr, 0.5,
                                            &needed, &use_nd_flag, &high_oob));
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(
                  u32_src.data(), CApiDataType<unsigned int>(), 1, 4, 4, 1, 0,
                  nullptr, 0.5, &needed, &use_nd_flag, &low_oob));
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(i32_src.data(), CApiDataType<int>(),
                                            1, 4, 4, 1, 0, nullptr, 0.5,
                                            &needed, &use_nd_flag, nullptr));
  }

  // All-noData integer raster encodes as nValidPixels==0 and clears mask/data.
  {
    const std::vector<int> all_nd_src(16, -999);
    const double nd_val = -999.0;
    const std::vector<unsigned char> all_nd_blob =
        Encode4DExact(all_nd_src.data(), CApiDataType<int>(), 1, 4, 4, 1, 0,
                      nullptr, 2.0, &use_nd_flag, &nd_val);
    ASSERT_FALSE(all_nd_blob.empty());
    std::array<unsigned int, kInfoArrSize> info{};
    ASSERT_EQ(kOk,
              lerc_getBlobInfo(all_nd_blob.data(),
                               static_cast<unsigned int>(all_nd_blob.size()),
                               info.data(), nullptr,
                               static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(0U, info[Idx(InfoArrOrder::nValidPixels)]);
    std::vector<int> all_nd_dst(16, -1);
    std::vector<unsigned char> all_nd_mask(16, 0xAA);
    unsigned char nd_use = 9;
    double nd_out = 123.0;
    ASSERT_EQ(
        kOk, lerc_decode_4D(all_nd_blob.data(),
                            static_cast<unsigned int>(all_nd_blob.size()), 1,
                            all_nd_mask.data(), 1, 4, 4, 1, CApiDataType<int>(),
                            all_nd_dst.data(), &nd_use, &nd_out));
    EXPECT_EQ(std::vector<unsigned char>(16, 0), all_nd_mask);
    EXPECT_EQ(std::vector<int>(16, 0), all_nd_dst);
    EXPECT_EQ(9, nd_use);
  }

  // nUsesNoDataValue == 0: lerc_decode_4D leaves out_use / out_nd untouched.
  {
    const std::vector<int> plain_src = {1, 2,  3,  4,  5,  6,  7,  8,
                                        9, 10, 11, 12, 13, 14, 15, 16};
    const std::vector<unsigned char> plain_blob = EncodeExactForVersion(
        plain_src.data(), 6, CApiDataType<int>(), 1, 4, 4, 1, 0, nullptr, 0.5);
    ASSERT_FALSE(plain_blob.empty());
    unsigned char sentinel_use = 42;
    double sentinel_nd = -123.5;
    std::vector<int> plain_dst(16, 0);
    ASSERT_EQ(kOk,
              lerc_decode_4D(plain_blob.data(),
                             static_cast<unsigned int>(plain_blob.size()), 0,
                             nullptr, 1, 4, 4, 1, CApiDataType<int>(),
                             plain_dst.data(), &sentinel_use, &sentinel_nd));
    EXPECT_EQ(42, sentinel_use);
    EXPECT_DOUBLE_EQ(-123.5, sentinel_nd);
  }

  // Close-to-range integer noData falls back to lossless (maxZErrUsed == 0.5),
  // and half-null noData decode pointers fail with kHasNoData.
  {
    std::vector<std::int16_t> close_src(32, 10);
    close_src[1] = 20;
    close_src[2] = 5;
    const double nd_close = 5.0;
    const std::vector<unsigned char> close_blob =
        Encode4DExact(close_src.data(), CApiDataType<std::int16_t>(), 2, 4, 4,
                      1, 0, nullptr, 6.0, &use_nd_flag, &nd_close);
    ASSERT_FALSE(close_blob.empty());
    std::array<double, kDataRangeArrSize> ranges{};
    ASSERT_EQ(kOk, lerc_getBlobInfo(
                       close_blob.data(),
                       static_cast<unsigned int>(close_blob.size()), nullptr,
                       ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
    EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
    std::vector<std::int16_t> close_dst(32, -1);
    unsigned char close_use = 0;
    double close_nd = 0.0;
    EXPECT_EQ(kHasNoData,
              lerc_decode_4D(close_blob.data(),
                             static_cast<unsigned int>(close_blob.size()), 0,
                             nullptr, 2, 4, 4, 1, CApiDataType<std::int16_t>(),
                             close_dst.data(), &close_use, nullptr));
    EXPECT_EQ(kHasNoData,
              lerc_decode_4D(close_blob.data(),
                             static_cast<unsigned int>(close_blob.size()), 0,
                             nullptr, 2, 4, 4, 1, CApiDataType<std::int16_t>(),
                             close_dst.data(), nullptr, &close_nd));
    ASSERT_EQ(kOk,
              lerc_decode_4D(close_blob.data(),
                             static_cast<unsigned int>(close_blob.size()), 0,
                             nullptr, 2, 4, 4, 1, CApiDataType<std::int16_t>(),
                             close_dst.data(), &close_use, &close_nd));
    EXPECT_EQ(1, close_use);
    EXPECT_DOUBLE_EQ(5.0, close_nd);
    EXPECT_EQ(close_src, close_dst);
  }

  // DT_Byte minVal=1 (remaps below min) vs minVal=0 (lossless fallback).
  for (const unsigned char min_val :
       {static_cast<unsigned char>(1), static_cast<unsigned char>(0)}) {
    std::vector<unsigned char> byte_nd_src(32, min_val);
    byte_nd_src[0] = 250;
    byte_nd_src[3] = 10;
    const double nd_byte = 250.0;
    const std::vector<unsigned char> byte_nd_blob =
        Encode4DExact(byte_nd_src.data(), CApiDataType<unsigned char>(), 2, 4,
                      4, 1, 0, nullptr, 5.0, &use_nd_flag, &nd_byte);
    ASSERT_FALSE(byte_nd_blob.empty());
    std::vector<unsigned char> byte_nd_dst(32, 99);
    std::vector<unsigned char> byte_nd_mask(16, 0xAA);
    unsigned char dec_use = 0;
    double dec_nd = 0.0;
    ASSERT_EQ(kOk,
              lerc_decode_4D(byte_nd_blob.data(),
                             static_cast<unsigned int>(byte_nd_blob.size()), 1,
                             byte_nd_mask.data(), 2, 4, 4, 1,
                             CApiDataType<unsigned char>(), byte_nd_dst.data(),
                             &dec_use, &dec_nd));
    EXPECT_EQ(1, dec_use);
    EXPECT_DOUBLE_EQ(250.0, dec_nd);
    EXPECT_EQ(std::vector<unsigned char>(16, 1), byte_nd_mask);
    EXPECT_EQ(byte_nd_src, byte_nd_dst);
  }
}

TEST(LercCApiImplTest, FourDNoDataFloatDoubleAndNanHandling) {
  const unsigned char use_nd_flag = 1;
  constexpr float kFQNaN = std::numeric_limits<float>::quiet_NaN();

  // Out-of-range float noData value -> kWrongParam.
  {
    const std::vector<float> flt_src(16, 1.0F);
    unsigned int needed = 0;
    const double too_big = 1e100;
    EXPECT_EQ(kWrongParam,
              lerc_computeCompressedSize_4D(
                  flt_src.data(), CApiDataType<float>(), 1, 4, 4, 1, 0, nullptr,
                  0.1, &needed, &use_nd_flag, &too_big));
  }

  // Single NaN in nDepth=1 moves to mask 0.
  {
    std::vector<float> flt_nan_src(16, 3.5F);
    flt_nan_src[0] = kFQNaN;
    const std::vector<unsigned char> nan_blob =
        EncodeExactForVersion(flt_nan_src.data(), 6, CApiDataType<float>(), 1,
                              4, 4, 1, 0, nullptr, 0.1);
    ASSERT_FALSE(nan_blob.empty());
    std::vector<unsigned char> out_mask(16, 0xAA);
    std::vector<float> flt_nan_dst(16, -1.0F);
    ASSERT_EQ(kOk, lerc_decode(nan_blob.data(),
                               static_cast<unsigned int>(nan_blob.size()), 1,
                               out_mask.data(), 1, 4, 4, 1,
                               CApiDataType<float>(), flt_nan_dst.data()));
    EXPECT_EQ(0, out_mask[0]);
    EXPECT_FLOAT_EQ(0.0F, flt_nan_dst[0]);
    for (int i = 1; i < 16; ++i) {
      EXPECT_EQ(1, out_mask[i]);
      EXPECT_NEAR(3.5F, flt_nan_dst[i], 0.1F);
    }
  }

  // All-NaN float raster -> nValidPixels == 0, decoded mask/data zeroed,
  // dataRanges == [0, 0].
  {
    const std::vector<float> all_nan_src(16, kFQNaN);
    const std::vector<unsigned char> all_nan_blob =
        EncodeExactForVersion(all_nan_src.data(), 6, CApiDataType<float>(), 1,
                              4, 4, 1, 0, nullptr, 0.1);
    ASSERT_FALSE(all_nan_blob.empty());
    std::array<unsigned int, kInfoArrSize> all_nan_info{};
    ASSERT_EQ(kOk,
              lerc_getBlobInfo(all_nan_blob.data(),
                               static_cast<unsigned int>(all_nan_blob.size()),
                               all_nan_info.data(), nullptr,
                               static_cast<int>(kInfoArrSize), 0));
    EXPECT_EQ(0U, all_nan_info[Idx(InfoArrOrder::nValidPixels)]);
    std::vector<unsigned char> all_nan_mask(16, 0xAA);
    std::vector<float> all_nan_dst(16, -99.0F);
    ASSERT_EQ(kOk, lerc_decode(all_nan_blob.data(),
                               static_cast<unsigned int>(all_nan_blob.size()),
                               1, all_nan_mask.data(), 1, 4, 4, 1,
                               CApiDataType<float>(), all_nan_dst.data()));
    EXPECT_EQ(std::vector<unsigned char>(16, 0), all_nan_mask);
    EXPECT_EQ(std::vector<float>(16, 0.0F), all_nan_dst);
    double r_min = -1.0;
    double r_max = -1.0;
    ASSERT_EQ(kOk,
              lerc_getDataRanges(all_nan_blob.data(),
                                 static_cast<unsigned int>(all_nan_blob.size()),
                                 1, 1, &r_min, &r_max));
    EXPECT_DOUBLE_EQ(0.0, r_min);
    EXPECT_DOUBLE_EQ(0.0, r_max);
  }

  // Mixed NaN + explicit float noData value remapped cleanly.
  {
    std::vector<float> flt_nonint_src(32, 10.25F);
    flt_nonint_src[0] = kFQNaN;
    flt_nonint_src[2] = -99999.5F;
    flt_nonint_src[5] = 20.75F;
    const double nd_flt = -99999.5;
    const std::vector<unsigned char> flt_nonint_blob =
        Encode4DExact(flt_nonint_src.data(), CApiDataType<float>(), 2, 4, 4, 1,
                      0, nullptr, 0.5, &use_nd_flag, &nd_flt);
    ASSERT_FALSE(flt_nonint_blob.empty());
    std::vector<float> flt_nonint_dst(32, -1.0F);
    std::vector<unsigned char> flt_nonint_mask(16, 0xAA);
    unsigned char dec_use = 0;
    double dec_nd = 0.0;
    ASSERT_EQ(kOk,
              lerc_decode_4D(flt_nonint_blob.data(),
                             static_cast<unsigned int>(flt_nonint_blob.size()),
                             1, flt_nonint_mask.data(), 2, 4, 4, 1,
                             CApiDataType<float>(), flt_nonint_dst.data(),
                             &dec_use, &dec_nd));
    EXPECT_EQ(1, dec_use);
    EXPECT_DOUBLE_EQ(-99999.5, dec_nd);
    EXPECT_EQ(std::vector<unsigned char>(16, 1), flt_nonint_mask);
    EXPECT_FLOAT_EQ(-99999.5F, flt_nonint_dst[0]);
    EXPECT_FLOAT_EQ(-99999.5F, flt_nonint_dst[2]);
    EXPECT_NEAR(20.75F, flt_nonint_dst[5], 0.5F);
    for (int i = 1; i < 32; ++i) {
      if (i != 2 && i != 5) {
        EXPECT_NEAR(10.25F, flt_nonint_dst[i], 0.5F);
      }
    }
  }

  // Float lowIntLimit boundary (-8388607) forces lossless (maxZErrUsed == 0.5).
  {
    std::vector<float> flt_low_src(32, -8388607.0F);
    flt_low_src[0] = 50.0F;
    flt_low_src[5] = 0.0F;
    const double nd_50 = 50.0;
    const std::vector<unsigned char> flt_low_blob =
        Encode4DExact(flt_low_src.data(), CApiDataType<float>(), 2, 4, 4, 1, 0,
                      nullptr, 2.0, &use_nd_flag, &nd_50);
    ASSERT_FALSE(flt_low_blob.empty());
    std::array<double, kDataRangeArrSize> ranges{};
    ASSERT_EQ(kOk, lerc_getBlobInfo(
                       flt_low_blob.data(),
                       static_cast<unsigned int>(flt_low_blob.size()), nullptr,
                       ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
    EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
    std::vector<float> flt_low_dst(32, -1.0F);
    unsigned char low_use = 0;
    double low_nd = 0.0;
    ASSERT_EQ(kOk,
              lerc_decode_4D(flt_low_blob.data(),
                             static_cast<unsigned int>(flt_low_blob.size()), 0,
                             nullptr, 2, 4, 4, 1, CApiDataType<float>(),
                             flt_low_dst.data(), &low_use, &low_nd));
    EXPECT_EQ(1, low_use);
    EXPECT_DOUBLE_EQ(50.0, low_nd);
    EXPECT_EQ(flt_low_src, flt_low_dst);
  }

  // Fractional double close-to-range lossless fallback (maxZErr -> 0.0).
  {
    std::vector<double> dbl_close_src(32, 10.25);
    dbl_close_src[0] = 21.0;
    dbl_close_src[5] = 20.25;
    const double nd_close_dbl = 21.0;
    const std::vector<unsigned char> dbl_close_blob =
        Encode4DExact(dbl_close_src.data(), CApiDataType<double>(), 2, 4, 4, 1,
                      0, nullptr, 2.0, &use_nd_flag, &nd_close_dbl);
    ASSERT_FALSE(dbl_close_blob.empty());
    std::array<double, kDataRangeArrSize> ranges{};
    ASSERT_EQ(kOk,
              lerc_getBlobInfo(dbl_close_blob.data(),
                               static_cast<unsigned int>(dbl_close_blob.size()),
                               nullptr, ranges.data(), 0,
                               static_cast<int>(kDataRangeArrSize)));
    EXPECT_DOUBLE_EQ(0.0, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
    std::vector<double> dbl_close_dst(32, -1.0);
    unsigned char close_use = 0;
    double close_nd = 0.0;
    ASSERT_EQ(
        kOk, lerc_decode_4D(dbl_close_blob.data(),
                            static_cast<unsigned int>(dbl_close_blob.size()), 0,
                            nullptr, 2, 4, 4, 1, CApiDataType<double>(),
                            dbl_close_dst.data(), &close_use, &close_nd));
    EXPECT_EQ(1, close_use);
    EXPECT_DOUBLE_EQ(21.0, close_nd);
    EXPECT_EQ(dbl_close_src, dbl_close_dst);
  }

  // Double lowIntLimit boundary (-2^53 + 2 is even so Lerc::IsInt returns
  // true while FindNewNoDataBelowValidMin cannot step below -2^53) and
  // >32-bit integer double (bIsInt == 1).
  {
    std::vector<double> dbl_low_src(32, -9007199254740990.0);
    dbl_low_src[0] = 50.0;
    dbl_low_src[5] = 0.0;
    const double nd_50 = 50.0;
    const std::vector<unsigned char> dbl_low_blob =
        Encode4DExact(dbl_low_src.data(), CApiDataType<double>(), 2, 4, 4, 1, 0,
                      nullptr, 2.0, &use_nd_flag, &nd_50);
    ASSERT_FALSE(dbl_low_blob.empty());
    std::array<double, kDataRangeArrSize> ranges{};
    ASSERT_EQ(kOk, lerc_getBlobInfo(
                       dbl_low_blob.data(),
                       static_cast<unsigned int>(dbl_low_blob.size()), nullptr,
                       ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
    EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
    std::vector<double> dbl_low_dst(32, -1.0);
    unsigned char dbl_low_use = 0;
    double dbl_low_nd = 0.0;
    ASSERT_EQ(kOk,
              lerc_decode_4D(dbl_low_blob.data(),
                             static_cast<unsigned int>(dbl_low_blob.size()), 0,
                             nullptr, 2, 4, 4, 1, CApiDataType<double>(),
                             dbl_low_dst.data(), &dbl_low_use, &dbl_low_nd));
    EXPECT_EQ(1, dbl_low_use);
    EXPECT_DOUBLE_EQ(50.0, dbl_low_nd);
    EXPECT_EQ(dbl_low_src, dbl_low_dst);

    std::vector<double> big_int_dbl(16, 1e10);
    big_int_dbl[3] = 1e10 + 42.0;
    const std::vector<unsigned char> big_dbl_blob =
        EncodeExactForVersion(big_int_dbl.data(), 6, CApiDataType<double>(), 1,
                              4, 4, 1, 0, nullptr, 0.1);
    ASSERT_FALSE(big_dbl_blob.empty());
    ASSERT_EQ(kOk, lerc_getBlobInfo(
                       big_dbl_blob.data(),
                       static_cast<unsigned int>(big_dbl_blob.size()), nullptr,
                       ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
    EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
    std::vector<double> big_dbl_dst(16, 0.0);
    ASSERT_EQ(kOk, lerc_decode(big_dbl_blob.data(),
                               static_cast<unsigned int>(big_dbl_blob.size()),
                               0, nullptr, 1, 4, 4, 1, CApiDataType<double>(),
                               big_dbl_dst.data()));
    EXPECT_EQ(big_int_dbl, big_dbl_dst);
  }
}

TEST(LercCApiImplTest, Version5NanMaskPromotionAndReplacement) {
  constexpr float kQNaN = std::numeric_limits<float>::quiet_NaN();
  std::vector<float> src_b0_nan(32, 10.0F);
  src_b0_nan[0] = kQNaN;
  src_b0_nan[17] = 15.0F;
  const std::vector<unsigned char> v5_flt_blob = EncodeExactForVersion(
      src_b0_nan.data(), /*version=*/5, CApiDataType<float>(), 1, 4, 4, 2, 0,
      nullptr, 0.01);
  ASSERT_FALSE(v5_flt_blob.empty());
  std::array<unsigned int, kInfoArrSize> info{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(v5_flt_blob.data(),
                                  static_cast<unsigned int>(v5_flt_blob.size()),
                                  info.data(), nullptr,
                                  static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(2U, info[Idx(InfoArrOrder::nMasks)]);
  std::vector<float> flt_dst(32, -1.0F);
  std::vector<unsigned char> out_masks(32, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(v5_flt_blob.data(),
                             static_cast<unsigned int>(v5_flt_blob.size()), 2,
                             out_masks.data(), 1, 4, 4, 2,
                             CApiDataType<float>(), flt_dst.data()));
  EXPECT_EQ(0, out_masks[0]);
  EXPECT_FLOAT_EQ(0.0F, flt_dst[0]);
  for (int k = 1; k < 16; ++k) {
    EXPECT_EQ(1, out_masks[k]);
    EXPECT_NEAR(10.0F, flt_dst[k], 0.01F);
  }
  for (int k = 0; k < 16; ++k) {
    EXPECT_EQ(1, out_masks[16 + k]);
    EXPECT_NEAR(src_b0_nan[16 + k], flt_dst[16 + k], 0.01F);
  }

  constexpr double kDQNaN = std::numeric_limits<double>::quiet_NaN();
  std::vector<double> v5_dbl_src(64, 5.0);
  v5_dbl_src[32 + 0] = kDQNaN;
  v5_dbl_src[32 + 1] = kDQNaN;  // Band 1 pixel 0 all-NaN -> mask 0
  v5_dbl_src[32 + 2] = kDQNaN;
  v5_dbl_src[32 + 3] = 9.5;  // Band 1 pixel 1 mixed NaN -> -DBL_MAX in v5
  const std::vector<unsigned char> v5_dbl_blob = EncodeExactForVersion(
      v5_dbl_src.data(), /*version=*/5, CApiDataType<double>(), 2, 4, 4, 2, 0,
      nullptr, 0.0);
  ASSERT_FALSE(v5_dbl_blob.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(v5_dbl_blob.data(),
                                  static_cast<unsigned int>(v5_dbl_blob.size()),
                                  info.data(), nullptr,
                                  static_cast<int>(kInfoArrSize), 0));
  EXPECT_EQ(2U, info[Idx(InfoArrOrder::nMasks)]);
  std::fill(out_masks.begin(), out_masks.end(), 0xAA);
  std::vector<double> dbl_dst(64, -1.0);
  ASSERT_EQ(kOk, lerc_decode(v5_dbl_blob.data(),
                             static_cast<unsigned int>(v5_dbl_blob.size()), 2,
                             out_masks.data(), 2, 4, 4, 2,
                             CApiDataType<double>(), dbl_dst.data()));
  for (int k = 0; k < 16; ++k) {
    EXPECT_EQ(1, out_masks[k]);
    EXPECT_DOUBLE_EQ(5.0, dbl_dst[(k * 2) + 0]);
    EXPECT_DOUBLE_EQ(5.0, dbl_dst[(k * 2) + 1]);
  }
  EXPECT_EQ(0, out_masks[16 + 0]);
  EXPECT_DOUBLE_EQ(0.0, dbl_dst[32 + 0]);
  EXPECT_DOUBLE_EQ(0.0, dbl_dst[32 + 1]);
  EXPECT_EQ(1, out_masks[16 + 1]);
  EXPECT_DOUBLE_EQ(-std::numeric_limits<double>::max(), dbl_dst[32 + 2]);
  EXPECT_DOUBLE_EQ(9.5, dbl_dst[32 + 3]);
  for (int k = 2; k < 16; ++k) {
    EXPECT_EQ(1, out_masks[16 + k]);
    EXPECT_DOUBLE_EQ(5.0, dbl_dst[32 + (k * 2) + 0]);
    EXPECT_DOUBLE_EQ(5.0, dbl_dst[32 + (k * 2) + 1]);
  }
}

TEST(LercCApiImplTest, FplLosslessFloatDoublePredictorsAndHuffmanModes) {
  // Single-band v6 lossless float/double round-trips targeting FPL
  // (IEM_DeltaDeltaHuffman): all 3 predictors + 4 HuffmanFirstByte modes.
  // TODO: Add multi-band nDepth > 1 v6 lossless FPL test once
  // ComputeHuffmanCodesFlt clears stale m_buffers.
  unsigned int observed_predictor_mask = 0;
  unsigned int observed_huffman_mask = 0;
  auto record_modes = [&](const std::optional<FplWireModes>& modes) {
    if (modes.has_value()) {
      observed_predictor_mask |= (1U << modes->predictor_code);
      observed_huffman_mask |= modes->huffman_mode_mask;
    }
  };

  // 1. Non-integer stepped float/double plateaus -> triggers FPL
  // PREDICTOR_DELTA1 + HUFFMAN_RLE / HUFFMAN_PACKBITS cleanly even under MSan.
  {
    constexpr int kCols = 64;
    constexpr int kRows = 64;
    std::vector<float> stepped_f(static_cast<std::size_t>(kCols) * kRows);
    std::vector<double> stepped_d(static_cast<std::size_t>(kCols) * kRows);
    for (int r = 0; r < kRows; ++r) {
      const double row_base = static_cast<double>(r / 4) * 16.0;
      for (int c = 0; c < kCols; ++c) {
        const double val = 1000.25 + row_base + static_cast<double>(c / 4);
        stepped_f[(r * kCols) + c] = static_cast<float>(val);
        stepped_d[(r * kCols) + c] = val;
      }
    }
    record_modes(ExpectFplRoundTrip<float>(stepped_f, 1, kCols, kRows));
    record_modes(ExpectFplRoundTrip<double>(stepped_d, 1, kCols, kRows));
  }

  // 2. Column-constant profile -> PREDICTOR_ROWS_COLS; low mantissa noise ->
  // HUFFMAN_NO_ENCODING.
  {
    constexpr int kCols = 128;
    constexpr int kRows = 64;
    std::vector<float> col_f(static_cast<std::size_t>(kCols) * kRows);
    std::vector<double> col_d(static_cast<std::size_t>(kCols) * kRows);
    for (int r = 0; r < kRows; ++r) {
      for (int c = 0; c < kCols; ++c) {
        const double val =
            (static_cast<double>((c * 131) % 29) * 0.25) + 100.25;
        col_f[(r * kCols) + c] = static_cast<float>(val);
        col_d[(r * kCols) + c] = val;
      }
    }
    record_modes(ExpectFplRoundTrip<float>(col_f, 1, kCols, kRows));
    record_modes(ExpectFplRoundTrip<double>(col_d, 1, kCols, kRows));

    // 1D row-linear ramp with irregular row offsets in [1024, 1088) (constant
    // IEEE exponent) -> PREDICTOR_DELTA1 + HUFFMAN_PACKBITS/RLE (MSan-safe).
    std::vector<float> delta1_msan_f(static_cast<std::size_t>(kCols) * kRows);
    for (int r = 0; r < kRows; ++r) {
      const float row_base =
          1024.0F + (static_cast<float>((r * 37) % 71) * 0.25F);
      for (int c = 0; c < kCols; ++c) {
        delta1_msan_f[(r * kCols) + c] =
            row_base + (static_cast<float>(c) * 0.25F);
      }
    }
    record_modes(ExpectFplRoundTrip<float>(delta1_msan_f, 1, kCols, kRows));

    // Low mantissa randomness with constant high exponent/sign -> exercises
    // HUFFMAN_NO_ENCODING on incompressible low planes inside FPL.
    std::vector<float> low_noise_f(static_cast<std::size_t>(kCols) * kRows);
    std::uint32_t rng = 0x9E3779B9U;
    for (int r = 0; r < kRows; ++r) {
      for (int c = 0; c < kCols; ++c) {
        rng = (rng * 1664525U) + 1013904223U;
        const std::uint32_t bits = 0x3F800000U | ((rng >> 20) & 0x0FFU);
        low_noise_f[(r * kCols) + c] = std::bit_cast<float>(bits);
      }
    }
    record_modes(ExpectFplRoundTrip<float>(low_noise_f, 1, kCols, kRows));
  }

#if !defined(MEMORY_SANITIZER)
  // TODO: HUFFMAN_NORMAL allocates with malloc() and skips
  // zero-initializing trailing decode-LUT read-ahead padding bytes, which trips
  // MSan in Lerc2::ComputeChecksumFletcher32.
  {
    const std::array<float, 8> special_vals = {0.0F,   -0.0F,  1.0F,   -42.5F,
                                               1e-42F, 3.125F, -0.25F, 1e-40F};
    std::vector<float> special_f(std::size_t{64} * 64 * 2);
    for (int r = 0; r < 64; ++r) {
      for (int c = 0; c < 64; ++c) {
        const int pix = (r * 64) + c;
        special_f[(pix * 2) + 0] = special_vals[(r / 4) % 8];
        special_f[(pix * 2) + 1] = special_vals[((r + c) / 4) % 8];
      }
    }
    record_modes(ExpectFplRoundTrip<float>(special_f, 2, 64, 64));

    constexpr int kCols = 128;
    constexpr int kRows = 200;
    // Pseudo-random discrete values -> PREDICTOR_NONE + HUFFMAN_NORMAL.
    std::vector<float> noisy_f(static_cast<std::size_t>(kCols) * kRows);
    std::vector<double> noisy_d(static_cast<std::size_t>(kCols) * kRows);
    std::vector<float> delta1_f(static_cast<std::size_t>(kCols) * kRows);
    std::vector<double> delta1_d(static_cast<std::size_t>(kCols) * kRows);
    for (int r = 0; r < kRows; ++r) {
      const double row_base = static_cast<double>((r * 97) % 131) * 1.5;
      for (int c = 0; c < kCols; ++c) {
        const int idx = (r * kCols) + c;
        const double v =
            (static_cast<double>(((r * 131) + (c * 977)) % 17) * 0.25) + 0.125;
        noisy_f[idx] = static_cast<float>(v);
        noisy_d[idx] = v;
        const double d = row_base + static_cast<double>(c) + 0.25;
        delta1_f[idx] = static_cast<float>(d);
        delta1_d[idx] = d;
      }
    }
    record_modes(ExpectFplRoundTrip<float>(noisy_f, 1, kCols, kRows));
    record_modes(ExpectFplRoundTrip<double>(noisy_d, 1, kCols, kRows));
    record_modes(ExpectFplRoundTrip<float>(delta1_f, 1, kCols, kRows));
    record_modes(ExpectFplRoundTrip<double>(delta1_d, 1, kCols, kRows));
  }
  EXPECT_NE(0U, observed_predictor_mask & (1U << 0));  // PREDICTOR_NONE
  EXPECT_NE(0U, observed_huffman_mask & (1U << 0));    // HUFFMAN_NORMAL
#endif
  EXPECT_NE(0U, observed_predictor_mask & (1U << 1));  // PREDICTOR_DELTA1
  EXPECT_NE(0U, observed_predictor_mask & (1U << 2));  // PREDICTOR_ROWS_COLS
  EXPECT_NE(0U, observed_huffman_mask & (1U << 1));    // HUFFMAN_RLE
  EXPECT_NE(0U, observed_huffman_mask & (1U << 2));    // HUFFMAN_NO_ENCODING
  EXPECT_NE(0U, observed_huffman_mask & (1U << 3));    // HUFFMAN_PACKBITS
}

TEST(LercCApiImplTest, EightBitHuffmanAndDeepTreeModes) {
  // 1. DT_Byte 24x24x3 skewed uncorrelated (IEM_Huffman all-valid & masked).
  for (const bool with_mask : {false, true}) {
    constexpr int kCols = 24;
    constexpr int kRows = 24;
    std::vector<unsigned char> src(static_cast<std::size_t>(kRows) * kCols * 3,
                                   7);
    for (int i = 0; i < kRows * kCols * 3; i += 29) {
      src[i] = static_cast<unsigned char>((i * 53) % 250);
    }
    std::vector<unsigned char> mask(static_cast<std::size_t>(kRows) * kCols, 1);
    if (with_mask) {
      mask[24] = 0;
      mask[(10 * kCols) + 10] = 0;
    }
    const std::vector<unsigned char> blob = EncodeExactForVersion(
        src.data(), 6, CApiDataType<unsigned char>(), 3, kCols, kRows, 1,
        with_mask ? 1 : 0, with_mask ? mask.data() : nullptr, 0.5);
    ASSERT_FALSE(blob.empty());
    const std::optional<std::size_t> flag_off =
        Lerc2PayloadFlagOffset<unsigned char>(blob, /*version=*/6, 3);
    ASSERT_TRUE(flag_off.has_value());
    ASSERT_LT(*flag_off + 1U, blob.size());
    EXPECT_EQ(0U, blob[*flag_off]);
    EXPECT_EQ(2U, blob[*flag_off + 1U]);  // IEM_Huffman
    std::vector<unsigned char> dst(src.size(), 99);
    std::vector<unsigned char> out_m(mask.size(), 0xAA);
    ASSERT_EQ(kOk,
              lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()),
                          with_mask ? 1 : 0, with_mask ? out_m.data() : nullptr,
                          3, kCols, kRows, 1, CApiDataType<unsigned char>(),
                          dst.data()));
    for (int k = 0; k < kRows * kCols; ++k) {
      if (!with_mask || mask[k] != 0) {
        if (with_mask) {
          EXPECT_EQ(1, out_m[k]);
        }
        for (int d = 0; d < 3; ++d) {
          EXPECT_EQ(src[(k * 3) + d], dst[(k * 3) + d]);
        }
      } else {
        EXPECT_EQ(0, out_m[k]);
        for (int d = 0; d < 3; ++d) {
          EXPECT_EQ(0, dst[(k * 3) + d]);
        }
      }
    }
  }

  // 2. 42x38 Fibonacci frequency histogram (15 symbols with code length > 12
  // bits -> exercises Huffman deep-tree LUT fallback and ClearTree).
  {
    constexpr int kCols = 42;
    constexpr int kRows = 38;
    constexpr std::array<int, 15> kFib = {1,  1,  2,  3,   5,   8,   13, 21,
                                          34, 55, 89, 144, 233, 377, 610};
    std::vector<unsigned char> fib_src;
    fib_src.reserve(static_cast<std::size_t>(kCols) * kRows);
    for (int sym = 0; sym < 15; ++sym) {
      fib_src.insert(fib_src.end(), kFib[sym],
                     static_cast<unsigned char>(sym * 17));
    }
    ASSERT_EQ(fib_src.size(), static_cast<std::size_t>(kCols * kRows));
    std::uint32_t rng = 0x13579BDFU;
    for (std::size_t i = fib_src.size() - 1; i > 0; --i) {
      rng = (rng * 1664525U) + 1013904223U;
      std::swap(fib_src[i], fib_src[rng % (i + 1U)]);
    }
    const std::vector<unsigned char> fib_blob =
        EncodeExactForVersion(fib_src.data(), 6, CApiDataType<unsigned char>(),
                              1, kCols, kRows, 1, 0, nullptr, 0.5);
    ASSERT_FALSE(fib_blob.empty());
    EXPECT_LT(fib_blob.size(), fib_src.size());
    const std::optional<std::size_t> flag_off =
        Lerc2PayloadFlagOffset<unsigned char>(fib_blob, /*version=*/6, 1);
    ASSERT_TRUE(flag_off.has_value());
    ASSERT_LT(*flag_off + 1U, fib_blob.size());
    EXPECT_EQ(0U, fib_blob[*flag_off]);
    EXPECT_EQ(2U, fib_blob[*flag_off + 1U]);  // IEM_Huffman
    std::vector<unsigned char> fib_dst(fib_src.size(), 255);
    ASSERT_EQ(kOk, lerc_decode(fib_blob.data(),
                               static_cast<unsigned int>(fib_blob.size()), 0,
                               nullptr, 1, kCols, kRows, 1,
                               CApiDataType<unsigned char>(), fib_dst.data()));
    EXPECT_EQ(fib_src, fib_dst);
  }

  // 3. DT_Char smooth 2D ramp -> IEM_DeltaHuffman (v3 & v6, all-valid &
  // masked).
  for (const bool with_mask : {false, true}) {
    for (const int ver : {3, 6}) {
      constexpr int kCols = 24;
      constexpr int kRows = 24;
      std::vector<signed char> src(static_cast<std::size_t>(kRows) * kCols);
      for (int r = 0; r < kRows; ++r) {
        for (int c = 0; c < kCols; ++c) {
          src[(r * kCols) + c] =
              static_cast<signed char>(-60 + (r * 2) + (c * 3));
        }
      }
      std::vector<unsigned char> mask(static_cast<std::size_t>(kRows) * kCols,
                                      1);
      if (with_mask) {
        mask[std::size_t{5} * kCols] = 0;
        mask[(12 * kCols) + 12] = 0;
      }
      const std::vector<unsigned char> blob = EncodeExactForVersion(
          src.data(), ver, CApiDataType<signed char>(), 1, kCols, kRows, 1,
          with_mask ? 1 : 0, with_mask ? mask.data() : nullptr, 0.5);
      ASSERT_FALSE(blob.empty());
      const std::optional<std::size_t> flag_off =
          Lerc2PayloadFlagOffset<signed char>(blob, ver, 1);
      ASSERT_TRUE(flag_off.has_value());
      ASSERT_LT(*flag_off + 1U, blob.size());
      EXPECT_EQ(0U, blob[*flag_off]);
      EXPECT_EQ(1U, blob[*flag_off + 1U]);  // IEM_DeltaHuffman
      std::vector<signed char> dst(src.size(), 99);
      std::vector<unsigned char> out_m(mask.size(), 0xAA);
      ASSERT_EQ(kOk,
                lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()),
                            with_mask ? 1 : 0,
                            with_mask ? out_m.data() : nullptr, 1, kCols, kRows,
                            1, CApiDataType<signed char>(), dst.data()));
      if (with_mask) {
        EXPECT_EQ(mask, out_m);
      }
      for (int k = 0; k < kRows * kCols; ++k) {
        if (!with_mask || mask[k] != 0) {
          EXPECT_EQ(src[k], dst[k]);
        } else {
          EXPECT_EQ(0, dst[k]);
        }
      }
    }
  }
}

TEST(LercCApiImplTest, BitStuffLutAcrossVersions2To6) {
  // BEM_BitStuffLUT: repeated background + sparse large spikes (v3 & v6).
  std::vector<unsigned int> lut_src(256, 100U);
  lut_src[1] = 1000000U;
  lut_src[35] = 2000000U;
  lut_src[153] = 3000000U;
  for (const int ver : {3, 6}) {
    const std::vector<unsigned char> blob =
        EncodeExactForVersion(lut_src.data(), ver, CApiDataType<unsigned int>(),
                              1, 16, 16, 1, 0, nullptr, 0.5);
    ASSERT_FALSE(blob.empty());
    const std::optional<std::size_t> flag_off =
        Lerc2PayloadFlagOffset<unsigned int>(blob, ver, 1);
    ASSERT_TRUE(flag_off.has_value());
    EXPECT_EQ(0U, blob[*flag_off]);
    const std::optional<ParsedLerc2IntTile> tile0 = ParseLerc2SimpleIntTile(
        blob, *flag_off + 1U, ver, static_cast<int>(DataType::dt_uint));
    ASSERT_TRUE(tile0.has_value());
    ASSERT_TRUE(tile0->num_bits_byte.has_value());
    EXPECT_NE(0U, *tile0->num_bits_byte & kBitStufferLutFlag);

    std::vector<unsigned int> dst(256, 999U);
    ASSERT_EQ(
        kOk, lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()), 0,
                         nullptr, 1, 16, 16, 1, CApiDataType<unsigned int>(),
                         dst.data()));
    EXPECT_EQ(lut_src, dst);
  }

  // Version 2 BEM_BitStuffLUT (9x8 masked DT_UInt with 9 distinct non-repeating
  // mask bytes -> 13B RLE and min=100000U -> 4B offset so
  // BitStuff_Before_Lerc2v3 sits on 4-byte-aligned offsets 84 and 88).
  {
    constexpr int kCols = 8;
    constexpr int kRows = 9;
    std::vector<unsigned int> v2_lut_src(
        static_cast<std::size_t>(kCols) * kRows, 100000U);
    v2_lut_src[1] = 100000U + 0x02000000U;
    std::vector<unsigned char> v2_lut_mask(
        static_cast<std::size_t>(kCols) * kRows, 1);
    for (int r = 0; r < kRows; ++r) {
      v2_lut_mask[(r * kCols) + (r % kCols)] = 0;
    }
    const std::vector<unsigned char> v2_lut_blob = EncodeVersion2WithHeadroom(
        v2_lut_src.data(), CApiDataType<unsigned int>(), 1, kCols, kRows, 1, 1,
        v2_lut_mask.data(), 0.5);
    ASSERT_FALSE(v2_lut_blob.empty());
    const std::optional<std::size_t> flag_off =
        Lerc2PayloadFlagOffset<unsigned int>(v2_lut_blob, /*version=*/2, 1);
    ASSERT_TRUE(flag_off.has_value());
    EXPECT_EQ(0U, v2_lut_blob[*flag_off]);
    const std::optional<ParsedLerc2IntTile> tile0 =
        ParseLerc2SimpleIntTile(v2_lut_blob, *flag_off + 1U, /*version=*/2,
                                static_cast<int>(DataType::dt_uint));
    ASSERT_TRUE(tile0.has_value());
    ASSERT_TRUE(tile0->num_bits_byte.has_value());
    EXPECT_NE(0U, *tile0->num_bits_byte & kBitStufferLutFlag);

    std::vector<unsigned int> v2_lut_dst(
        static_cast<std::size_t>(kCols) * kRows, 999U);
    std::vector<unsigned char> v2_lut_out_mask(
        static_cast<std::size_t>(kCols) * kRows, 0xAA);
    ASSERT_EQ(kOk,
              lerc_decode(v2_lut_blob.data(),
                          static_cast<unsigned int>(v2_lut_blob.size()), 1,
                          v2_lut_out_mask.data(), 1, kCols, kRows, 1,
                          CApiDataType<unsigned int>(), v2_lut_dst.data()));
    EXPECT_EQ(v2_lut_mask, v2_lut_out_mask);
    for (int i = 0; i < kCols * kRows; ++i) {
      EXPECT_EQ(v2_lut_mask[i] != 0 ? v2_lut_src[i] : 0U, v2_lut_dst[i]);
    }
  }
}

TEST(LercCApiImplTest, LongRleMaskOneSweepRawBinaryAndMicroBlockDoubling) {
  // 1. Long RLE mask (repeat & literal runs across byte boundaries).
  {
    constexpr int kCols = 256;
    constexpr int kRows = 64;
    std::vector<unsigned char> src(static_cast<std::size_t>(kCols) * kRows, 11);
    std::vector<unsigned char> mask(static_cast<std::size_t>(kCols) * kRows, 1);
    // First 6400 pixels all invalid (800 zero bytes in BitMask -> repeat run),
    // next 2048 pixels alternating -> literal run, last pixel invalid.
    std::fill(mask.begin(), mask.begin() + 6400, 0);
    for (int k = 6400; k < 8448; ++k) {
      mask[k] = static_cast<unsigned char>((k & 3) == 0 ? 1 : 0);
      src[k] = static_cast<unsigned char>(k % 17);
    }
    mask.back() = 0;
    const std::vector<unsigned char> blob =
        EncodeExactForVersion(src.data(), 6, CApiDataType<unsigned char>(), 1,
                              kCols, kRows, 1, 1, mask.data(), 0.5);
    ASSERT_FALSE(blob.empty());
    ASSERT_GT(blob.size(), kLerc2V6HeaderBytes + sizeof(int));
    const int num_bytes_mask = ReadPod<int>(blob, kLerc2V6HeaderBytes);
    EXPECT_GT(num_bytes_mask, 0);
    EXPECT_LT(num_bytes_mask, (kCols * kRows) / 8);

    std::vector<unsigned char> dst(src.size(), 99);
    std::vector<unsigned char> out_mask(mask.size(), 0xAA);
    ASSERT_EQ(
        kOk, lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()), 1,
                         out_mask.data(), 1, kCols, kRows, 1,
                         CApiDataType<unsigned char>(), dst.data()));
    EXPECT_EQ(mask, out_mask);
    for (std::size_t k = 0; k < src.size(); ++k) {
      EXPECT_EQ(mask[k] != 0 ? src[k] : static_cast<unsigned char>(0), dst[k]);
    }
  }

  // 2. WriteDataOneSweep (21x17 masked high-entropy double, v5).
  {
    std::vector<double> onesweep_src(std::size_t{21} * 17);
    std::uint64_t state = 0x9E3779B97F4A7C15ULL;
    for (double& v : onesweep_src) {
      state ^= state << 13;
      state ^= state >> 7;
      state ^= state << 17;
      v = static_cast<double>(state & 0xFFFFFFFFULL) * 1.1234567890123;
    }
    std::vector<unsigned char> mask(std::size_t{21} * 17, 1);
    mask[0] = 0;
    const std::vector<unsigned char> blob =
        EncodeExactForVersion(onesweep_src.data(), 5, CApiDataType<double>(), 1,
                              17, 21, 1, 1, mask.data(), 0.0);
    ASSERT_FALSE(blob.empty());
    const std::optional<std::size_t> os_flag_off =
        Lerc2PayloadFlagOffset<double>(blob, /*version=*/5, 1);
    ASSERT_TRUE(os_flag_off.has_value());
    EXPECT_EQ(1U, blob[*os_flag_off]);  // writeDataOneSweep == 1
    EXPECT_EQ(*os_flag_off + 1U + (356U * sizeof(double)), blob.size());
    std::vector<double> dst(onesweep_src.size(), -999.0);
    std::vector<unsigned char> out_m(mask.size(), 0xAA);
    EXPECT_EQ(
        kWrongParam,
        lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()), 0,
                    nullptr, 1, 17, 21, 1, CApiDataType<double>(), dst.data()));
    ASSERT_EQ(
        kOk, lerc_decode(blob.data(), static_cast<unsigned int>(blob.size()), 1,
                         out_m.data(), 1, 17, 21, 1, CApiDataType<double>(),
                         dst.data()));
    EXPECT_EQ(0, out_m[0]);
    EXPECT_DOUBLE_EQ(0.0, dst[0]);
    for (std::size_t k = 1; k < onesweep_src.size(); ++k) {
      EXPECT_EQ(1, out_m[k]);
      EXPECT_DOUBLE_EQ(onesweep_src[k], dst[k]);
    }
  }

  // 3. 8x16 sparse Byte triggers BEM_RawBinary on right tile.
  {
    std::vector<unsigned char> rb_mask(128, 0);
    for (int r = 0; r < 8; ++r) {
      for (int c = 0; c < 8; ++c) {
        rb_mask[(r * 16) + c] = 1;
      }
    }
    rb_mask[8] = 1;
    rb_mask[9] = 1;
    std::vector<unsigned char> rb_src(128, 0);
    rb_src[8] = 17;
    rb_src[9] = 240;
    const std::vector<unsigned char> rb_blob =
        EncodeExactForVersion(rb_src.data(), 6, CApiDataType<unsigned char>(),
                              1, 16, 8, 1, 1, rb_mask.data(), 0.5);
    ASSERT_FALSE(rb_blob.empty());
    const std::optional<std::size_t> flag_off =
        Lerc2PayloadFlagOffset<unsigned char>(rb_blob, /*version=*/6, 1);
    ASSERT_TRUE(flag_off.has_value());
    ASSERT_LT(*flag_off + 5U, rb_blob.size());
    EXPECT_EQ(0U, rb_blob[*flag_off]);            // writeDataOneSweep == 0
    EXPECT_EQ(0U, rb_blob[*flag_off + 1U]);       // IEM_Tiling
    EXPECT_EQ(2U, rb_blob[*flag_off + 2U]);       // Tile 0 const 0
    EXPECT_EQ(0U, rb_blob[*flag_off + 3U] & 3U);  // Tile 1 BEM_RawBinary
    EXPECT_EQ(17U, rb_blob[*flag_off + 4U]);
    EXPECT_EQ(240U, rb_blob[*flag_off + 5U]);

    std::vector<unsigned char> rb_dst(128, 0xFF);
    std::vector<unsigned char> rb_out_mask(128, 0xAA);
    ASSERT_EQ(kOk, lerc_decode(rb_blob.data(),
                               static_cast<unsigned int>(rb_blob.size()), 1,
                               rb_out_mask.data(), 1, 16, 8, 1,
                               CApiDataType<unsigned char>(), rb_dst.data()));
    EXPECT_EQ(rb_mask, rb_out_mask);
    for (std::size_t k = 0; k < 128; ++k) {
      EXPECT_EQ(rb_mask[k] != 0 ? rb_src[k] : static_cast<unsigned char>(0),
                rb_dst[k]);
    }
  }

  // 4. 32x32 uint16 plateaus -> microBlockSize doubles 8 -> 16.
  {
    std::vector<std::uint16_t> mb_src(std::size_t{32} * 32, 10);
    for (int r = 16; r < 32; ++r) {
      for (int c = 0; c < 16; ++c) {
        mb_src[(r * 32) + c] = 20;
      }
      for (int c = 16; c < 32; ++c) {
        mb_src[(r * 32) + c] = 30;
      }
    }
    const std::vector<unsigned char> mb_blob =
        EncodeExactForVersion(mb_src.data(), 6, CApiDataType<std::uint16_t>(),
                              1, 32, 32, 1, 0, nullptr, 0.5);
    ASSERT_FALSE(mb_blob.empty());
    ASSERT_GT(mb_blob.size(), kLerc2MicroBlockSizeOffset + sizeof(int));
    EXPECT_EQ(16, ReadPod<int>(mb_blob, kLerc2MicroBlockSizeOffset));
    std::vector<std::uint16_t> mb_dst(mb_src.size(), 999);
    ASSERT_EQ(kOk, lerc_decode(mb_blob.data(),
                               static_cast<unsigned int>(mb_blob.size()), 0,
                               nullptr, 1, 32, 32, 1,
                               CApiDataType<std::uint16_t>(), mb_dst.data()));
    EXPECT_EQ(mb_src, mb_dst);
  }
}

TEST(LercCApiImplTest, BitPlaneCompressionDropThresholds) {
  constexpr int kRows = 80;
  constexpr int kCols = 80;
  std::vector<unsigned int> udata(static_cast<std::size_t>(kRows) * kCols);
  std::vector<int> sdata(static_cast<std::size_t>(kRows) * kCols);
  std::uint32_t rng = 0x12345678U;
  for (int r = 0; r < kRows; ++r) {
    for (int c = 0; c < kCols; ++c) {
      rng = (rng * 1664525U) + 1013904223U;
      const unsigned int noise = (rng >> 28) & 0xFU;
      udata[(r * kCols) + c] = static_cast<unsigned int>((r + c) << 5) | noise;
      sdata[(r * kCols) + c] = ((r + c - 40) * 32) + static_cast<int>(noise);
    }
  }
  const std::vector<unsigned char> bu =
      EncodeExactForVersion(udata.data(), 6, CApiDataType<unsigned int>(), 1,
                            kCols, kRows, 1, 0, nullptr, 777.0);
  ASSERT_FALSE(bu.empty());
  std::array<double, kDataRangeArrSize> ranges{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     bu.data(), static_cast<unsigned int>(bu.size()), nullptr,
                     ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
  const double u_err = ranges[Idx(DataRangeArrOrder::maxZErrUsed)];
  EXPECT_GT(u_err, 0.5);
  std::vector<unsigned int> u_dst(udata.size(), 0U);
  ASSERT_EQ(kOk, lerc_decode(bu.data(), static_cast<unsigned int>(bu.size()), 0,
                             nullptr, 1, kCols, kRows, 1,
                             CApiDataType<unsigned int>(), u_dst.data()));
  for (std::size_t i = 0; i < udata.size(); ++i) {
    EXPECT_LE(
        std::abs(static_cast<double>(udata[i]) - static_cast<double>(u_dst[i])),
        u_err);
  }

  const std::vector<unsigned char> bs =
      EncodeExactForVersion(sdata.data(), 6, CApiDataType<int>(), 1, kCols,
                            kRows, 1, 0, nullptr, 777.0);
  ASSERT_FALSE(bs.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     bs.data(), static_cast<unsigned int>(bs.size()), nullptr,
                     ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
  const double s_err = ranges[Idx(DataRangeArrOrder::maxZErrUsed)];
  EXPECT_GT(s_err, 0.5);
  std::vector<int> s_dst(sdata.size(), 0);
  ASSERT_EQ(kOk, lerc_decode(bs.data(), static_cast<unsigned int>(bs.size()), 0,
                             nullptr, 1, kCols, kRows, 1, CApiDataType<int>(),
                             s_dst.data()));
  for (std::size_t i = 0; i < sdata.size(); ++i) {
    EXPECT_LE(
        std::abs(static_cast<double>(sdata[i]) - static_cast<double>(s_dst[i])),
        s_err);
  }

  // Masked 80x80 (nDepth=1) exercises TryBitPlaneCompression general masked
  // loop for both signed int and unsigned int.
  std::vector<unsigned char> bp_mask(static_cast<std::size_t>(kRows) * kCols,
                                     1);
  for (int k = 0; k < kRows * kCols; k += 19) {
    bp_mask[k] = 0;
  }
  const std::vector<unsigned char> bu_m =
      EncodeExactForVersion(udata.data(), 6, CApiDataType<unsigned int>(), 1,
                            kCols, kRows, 1, 1, bp_mask.data(), 777.0);
  ASSERT_FALSE(bu_m.empty());
  ASSERT_EQ(
      kOk, lerc_getBlobInfo(bu_m.data(), static_cast<unsigned int>(bu_m.size()),
                            nullptr, ranges.data(), 0,
                            static_cast<int>(kDataRangeArrSize)));
  const double um_err = ranges[Idx(DataRangeArrOrder::maxZErrUsed)];
  EXPECT_GT(um_err, 0.5);
  std::vector<unsigned int> um_dst(udata.size(), 99U);
  std::vector<unsigned char> um_out_m(bp_mask.size(), 0xAA);
  ASSERT_EQ(kOk,
            lerc_decode(bu_m.data(), static_cast<unsigned int>(bu_m.size()), 1,
                        um_out_m.data(), 1, kCols, kRows, 1,
                        CApiDataType<unsigned int>(), um_dst.data()));
  EXPECT_EQ(bp_mask, um_out_m);
  for (std::size_t i = 0; i < udata.size(); ++i) {
    if (bp_mask[i] != 0) {
      EXPECT_LE(std::abs(static_cast<double>(udata[i]) -
                         static_cast<double>(um_dst[i])),
                um_err);
    } else {
      EXPECT_EQ(0U, um_dst[i]);
    }
  }

  const std::vector<unsigned char> bs_m =
      EncodeExactForVersion(sdata.data(), 6, CApiDataType<int>(), 1, kCols,
                            kRows, 1, 1, bp_mask.data(), 777.0);
  ASSERT_FALSE(bs_m.empty());
  ASSERT_EQ(
      kOk, lerc_getBlobInfo(bs_m.data(), static_cast<unsigned int>(bs_m.size()),
                            nullptr, ranges.data(), 0,
                            static_cast<int>(kDataRangeArrSize)));
  const double sm_err = ranges[Idx(DataRangeArrOrder::maxZErrUsed)];
  EXPECT_GT(sm_err, 0.5);
  std::vector<int> bs_masked_dst(sdata.size(), -99);
  std::vector<unsigned char> bs_masked_out_mask(bp_mask.size(), 0xAA);
  ASSERT_EQ(kOk,
            lerc_decode(bs_m.data(), static_cast<unsigned int>(bs_m.size()), 1,
                        bs_masked_out_mask.data(), 1, kCols, kRows, 1,
                        CApiDataType<int>(), bs_masked_dst.data()));
  EXPECT_EQ(bp_mask, bs_masked_out_mask);
  for (std::size_t i = 0; i < sdata.size(); ++i) {
    if (bp_mask[i] != 0) {
      EXPECT_LE(std::abs(static_cast<double>(sdata[i]) -
                         static_cast<double>(bs_masked_dst[i])),
                sm_err);
    } else {
      EXPECT_EQ(0, bs_masked_dst[i]);
    }
  }

  // Small raster (< 5000 pixels) stays at 0.5 even with noise.
  std::vector<unsigned int> small_u(udata.begin(), udata.begin() + 100);
  const std::vector<unsigned char> bsmall =
      EncodeExactForVersion(small_u.data(), 6, CApiDataType<unsigned int>(), 1,
                            10, 10, 1, 0, nullptr, 777.0);
  ASSERT_FALSE(bsmall.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(bsmall.data(),
                                  static_cast<unsigned int>(bsmall.size()),
                                  nullptr, ranges.data(), 0,
                                  static_cast<int>(kDataRangeArrSize)));
  EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);

  // 100x100 checkerboard sparse mask (5000 valid, 0 adj pairs) -> 0.5.
  std::vector<unsigned char> checker(10000, 0);
  for (int r = 0; r < 100; ++r) {
    for (int c = (r & 1); c < 100; c += 2) {
      checker[(r * 100) + c] = 1;
    }
  }
  std::vector<unsigned int> checker_vals(10000, 1U);
  checker_vals[2] = 99U;
  const std::vector<unsigned char> bch = EncodeExactForVersion(
      checker_vals.data(), 6, CApiDataType<unsigned int>(), 1, 100, 100, 1, 1,
      checker.data(), 777.0);
  ASSERT_FALSE(bch.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     bch.data(), static_cast<unsigned int>(bch.size()), nullptr,
                     ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
  EXPECT_DOUBLE_EQ(0.5, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
  std::vector<unsigned int> ch_dst(10000, 999U);
  std::vector<unsigned char> ch_m(10000, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(bch.data(), static_cast<unsigned int>(bch.size()),
                             1, ch_m.data(), 1, 100, 100, 1,
                             CApiDataType<unsigned int>(), ch_dst.data()));
  EXPECT_EQ(checker, ch_m);
  for (int i = 0; i < 10000; ++i) {
    EXPECT_EQ(checker[i] != 0 ? checker_vals[i] : 0U, ch_dst[i]);
  }

  // Float 777 maps to -0.01 -> rejected inside Lerc2 -> kFailed.
  std::vector<float> flt_src(16, 1.0F);
  flt_src[0] = 2.0F;
  unsigned int num_bytes = 0;
  EXPECT_EQ(kFailed,
            lerc_computeCompressedSize(flt_src.data(), CApiDataType<float>(), 1,
                                       4, 4, 1, 0, nullptr, 777.0, &num_bytes));
}

TEST(LercCApiImplTest, TryRaiseMaxZErrorFloatAndDouble) {
  std::vector<float> rounded_f(256);
  std::vector<float> noisy_f(256);
  std::vector<double> rounded_masked_d(256);
  std::vector<unsigned char> mask_d(256, 1);
  for (int i = 0; i < 256; ++i) {
    const double val = std::round((10.0 + (i * 0.037)) * 100.0) / 100.0;
    rounded_f[i] = static_cast<float>(val);
    rounded_masked_d[i] = val;
    noisy_f[i] = 10.0F + (static_cast<float>(i) * 0.000123456F);
  }
  mask_d[0] = 0;
  mask_d[127] = 0;
  rounded_masked_d[0] = 10.1234567;    // invalid pixel must not block raise
  rounded_masked_d[127] = 10.9876543;  // invalid pixel must not block raise

  const std::vector<unsigned char> rounded_f_blob =
      EncodeExactForVersion(rounded_f.data(), 6, CApiDataType<float>(), 1, 16,
                            16, 1, 0, nullptr, 0.001);
  ASSERT_FALSE(rounded_f_blob.empty());
  std::array<double, kDataRangeArrSize> ranges{};
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     rounded_f_blob.data(),
                     static_cast<unsigned int>(rounded_f_blob.size()), nullptr,
                     ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
  EXPECT_DOUBLE_EQ(0.005, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
  std::vector<float> r_dst(256, 0.0F);
  ASSERT_EQ(kOk, lerc_decode(rounded_f_blob.data(),
                             static_cast<unsigned int>(rounded_f_blob.size()),
                             0, nullptr, 1, 16, 16, 1, CApiDataType<float>(),
                             r_dst.data()));
  for (int i = 0; i < 256; ++i) {
    EXPECT_NEAR(rounded_f[i], r_dst[i], 0.005F);
  }

  const std::vector<unsigned char> rounded_d_blob =
      EncodeExactForVersion(rounded_masked_d.data(), 6, CApiDataType<double>(),
                            1, 16, 16, 1, 1, mask_d.data(), 0.001);
  ASSERT_FALSE(rounded_d_blob.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     rounded_d_blob.data(),
                     static_cast<unsigned int>(rounded_d_blob.size()), nullptr,
                     ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
  EXPECT_DOUBLE_EQ(0.005, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
  std::vector<double> d_dst(256, -1.0);
  std::vector<unsigned char> d_out_mask(256, 0xAA);
  ASSERT_EQ(kOk, lerc_decode(rounded_d_blob.data(),
                             static_cast<unsigned int>(rounded_d_blob.size()),
                             1, d_out_mask.data(), 1, 16, 16, 1,
                             CApiDataType<double>(), d_dst.data()));
  EXPECT_EQ(mask_d, d_out_mask);
  for (int i = 0; i < 256; ++i) {
    if (mask_d[i] != 0) {
      EXPECT_NEAR(rounded_masked_d[i], d_dst[i], 0.005);
    } else {
      EXPECT_DOUBLE_EQ(0.0, d_dst[i]);
    }
  }

  const std::vector<unsigned char> noisy_f_blob =
      EncodeExactForVersion(noisy_f.data(), 6, CApiDataType<float>(), 1, 16, 16,
                            1, 0, nullptr, 0.0001);
  ASSERT_FALSE(noisy_f_blob.empty());
  ASSERT_EQ(kOk, lerc_getBlobInfo(
                     noisy_f_blob.data(),
                     static_cast<unsigned int>(noisy_f_blob.size()), nullptr,
                     ranges.data(), 0, static_cast<int>(kDataRangeArrSize)));
  EXPECT_DOUBLE_EQ(0.0001, ranges[Idx(DataRangeArrOrder::maxZErrUsed)]);
  std::vector<float> n_dst(256, 0.0F);
  ASSERT_EQ(kOk, lerc_decode(noisy_f_blob.data(),
                             static_cast<unsigned int>(noisy_f_blob.size()), 0,
                             nullptr, 1, 16, 16, 1, CApiDataType<float>(),
                             n_dst.data()));
  for (int i = 0; i < 256; ++i) {
    EXPECT_NEAR(noisy_f[i], n_dst[i], 0.0001F);
  }
}

TEST(LercCApiImplTest, InterDepthDeltaEncoding) {
  // TODO: Add negative DT_UInt inter-depth delta test once
  // WriteTiles<unsigned int> promotion bug is fixed.
  // TODO: Add int32-diff overflow inter-depth delta test once
  // ComputeDiffSliceInt overflow UB is fixed.
  std::vector<int> src_d4(std::size_t{8} * 8 * 4, 0);
  for (int k = 0; k < 64; ++k) {
    const int v0 = 1000 + (k * 7);
    src_d4[(k * 4) + 0] = v0;
    src_d4[(k * 4) + 1] = v0;
    src_d4[(k * 4) + 2] = v0 + 10;
    src_d4[(k * 4) + 3] = v0 + 10 + ((k == 5 || k == 19) ? 50000 : 1);
  }
  const std::vector<unsigned char> blob4 = EncodeExactForVersion(
      src_d4.data(), 6, CApiDataType<int>(), 4, 8, 8, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(blob4.empty());
  {
    const std::optional<std::size_t> flag_off =
        Lerc2PayloadFlagOffset<int>(blob4, /*version=*/6, 4);
    ASSERT_TRUE(flag_off.has_value());
    EXPECT_EQ(0U, blob4[*flag_off]);
    const int dt_int = static_cast<int>(DataType::dt_int);
    const std::optional<ParsedLerc2IntTile> d0 =
        ParseLerc2SimpleIntTile(blob4, *flag_off + 1U, /*version=*/6, dt_int);
    ASSERT_TRUE(d0.has_value());
    EXPECT_EQ(0U, d0->compr_flag & 4U);  // Depth 0 absolute
    const std::optional<ParsedLerc2IntTile> d1 =
        ParseLerc2SimpleIntTile(blob4, d0->next_offset, /*version=*/6, dt_int);
    ASSERT_TRUE(d1.has_value());
    EXPECT_NE(0U, d1->compr_flag & 4U);  // Depth 1 bDiffEnc
    EXPECT_EQ(2U, d1->compr_flag & 3U);  // const 0 diff
    const std::optional<ParsedLerc2IntTile> d2 =
        ParseLerc2SimpleIntTile(blob4, d1->next_offset, /*version=*/6, dt_int);
    ASSERT_TRUE(d2.has_value());
    EXPECT_NE(0U, d2->compr_flag & 4U);  // Depth 2 bDiffEnc
    EXPECT_EQ(3U, d2->compr_flag & 3U);  // const offset diff (+10)
    const std::optional<ParsedLerc2IntTile> d3 =
        ParseLerc2SimpleIntTile(blob4, d2->next_offset, /*version=*/6, dt_int);
    ASSERT_TRUE(d3.has_value());
    EXPECT_NE(0U, d3->compr_flag & 4U);  // Depth 3 bDiffEnc
  }
  std::vector<int> dst4(src_d4.size(), -99);
  ASSERT_EQ(
      kOk, lerc_decode(blob4.data(), static_cast<unsigned int>(blob4.size()), 0,
                       nullptr, 4, 8, 8, 1, CApiDataType<int>(), dst4.data()));
  EXPECT_EQ(src_d4, dst4);

  // Masked nDepth=4 inter-depth delta.
  std::vector<unsigned char> m4(64, 1);
  m4[0] = 0;
  m4[27] = 0;
  const std::vector<unsigned char> mblob4 = EncodeExactForVersion(
      src_d4.data(), 6, CApiDataType<int>(), 4, 8, 8, 1, 1, m4.data(), 0.5);
  ASSERT_FALSE(mblob4.empty());
  std::vector<int> mdst4(src_d4.size(), -99);
  std::vector<unsigned char> out_m4(64, 0xAA);
  ASSERT_EQ(kOk,
            lerc_decode(mblob4.data(), static_cast<unsigned int>(mblob4.size()),
                        1, out_m4.data(), 4, 8, 8, 1, CApiDataType<int>(),
                        mdst4.data()));
  EXPECT_EQ(m4, out_m4);
  for (int k = 0; k < 64; ++k) {
    for (int d = 0; d < 4; ++d) {
      EXPECT_EQ(m4[k] != 0 ? src_d4[(k * 4) + d] : 0, mdst4[(k * 4) + d]);
    }
  }

  // Wide int range with non-overflowing diffs exercises
  // NeedToCheckForIntOverflow.
  std::vector<int> wide_int(std::size_t{8} * 16 * 2, 0);
  for (int r = 0; r < 8; ++r) {
    for (int c = 0; c < 16; ++c) {
      const int k = (r * 16) + c;
      wide_int[(k * 2) + 0] = (c < 8) ? (-1500000000 + c) : (1500000000 + c);
      wide_int[(k * 2) + 1] = wide_int[(k * 2) + 0] + (r % 3);
    }
  }
  const std::vector<unsigned char> blob_wide = EncodeExactForVersion(
      wide_int.data(), 6, CApiDataType<int>(), 2, 16, 8, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(blob_wide.empty());
  std::vector<int> dst_wide(wide_int.size(), 0);
  ASSERT_EQ(kOk,
            lerc_decode(blob_wide.data(),
                        static_cast<unsigned int>(blob_wide.size()), 0, nullptr,
                        2, 16, 8, 1, CApiDataType<int>(), dst_wide.data()));
  EXPECT_EQ(wide_int, dst_wide);

  // Wide uint with non-negative delta (depth1 >= depth0, avoiding the
  // WriteTiles<unsigned int> promotion bug).
  std::vector<unsigned int> wide_uint(std::size_t{8} * 8 * 2, 0U);
  for (int k = 0; k < 64; ++k) {
    wide_uint[(k * 2) + 0] = (k < 32)
                                 ? static_cast<unsigned int>(k)
                                 : (3500000000U + static_cast<unsigned int>(k));
    wide_uint[(k * 2) + 1] =
        wide_uint[(k * 2) + 0] + static_cast<unsigned int>(k % 5);
  }
  const std::vector<unsigned char> blob_wuint =
      EncodeExactForVersion(wide_uint.data(), 6, CApiDataType<unsigned int>(),
                            2, 8, 8, 1, 0, nullptr, 0.5);
  ASSERT_FALSE(blob_wuint.empty());
  std::vector<unsigned int> dst_wuint(wide_uint.size(), 0U);
  ASSERT_EQ(kOk, lerc_decode(blob_wuint.data(),
                             static_cast<unsigned int>(blob_wuint.size()), 0,
                             nullptr, 2, 8, 8, 1, CApiDataType<unsigned int>(),
                             dst_wuint.data()));
  EXPECT_EQ(wide_uint, dst_wuint);
}

TEST(LercCApiImplTest, MaxZErrBoundaryValues) {
  std::vector<int> int_src(16, 10);
  int_src[5] = 25;
  unsigned int num_bytes = 0;
  EXPECT_EQ(kWrongParam,
            lerc_computeCompressedSize(int_src.data(), CApiDataType<int>(), 1,
                                       4, 4, 1, 0, nullptr, -0.1, &num_bytes));

  const double qnan = std::numeric_limits<double>::quiet_NaN();
  const double pinf = std::numeric_limits<double>::infinity();

  auto check_nonfinite_max_z_err = [](const auto& src, double max_z_err,
                                      bool expect_exact) {
    using T = typename std::decay_t<decltype(src)>::value_type;
    const unsigned int dt = CApiDataType<T>();
    unsigned int needed = 0;
    const lerc_status st = lerc_computeCompressedSize(
        src.data(), dt, 1, 4, 4, 1, 0, nullptr, max_z_err, &needed);
    EXPECT_TRUE(st == kOk || st == kWrongParam) << "status=" << st;
    if (st != kOk) {
      return;
    }
    ASSERT_GT(needed, 0U);
    std::vector<unsigned char> blob(needed, 0xA5);
    unsigned int written = 0;
    ASSERT_EQ(kOk, lerc_encode(src.data(), dt, 1, 4, 4, 1, 0, nullptr,
                               max_z_err, blob.data(), needed, &written));
    EXPECT_EQ(needed, written);
    std::vector<T> dst(src.size(), T{});
    ASSERT_EQ(kOk, lerc_decode(blob.data(), written, 0, nullptr, 1, 4, 4, 1, dt,
                               dst.data()));
    if (expect_exact) {
      EXPECT_EQ(src, dst);
    } else {
      for (const T& v : dst) {
        EXPECT_EQ(src[0], v);
      }
    }
  };

  // TODO: Reject non-finite maxZErr (NaN/+Inf) with kWrongParam
  // in C API and avoid float-cast-overflow UB on non-constant float with
  // maxZErr=NaN.
  check_nonfinite_max_z_err(int_src, qnan, /*expect_exact=*/true);
  check_nonfinite_max_z_err(int_src, pinf, /*expect_exact=*/false);

  std::vector<float> flt_src(16, 3.25F);
  flt_src[7] = 19.75F;
  check_nonfinite_max_z_err(flt_src, pinf, /*expect_exact=*/false);

  const std::vector<float> flt_const(16, 4.5F);
  check_nonfinite_max_z_err(flt_const, qnan, /*expect_exact=*/true);
}

TEST(LercCApiImplTest, ConcurrentEncodeDecodeThreadSafetySmoke) {
  constexpr int kNumWorkers = 16;
  const std::vector<unsigned char> shared_lerc1 = BuildTwoBandMaskedLerc1Blob();
  ASSERT_FALSE(shared_lerc1.empty());
  const std::vector<float> shared_v1_expected = {
      1.0F, 2.0F,  3.0F,  4.0F,  5.0F,  6.0F,  7.0F,  8.0F,
      9.0F, 10.0F, 11.0F, 12.0F, 13.0F, 14.0F, 15.0F, 16.0F};
  const std::vector<unsigned char> shared_v1 =
      BuildLerc2V1FloatOneSweepBlob(shared_v1_expected);
  ASSERT_FALSE(shared_v1.empty());

  std::array<int, kNumWorkers> worker_fail_step{};
  worker_fail_step.fill(-1);
  {
    std::vector<std::thread> workers;
    workers.reserve(kNumWorkers);
    for (int worker_id = 0; worker_id < kNumWorkers; ++worker_id) {
      workers.emplace_back([worker_id, &shared_lerc1, &shared_v1,
                            &shared_v1_expected, &worker_fail_step]() {
        // Shared LERC1 & LERC2 v1 concurrent read/decode + getBlobInfo +
        // getDataRanges.
        std::array<unsigned int, kInfoArrSize> info{};
        std::array<double, kDataRangeArrSize> ranges{};
        if (lerc_getBlobInfo(shared_lerc1.data(),
                             static_cast<unsigned int>(shared_lerc1.size()),
                             info.data(), ranges.data(),
                             static_cast<int>(kInfoArrSize),
                             static_cast<int>(kDataRangeArrSize)) != kOk) {
          worker_fail_step[worker_id] = 1;
          return;
        }
        std::array<double, 2> mins{};
        std::array<double, 2> maxs{};
        if (lerc_getDataRanges(shared_lerc1.data(),
                               static_cast<unsigned int>(shared_lerc1.size()),
                               1, 2, mins.data(), maxs.data()) != kOk) {
          worker_fail_step[worker_id] = 2;
          return;
        }
        std::vector<float> l1_dst(32, -1.0F);
        std::vector<unsigned char> l1_mask(16, 0xAA);
        if (lerc_decode(shared_lerc1.data(),
                        static_cast<unsigned int>(shared_lerc1.size()), 1,
                        l1_mask.data(), 1, 4, 4, 2, CApiDataType<float>(),
                        l1_dst.data()) != kOk) {
          worker_fail_step[worker_id] = 3;
          return;
        }
        for (int k = 0; k < 15; ++k) {
          if (l1_mask[k] != 1) {
            worker_fail_step[worker_id] = 3;
            return;
          }
        }
        if (l1_mask[15] != 0 || l1_dst[0] != 10.2F || l1_dst[15] != -1.0F ||
            l1_dst[16 + 14] != 10.25F || l1_dst[16 + 15] != -1.0F) {
          worker_fail_step[worker_id] = 3;
          return;
        }

        std::vector<double> v1_dbl(16, 0.0);
        if (lerc_decodeToDouble(shared_v1.data(),
                                static_cast<unsigned int>(shared_v1.size()), 0,
                                nullptr, 1, 4, 4, 1, v1_dbl.data()) != kOk) {
          worker_fail_step[worker_id] = 4;
          return;
        }
        for (int k = 0; k < 16; ++k) {
          if (v1_dbl[k] != static_cast<double>(shared_v1_expected[k])) {
            worker_fail_step[worker_id] = 4;
            return;
          }
        }

        // Per-worker independent encode/decode across int, byte Huffman, 4D,
        // and MSan-safe FPL.
        constexpr int kPix = 24 * 24;
        std::vector<int> int_src(kPix);
        std::vector<unsigned char> byte_src(kPix);
        std::vector<unsigned char> mask(kPix, 1);
        mask[worker_id % kPix] = 0;
        for (int i = 0; i < kPix; ++i) {
          int_src[i] = ((i * (worker_id + 1)) % 500) - 100;
          byte_src[i] =
              static_cast<unsigned char>(((i * 53) + worker_id) % 250);
        }
        const int ver = (worker_id % 2 == 0) ? 6 : 5;
        unsigned int int_needed = 0;
        unsigned int int_written = 0;
        if (lerc_computeCompressedSizeForVersion(
                int_src.data(), ver, CApiDataType<int>(), 1, 24, 24, 1, 1,
                mask.data(), 0.5, &int_needed) != kOk ||
            int_needed == 0U) {
          worker_fail_step[worker_id] = 5;
          return;
        }
        std::vector<unsigned char> int_blob(int_needed, 0xA5);
        std::vector<int> int_dec(kPix, -999);
        std::vector<unsigned char> dec_m(kPix, 0xAA);
        if (lerc_encodeForVersion(int_src.data(), ver, CApiDataType<int>(), 1,
                                  24, 24, 1, 1, mask.data(), 0.5,
                                  int_blob.data(), int_needed,
                                  &int_written) != kOk ||
            int_written != int_needed ||
            lerc_decode(int_blob.data(), int_written, 1, dec_m.data(), 1, 24,
                        24, 1, CApiDataType<int>(), int_dec.data()) != kOk ||
            dec_m != mask) {
          worker_fail_step[worker_id] = 5;
          return;
        }
        for (int i = 0; i < kPix; ++i) {
          if (int_dec[i] != (mask[i] != 0 ? int_src[i] : 0)) {
            worker_fail_step[worker_id] = 5;
            return;
          }
        }

        unsigned int byte_needed = 0;
        unsigned int byte_written = 0;
        if (lerc_computeCompressedSize(
                byte_src.data(), CApiDataType<unsigned char>(), 1, 24, 24, 1, 0,
                nullptr, 0.5, &byte_needed) != kOk ||
            byte_needed == 0U) {
          worker_fail_step[worker_id] = 6;
          return;
        }
        std::vector<unsigned char> byte_blob(byte_needed, 0xA5);
        std::vector<unsigned char> byte_dec(kPix, 0xFF);
        if (lerc_encode(byte_src.data(), CApiDataType<unsigned char>(), 1, 24,
                        24, 1, 0, nullptr, 0.5, byte_blob.data(), byte_needed,
                        &byte_written) != kOk ||
            byte_written != byte_needed ||
            lerc_decode(byte_blob.data(), byte_written, 0, nullptr, 1, 24, 24,
                        1, CApiDataType<unsigned char>(),
                        byte_dec.data()) != kOk ||
            byte_dec != byte_src) {
          worker_fail_step[worker_id] = 6;
          return;
        }

        // Per-worker 4D round-trip.
        std::vector<float> f4d(32, 12.5F);
        f4d[0] = -999.0F;
        const unsigned char use_nd = 1;
        const double nd_val = -999.0;
        unsigned int needed = 0;
        unsigned int written = 0;
        if (lerc_computeCompressedSize_4D(f4d.data(), CApiDataType<float>(), 2,
                                          4, 4, 1, 0, nullptr, 0.1, &needed,
                                          &use_nd, &nd_val) != kOk ||
            needed == 0U) {
          worker_fail_step[worker_id] = 7;
          return;
        }
        std::vector<unsigned char> blob_4d(needed, 0xA5);
        std::vector<double> d4d_out(32, -1.0);
        unsigned char out_use = 0;
        double out_nd = 0.0;
        if (lerc_encode_4D(f4d.data(), CApiDataType<float>(), 2, 4, 4, 1, 0,
                           nullptr, 0.1, blob_4d.data(), needed, &written,
                           &use_nd, &nd_val) != kOk ||
            written != needed ||
            lerc_decodeToDouble_4D(blob_4d.data(), written, 0, nullptr, 2, 4, 4,
                                   1, d4d_out.data(), &out_use,
                                   &out_nd) != kOk ||
            out_use != 1 || out_nd != -999.0 || d4d_out[0] != -999.0) {
          worker_fail_step[worker_id] = 8;
          return;
        }
        for (int i = 1; i < 32; ++i) {
          if (std::abs(d4d_out[i] - 12.5) > 0.1) {
            worker_fail_step[worker_id] = 8;
            return;
          }
        }

        // Per-worker MSan-safe FPL float round-trip.
        std::vector<float> fpl_src(std::size_t{64} * 64);
        for (int r = 0; r < 64; ++r) {
          for (int c = 0; c < 64; ++c) {
            fpl_src[(r * 64) + c] = static_cast<float>(worker_id) + 100.25F +
                                    (static_cast<float>(r / 4) * 16.0F) +
                                    static_cast<float>(c / 4);
          }
        }
        unsigned int fpl_needed = 0;
        unsigned int fpl_written = 0;
        if (lerc_computeCompressedSize(fpl_src.data(), CApiDataType<float>(), 1,
                                       64, 64, 1, 0, nullptr, 0.0,
                                       &fpl_needed) != kOk ||
            fpl_needed == 0U) {
          worker_fail_step[worker_id] = 9;
          return;
        }
        std::vector<unsigned char> fpl_blob(fpl_needed, 0xA5);
        std::vector<float> fpl_dst(std::size_t{64} * 64, -1.0F);
        if (lerc_encode(fpl_src.data(), CApiDataType<float>(), 1, 64, 64, 1, 0,
                        nullptr, 0.0, fpl_blob.data(), fpl_needed,
                        &fpl_written) != kOk ||
            fpl_written != fpl_needed ||
            lerc_decode(fpl_blob.data(), fpl_written, 0, nullptr, 1, 64, 64, 1,
                        CApiDataType<float>(), fpl_dst.data()) != kOk ||
            fpl_dst != fpl_src) {
          worker_fail_step[worker_id] = 10;
          return;
        }

        worker_fail_step[worker_id] = 0;
      });
    }
    for (std::thread& worker : workers) {
      worker.join();
    }
  }
  for (int worker_id = 0; worker_id < kNumWorkers; ++worker_id) {
    EXPECT_EQ(0, worker_fail_step[worker_id]) << "worker_id=" << worker_id;
  }
}

}  // namespace
}  // namespace lerc
