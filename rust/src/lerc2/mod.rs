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

//! LERC2 v1–v6 binary decoder/encoder and multi-band header/range inspection (`Lerc2.{h,cpp}`).

#![forbid(unsafe_code)]

pub mod decode;
pub mod encode;
pub mod header;
pub mod ranges;

pub use decode::{remap_no_data_bytes, Lerc2Decoder};
pub use encode::Lerc2Encoder;
pub use header::{
    data_type_used, peek_header_info, read_header, read_mask, read_variable_data_type,
    reduce_data_type, write_header, write_variable_data_type, ImageEncodeMode, Lerc2HeaderInfo,
    LERC2_CHECKSUM_OFFSET, LERC2_CURRENT_VERSION, LERC2_MAGIC, LERC2_MAX_MICRO_BLOCK_SIZE,
};
pub use ranges::{check_min_max_equal, get_band_ranges, get_blob_info, Lerc2BlobInfo};
