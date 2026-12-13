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

//! C ABI scalar types, version constants, and out-array indices matching `Lerc_c_api.h` and
//! `Lerc_types.h`.

#![forbid(unsafe_code)]

use core::ffi::{c_int, c_uint};

/// C ABI status return type matching `typedef unsigned int lerc_status;` in `Lerc_c_api.h`.
#[allow(non_camel_case_types)]
pub type lerc_status = c_uint;

pub const LERC_VERSION_MAJOR: c_int = 4;
pub const LERC_VERSION_MINOR: c_int = 3;
pub const LERC_VERSION_PATCH: c_int = 0;
pub const LERC_VERSION_NUMBER: c_int =
    LERC_VERSION_MAJOR * 10_000 + LERC_VERSION_MINOR * 100 + LERC_VERSION_PATCH;

// `InfoArrOrder` indices matching `Lerc_types.h`.
pub const INFO_VERSION: usize = 0;
pub const INFO_DATA_TYPE: usize = 1;
pub const INFO_NDIM: usize = 2;
pub const INFO_NCOLS: usize = 3;
pub const INFO_NROWS: usize = 4;
pub const INFO_NBANDS: usize = 5;
pub const INFO_NVALID_PIXELS: usize = 6;
pub const INFO_BLOB_SIZE: usize = 7;
pub const INFO_NMASKS: usize = 8;
pub const INFO_NDEPTH: usize = 9;
pub const INFO_NUSES_NODATA_VALUE: usize = 10;
pub const INFO_ARRAY_LEN: usize = 11;

// `DataRangeArrOrder` indices matching `Lerc_types.h`.
pub const DATA_RANGE_ZMIN: usize = 0;
pub const DATA_RANGE_ZMAX: usize = 1;
pub const DATA_RANGE_MAX_ZERR_USED: usize = 2;
pub const DATA_RANGE_ARRAY_LEN: usize = 3;

#[cfg(test)]
#[path = "c_types_tests.rs"]
mod tests;
