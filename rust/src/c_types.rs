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
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

/// C ABI status return type matching `typedef unsigned int lerc_status;` in `Lerc_c_api.h`.
#[allow(non_camel_case_types)]
pub type lerc_status = c_uint;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC_VERSION_MAJOR: c_int = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC_VERSION_MINOR: c_int = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC_VERSION_PATCH: c_int = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LERC_VERSION_NUMBER: c_int =
    LERC_VERSION_MAJOR * 10_000 + LERC_VERSION_MINOR * 100 + LERC_VERSION_PATCH;

// `InfoArrOrder` indices matching `Lerc_types.h`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_VERSION: usize = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_DATA_TYPE: usize = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NDIM: usize = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NCOLS: usize = 3;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NROWS: usize = 4;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NBANDS: usize = 5;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NVALID_PIXELS: usize = 6;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_BLOB_SIZE: usize = 7;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NMASKS: usize = 8;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NDEPTH: usize = 9;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_NUSES_NODATA_VALUE: usize = 10;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const INFO_ARRAY_LEN: usize = 11;

// `DataRangeArrOrder` indices matching `Lerc_types.h`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DATA_RANGE_ZMIN: usize = 0;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DATA_RANGE_ZMAX: usize = 1;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DATA_RANGE_MAX_ZERR_USED: usize = 2;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const DATA_RANGE_ARRAY_LEN: usize = 3;

#[cfg(verus_keep_ghost)]
verus! {
    proof fn lemma_version_and_array_indices_in_bounds()
        ensures
            LERC_VERSION_NUMBER == 40_300,
            INFO_VERSION < INFO_ARRAY_LEN,
            INFO_DATA_TYPE < INFO_ARRAY_LEN,
            INFO_NDIM < INFO_ARRAY_LEN,
            INFO_NCOLS < INFO_ARRAY_LEN,
            INFO_NROWS < INFO_ARRAY_LEN,
            INFO_NBANDS < INFO_ARRAY_LEN,
            INFO_NVALID_PIXELS < INFO_ARRAY_LEN,
            INFO_BLOB_SIZE < INFO_ARRAY_LEN,
            INFO_NMASKS < INFO_ARRAY_LEN,
            INFO_NDEPTH < INFO_ARRAY_LEN,
            INFO_NUSES_NODATA_VALUE < INFO_ARRAY_LEN,
            DATA_RANGE_ZMIN < DATA_RANGE_ARRAY_LEN,
            DATA_RANGE_ZMAX < DATA_RANGE_ARRAY_LEN,
            DATA_RANGE_MAX_ZERR_USED < DATA_RANGE_ARRAY_LEN,
    {}
}

#[cfg(test)]
#[path = "c_types_tests.rs"]
mod tests;
