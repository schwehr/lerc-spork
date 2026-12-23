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

//! Pure-Rust drop-in C ABI implementation of Esri LERC (Limited Error Raster Compression).

#![deny(unsafe_code)]
#![cfg_attr(
    not(any(test, kani)),
    deny(
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::std_instead_of_core,
        clippy::std_instead_of_alloc
    )
)]

extern crate alloc;

#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(crate) mod verus_std_specs;

pub mod bitmask;
pub mod bitstuffer2;
pub mod c_types;
pub mod checksum;
pub mod codec;
pub mod error;
pub mod fpl;
pub mod huffman;
pub mod lerc1;
pub mod lerc2;
pub mod limits;
pub mod rle;

#[cfg(test)]
#[path = "test_util_tests.rs"]
pub(crate) mod test_util;

#[cfg(kani)]
mod kani_proofs;

/// Prefixes exported C ABI symbols with `rs_` when compiled under `--cfg=prefixed`.
#[cfg(prefixed)]
macro_rules! prefix {
    ($s:literal) => {
        concat!("rs_", $s)
    };
}

/// Keeps unprefixed C ABI symbol names in the default build.
#[cfg(not(prefixed))]
macro_rules! prefix {
    ($s:literal) => {
        $s
    };
}

#[allow(unsafe_code)]
pub mod ffi;

pub use c_types::lerc_status;
pub use ffi::*;

#[cfg(test)]
mod tests {
    #[test]
    fn prefix_macro_smoke() {
        #[cfg(prefixed)]
        assert_eq!(prefix!("lerc_encode"), "rs_lerc_encode");
        #[cfg(not(prefixed))]
        assert_eq!(prefix!("lerc_encode"), "lerc_encode");
    }
}
