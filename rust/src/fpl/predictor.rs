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

//! Floating-point lossless (FPL) predictor selection codes (`fpl_Predictor.{h,cpp}`).

#![forbid(unsafe_code)]

use crate::error::{ErrCode, LercResult};

/// Maximum byte-plane derivative order supported by the FPL codec (`fpl_Predictor.h`).
pub const MAX_DELTA: usize = 5;

/// Predictor applied across floating-point units before byte-plane splitting (`PredictorType`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum PredictorType {
    /// No unit-level prediction.
    None = 0,
    /// Horizontal 1st-order difference within each row.
    Delta1 = 1,
    /// Separable 2D (row then column) cross-difference.
    RowsCols = 2,
}

impl PredictorType {
    /// Parses a serialized predictor code byte (`0..=2`).
    pub const fn from_u8(code: u8) -> LercResult<Self> {
        match code {
            0 => Ok(Self::None),
            1 => Ok(Self::Delta1),
            2 => Ok(Self::RowsCols),
            _ => Err(ErrCode::Failed),
        }
    }

    /// Returns the wire code byte for this predictor (`Predictor::getCode`).
    #[inline]
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Returns the initial integer delta count consumed by this predictor (`Predictor::getIntDelta`).
    #[inline]
    #[must_use]
    pub const fn int_delta(self) -> usize {
        self as usize
    }

    /// Returns the maximum additional byte-plane derivative order allowed (`Predictor::getMaxByteDelta`).
    #[inline]
    #[must_use]
    pub const fn max_byte_delta(self) -> usize {
        MAX_DELTA - self.int_delta()
    }
}
