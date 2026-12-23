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

//! Core LERC error codes (`ErrCode`) and pixel scalar types (`DataType`).

#![forbid(unsafe_code)]

use crate::c_types::lerc_status;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

/// Convenience result alias returning [`ErrCode`] on failure.
pub type LercResult<T> = Result<T, ErrCode>;

/// C ABI status codes matching `LercNS::ErrCode` in `Lerc_types.h`.
#[must_use]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[repr(u32)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum ErrCode {
    Ok = 0,
    Failed = 1,
    WrongParam = 2,
    BufferTooSmall = 3,
    NaN = 4,
    HasNoData = 5,
    DimensionsTooLarge = 6,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl ErrCode {
        /// Ghost discriminant mapping for `ErrCode`.
        pub open spec fn spec_status(self) -> lerc_status {
            match self {
                ErrCode::Ok => 0u32,
                ErrCode::Failed => 1u32,
                ErrCode::WrongParam => 2u32,
                ErrCode::BufferTooSmall => 3u32,
                ErrCode::NaN => 4u32,
                ErrCode::HasNoData => 5u32,
                ErrCode::DimensionsTooLarge => 6u32,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ErrCode {
    /// Converts this status code to the C ABI `lerc_status` integer value.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == self.spec_status(),
            ret <= 6u32,
            (ret == 0u32) <==> (self == ErrCode::Ok),
    ))]
    pub const fn as_status(self) -> lerc_status {
        self as lerc_status
    }
}

/// Converts a `LercResult<()>` to `lerc_status`.
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match res {
            Ok(()) => ret == 0u32,
            Err(code) => ret == code.spec_status(),
        },
        ret <= 6u32,
))]
pub const fn result_to_status(res: LercResult<()>) -> lerc_status {
    match res {
        Ok(()) => ErrCode::Ok.as_status(),
        Err(code) => code.as_status(),
    }
}

/// Pixel scalar data types matching `LercNS::DataType` in `Lerc_types.h`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[repr(u32)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum DataType {
    Char = 0,
    UChar = 1,
    Short = 2,
    UShort = 3,
    Int = 4,
    UInt = 5,
    Float = 6,
    Double = 7,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl DataType {
        /// Ghost discriminant mapping for `DataType` (`0..=7`).
        pub open spec fn spec_u32(self) -> u32 {
            match self {
                DataType::Char => 0u32,
                DataType::UChar => 1u32,
                DataType::Short => 2u32,
                DataType::UShort => 3u32,
                DataType::Int => 4u32,
                DataType::UInt => 5u32,
                DataType::Float => 6u32,
                DataType::Double => 7u32,
            }
        }

        /// Ghost inverse of `spec_u32`.
        pub open spec fn spec_from_u32(value: u32) -> Option<Self> {
            match value {
                0u32 => Some(DataType::Char),
                1u32 => Some(DataType::UChar),
                2u32 => Some(DataType::Short),
                3u32 => Some(DataType::UShort),
                4u32 => Some(DataType::Int),
                5u32 => Some(DataType::UInt),
                6u32 => Some(DataType::Float),
                7u32 => Some(DataType::Double),
                _ => None,
            }
        }

        /// Ghost element width in bytes (`1`, `2`, `4`, or `8`).
        pub open spec fn spec_size_bytes(self) -> usize {
            match self {
                DataType::Char | DataType::UChar => 1usize,
                DataType::Short | DataType::UShort => 2usize,
                DataType::Int | DataType::UInt | DataType::Float => 4usize,
                DataType::Double => 8usize,
            }
        }

        /// Ghost floating-point predicate.
        pub open spec fn spec_is_float(self) -> bool {
            match self {
                DataType::Float | DataType::Double => true,
                _ => false,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl DataType {
    /// Parses a `u32` ABI parameter into a `DataType`, rejecting values outside `0..=7`.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == Self::spec_from_u32(value),
            ret is Some <==> value <= 7u32,
            ret is Some ==> ret.unwrap().spec_u32() == value,
    ))]
    pub const fn from_u32(value: u32) -> Option<Self> {
        match value {
            0 => Some(Self::Char),
            1 => Some(Self::UChar),
            2 => Some(Self::Short),
            3 => Some(Self::UShort),
            4 => Some(Self::Int),
            5 => Some(Self::UInt),
            6 => Some(Self::Float),
            7 => Some(Self::Double),
            _ => None,
        }
    }

    /// Parses an `i32` header field into a `DataType`, rejecting negative or `>= 8` values.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret is Some <==> (0i32 <= value && value <= 7i32),
            ret is Some ==> ret == Self::spec_from_u32(value as u32),
            ret is Some ==> ret.unwrap().spec_u32() as i32 == value,
    ))]
    pub const fn from_i32(value: i32) -> Option<Self> {
        if value < 0 {
            None
        } else {
            Self::from_u32(value as u32)
        }
    }

    /// Returns the numeric discriminant (`0..=7`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == self.spec_u32(),
            ret <= 7u32,
    ))]
    pub const fn as_u32(self) -> u32 {
        self as u32
    }

    /// Returns the element size in bytes (`1`, `2`, `4`, or `8`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == self.spec_size_bytes(),
            ret == 1usize || ret == 2usize || ret == 4usize || ret == 8usize,
            1usize <= ret <= 8usize,
    ))]
    pub const fn size_bytes(self) -> usize {
        match self {
            Self::Char | Self::UChar => 1,
            Self::Short | Self::UShort => 2,
            Self::Int | Self::UInt | Self::Float => 4,
            Self::Double => 8,
        }
    }

    /// Returns `true` for IEEE floating-point formats (`Float` and `Double`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == self.spec_is_float(),
    ))]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::Float | Self::Double)
    }

    /// Returns `true` for signed/unsigned integer formats (`Char..=UInt`).
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == !self.spec_is_float(),
    ))]
    pub const fn is_int(self) -> bool {
        !self.is_float()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Proves `DataType::spec_from_u32` and `DataType::spec_u32` form a bijection on `0..=7`.
    pub proof fn lemma_data_type_bijection(dt: DataType, v: u32)
        ensures
            DataType::spec_from_u32(dt.spec_u32()) == Some(dt),
            v <= 7u32 ==> DataType::spec_from_u32(v).unwrap().spec_u32() == v,
    {}

    /// Proves `ErrCode::spec_status` is injective.
    pub proof fn lemma_err_code_injective(a: ErrCode, b: ErrCode)
        requires
            a.spec_status() == b.spec_status(),
        ensures
            a == b,
    {}
}

#[cfg(test)]
#[path = "error_tests.rs"]
mod tests;
