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

use super::*;

#[test]
fn bitmask_preserves_trailing_ones_and_bounds_checks_oob_indices() {
    // 3x3 = 9 pixels -> 2 packed bytes, trailing 7 bits remain 1 from 0xFF init.
    let valid = [1, 0, 255, 0, 1, 1, 0, 0, 42];
    let mask = BitMask::from_valid_bytes(&valid, 3, 3).unwrap();
    assert_eq!(mask.width(), 3);
    assert_eq!(mask.height(), 3);
    assert_eq!(mask.as_bytes(), &[0xAC, 0xFF]);
    assert_eq!(mask.count_valid_bits(), 5);

    // Out-of-bounds indices (>= num_pixels) must always report false even on 0xFF padding bits.
    let mut all_valid = BitMask::try_new_all_valid(3, 3).unwrap();
    assert!(all_valid.is_valid(8));
    assert!(!all_valid.is_valid(9));
    assert!(!all_valid.is_valid(15));
    assert!(!all_valid.is_valid(16));
    all_valid.set_invalid(9);
    all_valid.set_valid(15);
    assert_eq!(all_valid.as_bytes(), &[0xFF, 0xFF]);
    assert_eq!(all_valid.count_valid_bits(), 9);

    let mut out = [99u8; 9];
    mask.write_valid_bytes(&mut out).unwrap();
    assert_eq!(out, [1, 0, 1, 0, 1, 1, 0, 0, 1]);
}

#[test]
fn bitmask_set_clear_all_from_packed_and_error_paths() {
    let mut mask = BitMask::try_new_zeroed(4, 3).unwrap();
    assert_eq!(mask.count_valid_bits(), 0);
    mask.set_valid(0);
    mask.set_valid(11);
    assert_eq!(mask.count_valid_bits(), 2);
    assert!(!mask.is_valid(12));
    mask.set_all_valid();
    assert_eq!(mask.count_valid_bits(), 12);
    mask.set_invalid(5);
    assert_eq!(mask.count_valid_bits(), 11);
    mask.set_all_invalid();
    assert_eq!(mask.count_valid_bits(), 0);

    mask.as_bytes_mut()[0] = 0xFF;
    assert_eq!(mask.count_valid_bits(), 8);

    let empty = BitMask::from_packed(Vec::new(), 0, 0).unwrap();
    assert_eq!(empty.count_valid_bits(), 0);
    assert_eq!(BitMask::from_packed(vec![0u8; 2], 4, 3).unwrap().count_valid_bits(), 0);
    assert_eq!(BitMask::from_packed(vec![0u8; 1], 4, 3), Err(ErrCode::Failed));
    assert_eq!(BitMask::from_valid_bytes(&[1, 1], 3, 3), Err(ErrCode::WrongParam));
    assert_eq!(mask.write_valid_bytes(&mut [0u8; 4]), Err(ErrCode::WrongParam));
    let cloned = mask.try_clone().unwrap();
    assert_eq!(cloned, mask);
}

#[test]
fn masks_differ_matches_cpp_raw_memcmp_semantics() {
    assert!(!masks_differ(None, None));
    assert!(!masks_differ(Some(&[1, 1, 1]), None));
    assert!(!masks_differ(None, Some(&[1, 255, 1])));
    assert!(masks_differ(Some(&[1, 0, 1]), None));
    assert!(masks_differ(None, Some(&[0, 1, 1])));
    assert!(!masks_differ(Some(&[1, 0, 1]), Some(&[1, 0, 1])));
    // Raw byte comparison treats 1 vs 255 as distinct (promoting nMasks = nBands in C++).
    assert!(masks_differ(Some(&[1, 1, 1]), Some(&[255, 255, 255])));
}
