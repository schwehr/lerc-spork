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
fn version_and_array_indices_match_c_headers() {
    assert_eq!(LERC_VERSION_MAJOR, 4);
    assert_eq!(LERC_VERSION_MINOR, 3);
    assert_eq!(LERC_VERSION_PATCH, 0);
    assert_eq!(LERC_VERSION_NUMBER, 40_300);

    assert_eq!(INFO_VERSION, 0);
    assert_eq!(INFO_DATA_TYPE, 1);
    assert_eq!(INFO_NDIM, 2);
    assert_eq!(INFO_NCOLS, 3);
    assert_eq!(INFO_NROWS, 4);
    assert_eq!(INFO_NBANDS, 5);
    assert_eq!(INFO_NVALID_PIXELS, 6);
    assert_eq!(INFO_BLOB_SIZE, 7);
    assert_eq!(INFO_NMASKS, 8);
    assert_eq!(INFO_NDEPTH, 9);
    assert_eq!(INFO_NUSES_NODATA_VALUE, 10);
    assert_eq!(INFO_ARRAY_LEN, 11);

    assert_eq!(DATA_RANGE_ZMIN, 0);
    assert_eq!(DATA_RANGE_ZMAX, 1);
    assert_eq!(DATA_RANGE_MAX_ZERR_USED, 2);
    assert_eq!(DATA_RANGE_ARRAY_LEN, 3);
}
