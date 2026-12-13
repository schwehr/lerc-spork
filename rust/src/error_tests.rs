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
fn err_code_values_match_c_enum() {
    assert_eq!(ErrCode::Ok.as_status(), 0);
    assert_eq!(ErrCode::Failed.as_status(), 1);
    assert_eq!(ErrCode::WrongParam.as_status(), 2);
    assert_eq!(ErrCode::BufferTooSmall.as_status(), 3);
    assert_eq!(ErrCode::NaN.as_status(), 4);
    assert_eq!(ErrCode::HasNoData.as_status(), 5);
    assert_eq!(ErrCode::DimensionsTooLarge.as_status(), 6);
    assert_eq!(result_to_status(Ok(())), 0);
    assert_eq!(result_to_status(Err(ErrCode::WrongParam)), 2);
}

#[test]
fn data_type_round_trip_and_properties() {
    let expected_sizes = [1, 1, 2, 2, 4, 4, 4, 8];
    for (idx, &size) in expected_sizes.iter().enumerate() {
        let dt = DataType::from_u32(idx as u32).unwrap();
        assert_eq!(DataType::from_i32(idx as i32), Some(dt));
        assert_eq!(dt.as_u32(), idx as u32);
        assert_eq!(dt.size_bytes(), size);
        assert_eq!(dt.is_float(), idx >= 6);
        assert_eq!(dt.is_int(), idx < 6);
    }
    assert_eq!(DataType::from_u32(8), None);
    assert_eq!(DataType::from_i32(-1), None);
    assert_eq!(DataType::from_i32(8), None);
}
