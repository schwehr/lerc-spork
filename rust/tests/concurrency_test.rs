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

//! Multi-threaded concurrency and ThreadSanitizer (TSan) stress test for `lerc_rs`.

use std::ptr;
use std::thread;

use lerc_rs::c_types::{INFO_ARRAY_LEN, INFO_NUSES_NODATA_VALUE, INFO_VERSION};
use lerc_rs::error::DataType;
use lerc_rs::{
    lerc_computeCompressedSize, lerc_decode, lerc_decodeToDouble_4D, lerc_decode_4D, lerc_encode,
    lerc_encode_4D, lerc_getBlobInfo, lerc_getDataRanges,
};

#[test]
fn concurrent_encode_decode_across_versions_and_types() {
    let fpl_blob = include_bytes!("../testdata/valid/lerc2_v6_fpl_float_huffman_normal_64x64.lerc");
    let lerc1_blob =
        include_bytes!("../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc");

    let handles: Vec<_> = (0..8)
        .map(|tid| {
            thread::spawn(move || {
                for iter in 0..25 {
                    let seed = tid * 31 + iter * 17;
                    let src: Vec<i32> =
                        (0..128).map(|i| if i == 0 { -9999 } else { seed + i * 3 }).collect();
                    let uses_in = [1u8];
                    let nd_in = [-9999.0_f64];
                    let mut need = 0u32;

                    // SAFETY: Thread-local `src` and `&mut need` are valid, disjoint buffers.
                    let st_size = unsafe {
                        lerc_computeCompressedSize(
                            src.as_ptr().cast(),
                            DataType::Int.as_u32(),
                            2,
                            8,
                            8,
                            1,
                            0,
                            ptr::null(),
                            0.5,
                            &mut need,
                        )
                    };
                    assert_eq!(st_size, 0);

                    let mut blob = vec![0u8; need as usize + 64];
                    let mut written = 0u32;
                    // SAFETY: Thread-local inputs and disjoint `blob`/`written` outputs.
                    let st_enc = unsafe {
                        lerc_encode_4D(
                            src.as_ptr().cast(),
                            DataType::Int.as_u32(),
                            2,
                            8,
                            8,
                            1,
                            0,
                            ptr::null(),
                            1.5,
                            blob.as_mut_ptr(),
                            blob.len() as u32,
                            &mut written,
                            uses_in.as_ptr(),
                            nd_in.as_ptr(),
                        )
                    };
                    assert_eq!(st_enc, 0);

                    let mut info = [0u32; INFO_ARRAY_LEN];
                    let mut range = [0.0f64; 3];
                    // SAFETY: Valid `blob[..written]` and disjoint `info`/`range` outputs.
                    let st_info = unsafe {
                        lerc_getBlobInfo(
                            blob.as_ptr(),
                            written,
                            info.as_mut_ptr(),
                            range.as_mut_ptr(),
                            INFO_ARRAY_LEN as i32,
                            3,
                        )
                    };
                    assert_eq!(st_info, 0);
                    assert_eq!(info[INFO_VERSION], 6);
                    assert_eq!(info[INFO_NUSES_NODATA_VALUE], 1);

                    let mut dec = vec![0i32; 128];
                    let mut dec_mask = vec![0u8; 64];
                    let mut uses_out = [0u8; 1];
                    let mut nd_out = [0.0f64; 1];
                    // SAFETY: Disjoint thread-local decode outputs sized for `2x8x8x1`.
                    let st_dec4 = unsafe {
                        lerc_decode_4D(
                            blob.as_ptr(),
                            written,
                            1,
                            dec_mask.as_mut_ptr(),
                            2,
                            8,
                            8,
                            1,
                            DataType::Int.as_u32(),
                            dec.as_mut_ptr().cast(),
                            uses_out.as_mut_ptr(),
                            nd_out.as_mut_ptr(),
                        )
                    };
                    assert_eq!(st_dec4, 0);
                    assert_eq!(dec[0], -9999);
                    assert_eq!(dec[1], src[1]);

                    let mut dec_dbl = vec![0.0f64; 128];
                    // SAFETY: Disjoint thread-local double output buffers sized for `2x8x8x1`.
                    let st_dbl4 = unsafe {
                        lerc_decodeToDouble_4D(
                            blob.as_ptr(),
                            written,
                            1,
                            dec_mask.as_mut_ptr(),
                            2,
                            8,
                            8,
                            1,
                            dec_dbl.as_mut_ptr(),
                            uses_out.as_mut_ptr(),
                            nd_out.as_mut_ptr(),
                        )
                    };
                    assert_eq!(st_dbl4, 0);
                    assert_eq!(dec_dbl[0], -9999.0);

                    // Concurrent shared read-only fixture decodes (FPL + LERC1 + non-4D round-trip).
                    let mut fpl_dec = vec![0.0f32; 64 * 64];
                    // SAFETY: Shared immutable `fpl_blob` decoded into thread-local `fpl_dec`.
                    let st_fpl = unsafe {
                        lerc_decode(
                            fpl_blob.as_ptr(),
                            fpl_blob.len() as u32,
                            0,
                            ptr::null_mut(),
                            1,
                            64,
                            64,
                            1,
                            DataType::Float.as_u32(),
                            fpl_dec.as_mut_ptr().cast(),
                        )
                    };
                    assert_eq!(st_fpl, 0);

                    let mut fpl_re = vec![0u8; fpl_blob.len() + 256];
                    let mut fpl_w = 0u32;
                    // SAFETY: Thread-local `fpl_dec` encoded into disjoint `fpl_re`/`fpl_w`.
                    let st_re = unsafe {
                        lerc_encode(
                            fpl_dec.as_ptr().cast(),
                            DataType::Float.as_u32(),
                            1,
                            64,
                            64,
                            1,
                            0,
                            ptr::null(),
                            0.0,
                            fpl_re.as_mut_ptr(),
                            fpl_re.len() as u32,
                            &mut fpl_w,
                        )
                    };
                    assert_eq!(st_re, 0);

                    let mut l1_mins = [0.0f64; 2];
                    let mut l1_maxs = [0.0f64; 2];
                    let mut l1_info = [0u32; INFO_ARRAY_LEN];
                    // SAFETY: Shared immutable `lerc1_blob` read into thread-local `l1_info`.
                    let st_l1 = unsafe {
                        lerc_getBlobInfo(
                            lerc1_blob.as_ptr(),
                            lerc1_blob.len() as u32,
                            l1_info.as_mut_ptr(),
                            ptr::null_mut(),
                            INFO_ARRAY_LEN as i32,
                            0,
                        )
                    };
                    assert_eq!(st_l1, 0);

                    // SAFETY: Thread-local `fpl_re` and disjoint `l1_mins`/`l1_maxs`.
                    let st_ranges = unsafe {
                        lerc_getDataRanges(
                            fpl_re.as_ptr(),
                            fpl_w,
                            1,
                            1,
                            l1_mins.as_mut_ptr(),
                            l1_maxs.as_mut_ptr(),
                        )
                    };
                    assert_eq!(st_ranges, 0);
                }
            })
        })
        .collect();

    for h in handles {
        h.join().unwrap();
    }
}
