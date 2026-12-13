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

use alloc::vec;
use alloc::vec::Vec;
use core::mem::MaybeUninit;
use core::ptr;

use super::*;
use crate::c_types::{
    DATA_RANGE_ARRAY_LEN, DATA_RANGE_MAX_ZERR_USED, DATA_RANGE_ZMAX, DATA_RANGE_ZMIN,
    INFO_ARRAY_LEN, INFO_BLOB_SIZE, INFO_DATA_TYPE, INFO_NBANDS, INFO_NCOLS, INFO_NDEPTH,
    INFO_NMASKS, INFO_NROWS, INFO_NUSES_NODATA_VALUE, INFO_NVALID_PIXELS, INFO_VERSION,
};

#[test]
fn ffi_guard_catches_panics_and_maps_status() {
    assert_eq!(ffi_guard(|| Ok(())), ErrCode::Ok.as_status());
    assert_eq!(ffi_guard(|| Err(ErrCode::HasNoData)), ErrCode::HasNoData.as_status());
    assert_eq!(ffi_guard(|| panic!("intentional FFI test panic")), ErrCode::Failed.as_status());
}

#[test]
fn ffi_out_bytes_and_pointer_helpers() {
    let mut uninit = [MaybeUninit::<u8>::new(0xEE); 9];
    let mut sink = OutBytes::new(&mut uninit);
    assert_eq!(sink.len(), 9);
    assert_eq!(sink.as_write_bytes_mut().len(), 9);
    assert_eq!(sink.with_zeroed_range(0..10, |_| Ok(())), Err(ErrCode::Failed));
    assert_eq!(sink.with_prefix_and_zeroed_tail(10, 1, |_, _| Ok(())), Err(ErrCode::Failed));
    assert_eq!(sink.with_prefix_and_zeroed_tail(5, 5, |_, _| Ok(())), Err(ErrCode::Failed));
    sink.with_zeroed_range(1..4, |s| {
        s[0] = 42;
        Ok(())
    })
    .unwrap();
    sink.with_prefix_and_zeroed_tail(5, 3, |prefix, tail| {
        prefix[0].write(7);
        tail[2] = 9;
        Ok(())
    })
    .unwrap();
    // SAFETY: Slots 0, 1, 7, and 8 are initialized (pre-filled `0xEE` + range/tail writes).
    unsafe {
        assert_eq!(uninit[0].assume_init(), 7);
        assert_eq!(uninit[1].assume_init(), 42);
        assert_eq!(uninit[7].assume_init(), 9);
        assert_eq!(uninit[8].assume_init(), 0xEE);
    }

    // SAFETY: Null passed intentionally to check null guard.
    assert_eq!(unsafe { raw_read_bytes(ptr::null(), 4) }, Err(ErrCode::WrongParam));
    // SAFETY: Null passed intentionally to check null guard.
    assert_eq!(unsafe { raw_out_bytes(ptr::null_mut(), 4) }.err(), Some(ErrCode::WrongParam));
    // SAFETY: Null passed intentionally to check null guard.
    assert!(unsafe { raw_unaligned_slots_opt::<c_uint, 4>(ptr::null_mut(), 2) }.unwrap().is_none());
    // SAFETY: Null passed intentionally to check null guard.
    assert!(unsafe { raw_uninit_u8_opt(ptr::null_mut(), 2) }.unwrap().is_none());
    // SAFETY: Null passed intentionally to check null guard.
    assert_eq!(unsafe { check_out_u32(ptr::null_mut()) }, Err(ErrCode::WrongParam));

    let mut raw_u32 = [0x1122_3344u32; 4];
    // SAFETY: `mis_u32` lies within `[u32; 4]` (offset +1 byte) with >= 4 bytes remaining.
    let mis_u32 = unsafe { raw_u32.as_mut_ptr().cast::<u8>().add(1).cast::<u32>() };
    // SAFETY: `mis_u32` points to 4 writable bytes inside `raw_u32`.
    assert_eq!(unsafe { check_out_u32(mis_u32) }, Ok(()));
    // SAFETY: `mis_u32` points to 4 writable bytes inside `raw_u32`.
    assert!(unsafe { raw_unaligned_slots_opt::<c_uint, 4>(mis_u32, 1) }.unwrap().is_some());

    // SAFETY: Non-dereferencing address arithmetic tests overflow in `ByteRange::from_ptr`.
    let max_ptr = ptr::without_provenance::<u8>(usize::MAX - 2);
    assert_eq!(ByteRange::from_ptr(max_ptr, 8).err(), Some(ErrCode::WrongParam));
    let r0 = ByteRange::from_ptr(raw_u32.as_ptr(), 8).unwrap();
    let r1 = ByteRange::from_ptr(mis_u32, 4).unwrap();
    assert_eq!(ensure_disjoint(&[Some(r0), Some(r1)], &[]), Err(ErrCode::WrongParam));
    assert_eq!(ensure_disjoint(&[Some(r0)], &[Some(r1)]), Err(ErrCode::WrongParam));
}

#[test]
fn ffi_all_12_functions_roundtrip_and_errors() {
    let data: [i16; 12] = [10, 20, 30, 40, 50, 60, -10, -20, -30, -40, -50, -60];
    let masks: [u8; 6] = [1, 1, 1, 1, 1, 0];
    let mut need: u32 = 999;

    // 1. ComputeSize (default v6)
    // SAFETY: Valid aligned local arrays sized for `2x3x1x2` (`i16`) + `2` masks.
    let st_sz = unsafe {
        lerc_computeCompressedSize(
            data.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            2,
            masks.as_ptr(),
            0.5,
            &mut need,
        )
    };
    assert_eq!(st_sz, ErrCode::Ok.as_status());
    assert!(need > 0);

    // 2. Encode (default v6)
    let mut blob = vec![MaybeUninit::<u8>::uninit(); need as usize + 8];
    let mut written: u32 = 999;
    // SAFETY: Disjoint `data`/`masks` inputs and `blob`/`written` outputs.
    let st_enc = unsafe {
        lerc_encode(
            data.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            2,
            masks.as_ptr(),
            0.5,
            blob.as_mut_ptr().cast(),
            blob.len() as u32,
            &mut written,
        )
    };
    assert_eq!(st_enc, ErrCode::Ok.as_status());
    assert_eq!(written, need);
    // SAFETY: `lerc_encode` wrote `written` initialized bytes to `blob[..written]`.
    let blob_init: Vec<u8> =
        blob[..written as usize].iter().map(|b| unsafe { b.assume_init() }).collect();

    // 3-4. ForVersion (v4)
    let mut need_v4: u32 = 0;
    // SAFETY: Valid local arrays for v4 size calculation.
    let st_v4_sz = unsafe {
        lerc_computeCompressedSizeForVersion(
            data.as_ptr().cast(),
            4,
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            1,
            masks.as_ptr(),
            0.5,
            &mut need_v4,
        )
    };
    assert_eq!(st_v4_sz, ErrCode::Ok.as_status());

    let mut blob_v4 = vec![0u8; need_v4 as usize];
    let mut w_v4: u32 = 0;
    // SAFETY: Disjoint v4 output buffer sized from `need_v4`.
    let st_v4 = unsafe {
        lerc_encodeForVersion(
            data.as_ptr().cast(),
            4,
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            1,
            masks.as_ptr(),
            0.5,
            blob_v4.as_mut_ptr(),
            blob_v4.len() as u32,
            &mut w_v4,
        )
    };
    assert_eq!(st_v4, ErrCode::Ok.as_status());

    // 5. getBlobInfo (both, info-only, range-only)
    let mut info = [0u32; INFO_ARRAY_LEN];
    let mut ranges = [0.0f64; DATA_RANGE_ARRAY_LEN];
    // SAFETY: Valid `blob_init` and disjoint `info`/`ranges` outputs.
    let st_info = unsafe {
        lerc_getBlobInfo(
            blob_init.as_ptr(),
            written,
            info.as_mut_ptr(),
            ranges.as_mut_ptr(),
            INFO_ARRAY_LEN as i32,
            DATA_RANGE_ARRAY_LEN as i32,
        )
    };
    assert_eq!(st_info, ErrCode::Ok.as_status());
    assert_eq!(info[INFO_VERSION], 6);
    assert_eq!(info[INFO_DATA_TYPE], DataType::Short.as_u32());
    assert_eq!(info[INFO_NDEPTH], 2);
    assert_eq!(info[INFO_NCOLS], 3);
    assert_eq!(info[INFO_NROWS], 1);
    assert_eq!(info[INFO_NBANDS], 2);
    assert_eq!(info[INFO_NVALID_PIXELS], 3);
    assert_eq!(info[INFO_BLOB_SIZE], written);
    assert_eq!(info[INFO_NMASKS], 2);
    assert_eq!(info[INFO_NUSES_NODATA_VALUE], 0);
    assert_eq!(ranges[DATA_RANGE_ZMIN], -40.0);
    assert_eq!(ranges[DATA_RANGE_ZMAX], 60.0);
    assert_eq!(ranges[DATA_RANGE_MAX_ZERR_USED], 0.5);

    // SAFETY: Valid partial `infoArray`-only query.
    let st_info_only = unsafe {
        lerc_getBlobInfo(blob_init.as_ptr(), written, info.as_mut_ptr(), ptr::null_mut(), 4, 0)
    };
    assert_eq!(st_info_only, ErrCode::Ok.as_status());
    // SAFETY: Valid partial `dataRangeArray`-only query.
    let st_range_only = unsafe {
        lerc_getBlobInfo(blob_init.as_ptr(), written, ptr::null_mut(), ranges.as_mut_ptr(), 0, 3)
    };
    assert_eq!(st_range_only, ErrCode::Ok.as_status());

    // 6. getDataRanges into MaybeUninit buffers + read-back verification.
    let mut mins = [MaybeUninit::<f64>::uninit(); 4];
    let mut maxs = [MaybeUninit::<f64>::uninit(); 4];
    // SAFETY: Disjoint `mins`/`maxs` allocations sized `nDepth * nBands = 4`.
    let st_dr = unsafe {
        lerc_getDataRanges(
            blob_init.as_ptr(),
            written,
            2,
            2,
            mins.as_mut_ptr().cast(),
            maxs.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st_dr, ErrCode::Ok.as_status());
    // SAFETY: `lerc_getDataRanges` populated all `4` elements of `mins` and `maxs`.
    let (mins_init, maxs_init) = unsafe {
        (
            mins.iter().map(|v| v.assume_init()).collect::<Vec<_>>(),
            maxs.iter().map(|v| v.assume_init()).collect::<Vec<_>>(),
        )
    };
    assert_eq!(mins_init, [10.0, 20.0, -30.0, -40.0]);
    assert_eq!(maxs_init, [50.0, 60.0, -10.0, -20.0]);

    // 7-8. decode + decodeToDouble into MaybeUninit buffers + full value/mask assertions.
    let mut dec = [MaybeUninit::<i16>::uninit(); 12];
    let mut dec_masks = [MaybeUninit::<u8>::uninit(); 6];
    // SAFETY: Disjoint `dec` and `dec_masks` `MaybeUninit` buffers sized for `2x3x1x2`.
    let st_dec = unsafe {
        lerc_decode(
            blob_init.as_ptr(),
            written,
            2,
            dec_masks.as_mut_ptr().cast(),
            2,
            3,
            1,
            2,
            DataType::Short.as_u32(),
            dec.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st_dec, ErrCode::Ok.as_status());
    // SAFETY: `lerc_decode` initialized all 12 elements of `dec` and 6 bytes of `dec_masks`.
    let (dec_init, masks_init) = unsafe {
        (
            dec.iter().map(|v| v.assume_init()).collect::<Vec<_>>(),
            dec_masks.iter().map(|v| v.assume_init()).collect::<Vec<_>>(),
        )
    };
    assert_eq!(masks_init, masks);
    assert_eq!(dec_init, [10, 20, 30, 40, 50, 60, -10, -20, -30, -40, 0, 0]);

    let mut dec_dbl = [MaybeUninit::<f64>::uninit(); 12];
    // SAFETY: Disjoint `dec_dbl` and `dec_masks` `MaybeUninit` buffers sized for `2x3x1x2`.
    let st_dbl = unsafe {
        lerc_decodeToDouble(
            blob_init.as_ptr(),
            written,
            2,
            dec_masks.as_mut_ptr().cast(),
            2,
            3,
            1,
            2,
            dec_dbl.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st_dbl, ErrCode::Ok.as_status());
    // SAFETY: `lerc_decodeToDouble` initialized all 12 `f64` elements of `dec_dbl`.
    let dbl_init: Vec<f64> = dec_dbl.iter().map(|v| unsafe { v.assume_init() }).collect();
    assert_eq!(
        dbl_init,
        [10.0, 20.0, 30.0, 40.0, 50.0, 60.0, -10.0, -20.0, -30.0, -40.0, 0.0, 0.0]
    );

    // 9-12. 4D computeSize + encode_4D + decode_4D + decodeToDouble_4D
    let d4: [i32; 8] = [-999, 10, 20, 30, 40, 50, 60, 70];
    let uses_in = [1u8];
    let nd_in = [-999.0_f64];
    let mut need_4d: u32 = 0;
    // SAFETY: Valid 4D buffers for `2x2x2x1`.
    let st_4d_sz = unsafe {
        lerc_computeCompressedSize_4D(
            d4.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            1,
            0,
            ptr::null(),
            2.0,
            &mut need_4d,
            uses_in.as_ptr(),
            nd_in.as_ptr(),
        )
    };
    assert_eq!(st_4d_sz, ErrCode::Ok.as_status());

    let mut blob_4d = vec![0u8; need_4d as usize];
    let mut w_4d: u32 = 0;
    // SAFETY: Disjoint 4D encode inputs and outputs.
    let st_4d_enc = unsafe {
        lerc_encode_4D(
            d4.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            1,
            0,
            ptr::null(),
            2.0,
            blob_4d.as_mut_ptr(),
            blob_4d.len() as u32,
            &mut w_4d,
            uses_in.as_ptr(),
            nd_in.as_ptr(),
        )
    };
    assert_eq!(st_4d_enc, ErrCode::Ok.as_status());

    let mut dec_4d = [0i32; 8];
    let mut mask_4d = [0u8; 4];
    let mut uses_out = [0u8; 1];
    let mut nd_out = [0.0f64; 1];
    // SAFETY: Disjoint 4D decode outputs.
    let st_4d_dec = unsafe {
        lerc_decode_4D(
            blob_4d.as_ptr(),
            w_4d,
            1,
            mask_4d.as_mut_ptr(),
            2,
            2,
            2,
            1,
            DataType::Int.as_u32(),
            dec_4d.as_mut_ptr().cast(),
            uses_out.as_mut_ptr(),
            nd_out.as_mut_ptr(),
        )
    };
    assert_eq!(st_4d_dec, ErrCode::Ok.as_status());
    assert_eq!(uses_out, [1]);
    assert_eq!(nd_out, [-999.0]);
    assert_eq!(dec_4d[0], -999);

    let mut dec_4d_dbl = [0.0f64; 8];
    // SAFETY: Disjoint 4D `decodeToDouble_4D` outputs.
    let st_4d_dbl = unsafe {
        lerc_decodeToDouble_4D(
            blob_4d.as_ptr(),
            w_4d,
            1,
            mask_4d.as_mut_ptr(),
            2,
            2,
            2,
            1,
            dec_4d_dbl.as_mut_ptr(),
            uses_out.as_mut_ptr(),
            nd_out.as_mut_ptr(),
        )
    };
    assert_eq!(st_4d_dbl, ErrCode::Ok.as_status());
    assert_eq!(dec_4d_dbl[0], -999.0);

    // Null / invalid / wrong-size / overlap / unaligned error & compatibility checks.
    // SAFETY: Null `pData` test.
    let st = unsafe {
        lerc_computeCompressedSize(ptr::null(), 1, 1, 1, 1, 1, 0, ptr::null(), 0.0, &mut need)
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    // SAFETY: Null `pOutBuffer` test.
    let st = unsafe {
        lerc_encode(
            data.as_ptr().cast(),
            2,
            2,
            3,
            1,
            2,
            0,
            ptr::null(),
            0.0,
            ptr::null_mut(),
            0,
            &mut written,
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    // SAFETY: Overflowing `60_000 x 60_000` dimensions test.
    let st = unsafe {
        lerc_computeCompressedSize(
            data.as_ptr().cast(),
            2,
            2,
            60_000,
            60_000,
            1,
            0,
            ptr::null(),
            0.0,
            &mut need,
        )
    };
    assert_eq!(st, ErrCode::DimensionsTooLarge.as_status());
    // SAFETY: Null `pLercBlob` in `getBlobInfo`.
    let st =
        unsafe { lerc_getBlobInfo(ptr::null(), 10, info.as_mut_ptr(), ptr::null_mut(), 11, 0) };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    // SAFETY: Null `pLercBlob` in `getDataRanges`.
    let st = unsafe {
        lerc_getDataRanges(
            ptr::null(),
            10,
            1,
            1,
            mins.as_mut_ptr().cast(),
            maxs.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    // SAFETY: Null `pLercBlob` in `lerc_decode`.
    let st = unsafe {
        lerc_decode(ptr::null(), 10, 0, ptr::null_mut(), 1, 1, 1, 1, 0, dec.as_mut_ptr().cast())
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    // SAFETY: Null `pLercBlob` in `lerc_decodeToDouble`.
    let st = unsafe {
        lerc_decodeToDouble(
            ptr::null(),
            10,
            0,
            ptr::null_mut(),
            1,
            1,
            1,
            1,
            dec_dbl.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());

    let blob_len = blob_init.len() as u32;
    // Unaligned `decodeToDouble` output pointer succeeds cleanly (C++ compatibility).
    let mut unaligned_dbl_buf = [0u8; 12 * 8 + 4];
    // SAFETY: Points within `unaligned_dbl_buf` with `12 * 8` writable bytes remaining.
    let unaligned_dbl = unsafe { unaligned_dbl_buf.as_mut_ptr().add(1).cast::<c_double>() };
    // SAFETY: Valid inputs/outputs; `unaligned_dbl` has `12 * 8` bytes available.
    let st_unaligned_dbl = unsafe {
        lerc_decodeToDouble(
            blob_init.as_ptr(),
            blob_len,
            2,
            dec_masks.as_mut_ptr().cast(),
            2,
            3,
            1,
            2,
            unaligned_dbl,
        )
    };
    assert_eq!(st_unaligned_dbl, ErrCode::Ok.as_status());
    let first_dbl = f64::from_ne_bytes(unaligned_dbl_buf[1..9].try_into().expect("8 bytes in buf"));
    assert_eq!(first_dbl, 10.0);

    // SAFETY: Strict `nBands` mismatch in `lerc_decodeToDouble` returns `Failed`.
    let st = unsafe {
        lerc_decodeToDouble(
            blob_init.as_ptr(),
            blob_len,
            1,
            dec_masks.as_mut_ptr().cast(),
            2,
            3,
            1,
            1,
            dec_dbl.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::Failed.as_status());
    // SAFETY: Missing `pValidBytes` when `nMasks = 2` returns `WrongParam`.
    let st = unsafe {
        lerc_decode(
            blob_init.as_ptr(),
            blob_len,
            2,
            ptr::null_mut(),
            2,
            3,
            1,
            2,
            DataType::Short.as_u32(),
            dec.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
}

#[test]
fn ffi_overlap_unaligned_and_lazy_4d_contracts() {
    let data: [i16; 12] = [10, 20, 30, 40, 50, 60, -10, -20, -30, -40, -50, -60];
    let masks: [u8; 6] = [1, 1, 1, 1, 1, 0];

    // 1. Misaligned `numBytes` succeeds cleanly.
    let mut num_buf = [0xAAu8; 8];
    // SAFETY: `mis_num` is inside `num_buf` with >= 4 bytes remaining.
    let mis_num = unsafe { num_buf.as_mut_ptr().add(1).cast::<c_uint>() };
    // SAFETY: Valid disjoint inputs and unaligned 4-byte `mis_num`.
    let st_mis_sz = unsafe {
        lerc_computeCompressedSize(
            data.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            2,
            masks.as_ptr(),
            0.5,
            mis_num,
        )
    };
    assert_eq!(st_mis_sz, ErrCode::Ok.as_status());
    let need = u32::from_ne_bytes(num_buf[1..5].try_into().expect("4 bytes"));
    assert!(need > 0);

    // 2. Encode with overlapping `pData` and `pOutBuffer` rejected with `WrongParam`.
    let mut shared = vec![0u8; need as usize + 64];
    let mut written = 0u32;
    // SAFETY: Deliberate self-overlap to verify runtime overlap guard prevents aliasing UB.
    let st = unsafe {
        lerc_encode(
            shared.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            0,
            ptr::null(),
            0.5,
            shared.as_mut_ptr(),
            shared.len() as u32,
            &mut written,
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());

    // Encode normally for decode/info/range overlap + unaligned checks.
    let mut blob = vec![0u8; need as usize];
    // SAFETY: Disjoint valid buffers.
    let st = unsafe {
        lerc_encode(
            data.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            2,
            masks.as_ptr(),
            0.5,
            blob.as_mut_ptr(),
            blob.len() as u32,
            &mut written,
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());

    // 3. `lerc_getDataRanges(..., p, p)` aliasing rejected with `WrongParam` (zero UB).
    let mut rbuf = [0.0f64; 4];
    // SAFETY: Deliberately aliases `pMins == pMaxs`; guard rejects before forming `&mut`.
    let st = unsafe {
        lerc_getDataRanges(blob.as_ptr(), written, 2, 2, rbuf.as_mut_ptr(), rbuf.as_mut_ptr())
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());

    // Unaligned `getBlobInfo` + `getDataRanges` succeed cleanly.
    let mut info_raw = [0u8; INFO_ARRAY_LEN * 4 + 4];
    let mut range_raw = [0u8; DATA_RANGE_ARRAY_LEN * 8 + 4];
    let mut mins_raw = [0u8; 4 * 8 + 4];
    let mut maxs_raw = [0u8; 4 * 8 + 4];
    // SAFETY: Each offset pointer lies within its backing array with full capacity.
    let (info_p, range_p, mins_p, maxs_p) = unsafe {
        (
            info_raw.as_mut_ptr().add(1).cast::<c_uint>(),
            range_raw.as_mut_ptr().add(1).cast::<c_double>(),
            mins_raw.as_mut_ptr().add(1).cast::<c_double>(),
            maxs_raw.as_mut_ptr().add(1).cast::<c_double>(),
        )
    };
    // SAFETY: Disjoint valid unaligned buffers for `lerc_getBlobInfo`.
    let st = unsafe { lerc_getBlobInfo(blob.as_ptr(), written, info_p, range_p, 11, 3) };
    assert_eq!(st, ErrCode::Ok.as_status());
    assert_eq!(u32::from_ne_bytes(info_raw[1..5].try_into().expect("4")), 6);
    assert_eq!(f64::from_ne_bytes(range_raw[1..9].try_into().expect("8")), -40.0);
    // SAFETY: Disjoint valid unaligned buffers for `lerc_getDataRanges`.
    let st = unsafe { lerc_getDataRanges(blob.as_ptr(), written, 2, 2, mins_p, maxs_p) };
    assert_eq!(st, ErrCode::Ok.as_status());
    assert_eq!(f64::from_ne_bytes(mins_raw[1..9].try_into().expect("8")), 10.0);
    assert_eq!(f64::from_ne_bytes(maxs_raw[9..17].try_into().expect("8")), 60.0);

    // 4. `lerc_decode` with overlapping `pData` & `pValidBytes` or `pLercBlob` & `pData` -> `WrongParam`.
    let mut overlap_dec = vec![0u8; 64];
    // SAFETY: Deliberate overlap between `pData` and `pValidBytes`.
    let st = unsafe {
        lerc_decode(
            blob.as_ptr(),
            written,
            2,
            overlap_dec.as_mut_ptr(),
            2,
            3,
            1,
            2,
            DataType::Short.as_u32(),
            overlap_dec.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    let mut in_place_blob = blob.clone();
    in_place_blob.resize(128, 0);
    // SAFETY: Deliberate overlap between `pLercBlob` and `pData`.
    let st = unsafe {
        lerc_decode(
            in_place_blob.as_ptr(),
            written,
            0,
            ptr::null_mut(),
            2,
            3,
            1,
            2,
            DataType::Short.as_u32(),
            in_place_blob.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());

    // 5. M1 lazy 4D pointers:
    // (a) `pUsesNoData = null` or all zeros with dangling/misaligned `noDataValues` succeeds cleanly.
    let dangling_f64 = ptr::without_provenance::<c_double>(0x123);
    let uses_zero = [0u8, 0];
    let mut nd_sz = 0u32;
    // SAFETY: `pUsesNoData` is null, so `noDataValues` is never dereferenced.
    let st = unsafe {
        lerc_computeCompressedSize_4D(
            data.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            0,
            ptr::null(),
            0.5,
            &mut nd_sz,
            ptr::null(),
            dangling_f64,
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());
    // SAFETY: `uses_zero` is all `0`, so `noDataValues` is never dereferenced.
    let st = unsafe {
        lerc_computeCompressedSize_4D(
            data.as_ptr().cast(),
            DataType::Short.as_u32(),
            2,
            3,
            1,
            2,
            0,
            ptr::null(),
            0.5,
            &mut nd_sz,
            uses_zero.as_ptr(),
            dangling_f64,
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());

    // (b) `pUsesNoData = [0, 1]` with `MaybeUninit::uninit()` in inactive slot 0 reads only slot 1!
    let d4_2b: [i32; 16] = [1, 2, 3, 4, 5, 6, 7, 8, -999, 10, 20, 30, 40, 50, 60, 70];
    let uses_partial = [0u8, 1];
    let nd_partial = [MaybeUninit::<f64>::uninit(), MaybeUninit::new(-999.0)];
    let mut partial_sz = 0u32;
    // SAFETY: `nd_partial[1]` is initialized where `uses_partial[1] == 1`; slot 0 is never read.
    let st = unsafe {
        lerc_computeCompressedSize_4D(
            d4_2b.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            2,
            0,
            ptr::null(),
            2.0,
            &mut partial_sz,
            uses_partial.as_ptr(),
            nd_partial.as_ptr().cast(),
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());

    // (c) Non-4D blob passed to `lerc_decode_4D` and `lerc_decodeToDouble_4D` ignores
    // dangling/misaligned `pUsesNoData` / `noDataValues`.
    let dangling_u8_mut = ptr::without_provenance_mut::<u8>(0x321);
    let dangling_f64_mut = ptr::without_provenance_mut::<c_double>(0x123);
    let mut dec_s = [0i16; 12];
    let mut dec_m = [0u8; 6];
    let mut dec_d = [0.0f64; 12];
    // SAFETY: `blob` is non-4D (`n_uses_no_data_value == 0`), so 4D pointers are ignored.
    let st = unsafe {
        lerc_decode_4D(
            blob.as_ptr(),
            written,
            2,
            dec_m.as_mut_ptr(),
            2,
            3,
            1,
            2,
            DataType::Short.as_u32(),
            dec_s.as_mut_ptr().cast(),
            dangling_u8_mut,
            dangling_f64_mut,
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());
    // SAFETY: `blob` is non-4D (`n_uses_no_data_value == 0`), so 4D pointers are ignored.
    let st = unsafe {
        lerc_decodeToDouble_4D(
            blob.as_ptr(),
            written,
            2,
            dec_m.as_mut_ptr(),
            2,
            3,
            1,
            2,
            dec_d.as_mut_ptr(),
            dangling_u8_mut,
            dangling_f64_mut,
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());

    // (d) 4D blob rejects `pUsesNoData == noDataValues` overlap and null `noDataValues` (`HasNoData`).
    let d4_mixed: [i32; 8] = [-999, 10, 20, 30, 40, 50, 60, 70];
    let uses_4d_in = [1u8];
    let nd_4d_in = [-999.0f64];
    let mut b4_sz = 0u32;
    // SAFETY: Valid 4D encode size query.
    let st = unsafe {
        lerc_computeCompressedSize_4D(
            d4_mixed.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            1,
            0,
            ptr::null(),
            2.0,
            &mut b4_sz,
            uses_4d_in.as_ptr(),
            nd_4d_in.as_ptr(),
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());
    let mut b4 = vec![0u8; b4_sz as usize];
    let mut b4_w = 0u32;
    // SAFETY: Valid 4D encode into `b4`.
    let st = unsafe {
        lerc_encode_4D(
            d4_mixed.as_ptr().cast(),
            DataType::Int.as_u32(),
            2,
            2,
            2,
            1,
            0,
            ptr::null(),
            2.0,
            b4.as_mut_ptr(),
            b4.len() as u32,
            &mut b4_w,
            uses_4d_in.as_ptr(),
            nd_4d_in.as_ptr(),
        )
    };
    assert_eq!(st, ErrCode::Ok.as_status());
    let mut dec_i = [0i32; 8];
    let mut alias_nd = [0.0f64; 2];
    // SAFETY: Deliberate overlap between `pUsesNoData` and `noDataValues` rejected (`WrongParam`).
    let st = unsafe {
        lerc_decode_4D(
            b4.as_ptr(),
            b4_w,
            0,
            ptr::null_mut(),
            2,
            2,
            2,
            1,
            DataType::Int.as_u32(),
            dec_i.as_mut_ptr().cast(),
            alias_nd.as_mut_ptr().cast(),
            alias_nd.as_mut_ptr(),
        )
    };
    assert_eq!(st, ErrCode::WrongParam.as_status());
    // SAFETY: 4D blob with null `noDataValues` returns `HasNoData`.
    let st = unsafe {
        lerc_decodeToDouble_4D(
            b4.as_ptr(),
            b4_w,
            0,
            ptr::null_mut(),
            2,
            2,
            2,
            1,
            dec_d.as_mut_ptr(),
            ptr::null_mut(),
            ptr::null_mut(),
        )
    };
    assert_eq!(st, ErrCode::HasNoData.as_status());
}

#[test]
fn ffi_decode_mismatched_dims_on_tight_buffer_has_no_oob_write() {
    // Regression test for ASan heap-buffer-overflow when caller allocates `pData` sized to the
    // encoded 1x4x4x1 blob (64 B) while passing larger mismatched decode dimensions (nDepth=2).
    let src: [i32; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let mut need = 0u32;
    // SAFETY: Valid input array and disjoint `&mut need`.
    let st_sz = unsafe {
        lerc_computeCompressedSize(
            src.as_ptr().cast(),
            DataType::Int.as_u32(),
            1,
            4,
            4,
            1,
            0,
            ptr::null(),
            0.5,
            &mut need,
        )
    };
    assert_eq!(st_sz, ErrCode::Ok.as_status());
    let mut blob = vec![0u8; need as usize];
    let mut written = 0u32;
    // SAFETY: Valid disjoint input, output, and `&mut written`.
    let st_enc = unsafe {
        lerc_encode(
            src.as_ptr().cast(),
            DataType::Int.as_u32(),
            1,
            4,
            4,
            1,
            0,
            ptr::null(),
            0.5,
            blob.as_mut_ptr(),
            blob.len() as u32,
            &mut written,
        )
    };
    assert_eq!(st_enc, ErrCode::Ok.as_status());

    let mut tight_i32 = vec![-1i32; 16];
    for (depth, cols, rows) in [(2, 4, 4), (1, 5, 4), (1, 4, 5)] {
        // SAFETY: `tight_i32` is 64 B (`1x4x4x1`); mismatched dims must fail before touching `pData`.
        let st = unsafe {
            lerc_decode(
                blob.as_ptr(),
                written,
                0,
                ptr::null_mut(),
                depth,
                cols,
                rows,
                1,
                DataType::Int.as_u32(),
                tight_i32.as_mut_ptr().cast(),
            )
        };
        assert_eq!(st, ErrCode::Failed.as_status());
    }
    // Cross-datatype mismatch with a tighter 16-byte buffer must also reject before touching `pData`.
    let mut tight_i64_sized_for_i32 = vec![-1i32; 16];
    // SAFETY: Blob is `DT_Int`; requesting `DT_Double` returns `WrongParam` before accessing `pData`.
    let st_dt = unsafe {
        lerc_decode(
            blob.as_ptr(),
            written,
            0,
            ptr::null_mut(),
            1,
            4,
            4,
            1,
            DataType::Double.as_u32(),
            tight_i64_sized_for_i32.as_mut_ptr().cast(),
        )
    };
    assert_eq!(st_dt, ErrCode::WrongParam.as_status());
    assert!(tight_i32.iter().all(|&v| v == -1));
    assert!(tight_i64_sized_for_i32.iter().all(|&v| v == -1));

    let mut tight_f64 = vec![-1.0f64; 16];
    // SAFETY: Mismatched `nDepth=2` on `lerc_decodeToDouble` fails before touching `pData`.
    let st_dbl = unsafe {
        lerc_decodeToDouble(
            blob.as_ptr(),
            written,
            0,
            ptr::null_mut(),
            2,
            4,
            4,
            1,
            tight_f64.as_mut_ptr(),
        )
    };
    assert_eq!(st_dbl, ErrCode::Failed.as_status());
    assert!(tight_f64.iter().all(|&v| v == -1.0));

    // LERC1 4x4 fixture with tight 16-element buffer and mismatched caller `nCols=5` / `nRows=5`.
    let lerc1_blob =
        include_bytes!("../testdata/valid/lerc1_v0_two_band_masked_onlyzpart_4x4.lerc");
    let mut tight_f32 = vec![-1.0f32; 16];
    for (cols, rows) in [(5, 4), (4, 5)] {
        // SAFETY: Mismatched LERC1 dims fail in `peek_header` check before touching `pData`.
        let st_l1 = unsafe {
            lerc_decode(
                lerc1_blob.as_ptr(),
                lerc1_blob.len() as c_uint,
                0,
                ptr::null_mut(),
                1,
                cols,
                rows,
                1,
                DataType::Float.as_u32(),
                tight_f32.as_mut_ptr().cast(),
            )
        };
        assert_eq!(st_l1, ErrCode::Failed.as_status());
    }
    assert!(tight_f32.iter().all(|&v| v == -1.0));
}
