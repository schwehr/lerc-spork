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

//! Kani bounded model checking harnesses (`#[cfg(kani)]`) for the `unsafe` C ABI boundary
//! (`rust/src/ffi.rs`), proving pointer arithmetic, disjointness validation, unaligned reads/writes,
//! `OutBytes` slice conversions, and null/corrupt/overlap safety across all 12 `extern "C"` fns.

use super::*;
use crate::codec::{BlobInfo, EncodeParams, NoDataIn, NoDataOut};
use crate::lerc2::ranges::Lerc2BlobInfo;
use crate::limits::{WriteByte, WriteSlot};

// Pre-encoded valid 62-byte LERC2 v2 constant-tile blob (`1x1x1`, `UChar`, value = `42`).
const VALID_V2_1X1_UCHAR_42: [u8; 62] = [
    0x4c, 0x65, 0x72, 0x63, 0x32, 0x20, 0x02, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00,
    0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x3e, 0x00, 0x00, 0x00, 0x01, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe0, 0x3f, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x45, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x45, 0x40, 0x00, 0x00, 0x00, 0x00,
];

// Compositional stubs at the `#![forbid(unsafe_code)]`, Verus-verified `codec` boundary.
// Each stub actively reads caller input slices and writes into caller output sinks so Kani
// verifies every raw-pointer slice assembled by `unsafe` in `ffi.rs`.
fn stub_compute_compressed_size(
    data: &[u8],
    _params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
) -> LercResult<u32> {
    if data.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    let _ = data[0];
    if let Some(vb) = valid_bytes
        && !vb.is_empty()
    {
        let _ = vb[0];
    }
    if let Some(uses) = no_data.uses_no_data
        && !uses.is_empty()
        && uses[0] != 0
        && let Some(vals) = no_data.no_data_values
        && !vals.is_empty()
    {
        let _ = vals[0];
    }
    Ok(VALID_V2_1X1_UCHAR_42.len() as u32)
}

fn stub_encode<O: ByteSink + ?Sized>(
    data: &[u8],
    _params: EncodeParams,
    valid_bytes: Option<&[u8]>,
    no_data: NoDataIn<'_>,
    out: &mut O,
) -> LercResult<u32> {
    if data.is_empty() || out.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    let _ = data[0];
    if let Some(vb) = valid_bytes
        && !vb.is_empty()
    {
        let _ = vb[0];
    }
    if let Some(uses) = no_data.uses_no_data
        && !uses.is_empty()
        && uses[0] != 0
        && let Some(vals) = no_data.no_data_values
        && !vals.is_empty()
    {
        let _ = vals[0];
    }
    if out.len() < VALID_V2_1X1_UCHAR_42.len() {
        return Err(ErrCode::BufferTooSmall);
    }
    out.copy_from_slice_at(0, &VALID_V2_1X1_UCHAR_42)?;
    Ok(VALID_V2_1X1_UCHAR_42.len() as u32)
}

#[allow(clippy::too_many_arguments)]
fn stub_decode_lerc2_with_info<O: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    blob: &[u8],
    _info: &Lerc2BlobInfo,
    _n_masks: i32,
    valid_bytes: Option<&mut O>,
    _n_depth: i32,
    _n_cols: i32,
    _n_rows: i32,
    _n_bands: i32,
    _n_pix: usize,
    _band_bytes: usize,
    _dt: DataType,
    dst: &mut O,
    no_data: NoDataOut<'_, U, F>,
) -> LercResult<()> {
    if blob.is_empty() || dst.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    dst.copy_from_slice_at(0, &[42u8])?;
    if let Some(vb) = valid_bytes
        && !vb.is_empty()
    {
        vb.copy_from_slice_at(0, &[1u8])?;
    }
    if let Some(uses) = no_data.uses_no_data
        && !uses.is_empty()
    {
        uses[0].write_slot(0u8);
    }
    if let Some(vals) = no_data.no_data_values
        && !vals.is_empty()
    {
        vals[0].write_slot(0.0_f64);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn stub_decode_to_double_with_info<O: ByteSink + ?Sized, U: WriteSlot<u8>, F: WriteSlot<f64>>(
    blob: &[u8],
    _info: &BlobInfo,
    _n_masks: i32,
    valid_bytes: Option<&mut O>,
    _n_depth: i32,
    _n_cols: i32,
    _n_rows: i32,
    _n_bands: i32,
    dst: &mut O,
    no_data: NoDataOut<'_, U, F>,
) -> LercResult<()> {
    if blob.is_empty() || dst.len() < 8 {
        return Err(ErrCode::WrongParam);
    }
    dst.copy_from_slice_at(0, &42.0_f64.to_le_bytes())?;
    if let Some(vb) = valid_bytes
        && !vb.is_empty()
    {
        vb.copy_from_slice_at(0, &[1u8])?;
    }
    if let Some(uses) = no_data.uses_no_data
        && !uses.is_empty()
    {
        uses[0].write_slot(0u8);
    }
    if let Some(vals) = no_data.no_data_values
        && !vals.is_empty()
    {
        vals[0].write_slot(0.0_f64);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn stub_decode_bands<B: WriteByte>(
    blob: &[u8],
    _n_cols: i32,
    _n_rows: i32,
    _n_bands: i32,
    _n_masks: i32,
    _data_type: DataType,
    dst: &mut [B],
    valid_bytes: Option<&mut [B]>,
) -> LercResult<()> {
    if blob.is_empty() || dst.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    dst[0].write_byte(42);
    if let Some(vb) = valid_bytes
        && !vb.is_empty()
    {
        vb[0].write_byte(1);
    }
    Ok(())
}

fn stub_get_blob_info(blob: &[u8]) -> LercResult<BlobInfo> {
    if blob.len() < 62 || &blob[..6] != b"Lerc2 " {
        return Err(ErrCode::Failed);
    }
    Ok(BlobInfo {
        version: 2,
        dt: DataType::UChar,
        n_depth: 1,
        n_cols: 1,
        n_rows: 1,
        n_bands: 1,
        num_valid_pixel: 1,
        blob_size: 62,
        n_masks: 0,
        n_uses_no_data_value: 0,
        max_z_error: 0.5,
        z_min: 42.0,
        z_max: 42.0,
    })
}

fn stub_get_data_ranges<S: WriteSlot<f64>>(
    blob: &[u8],
    n_depth: i32,
    n_bands: i32,
    mins: &mut [S],
    maxs: &mut [S],
) -> LercResult<()> {
    if blob.len() < 62 || &blob[..6] != b"Lerc2 " || n_depth <= 0 || n_bands <= 0 {
        return Err(ErrCode::Failed);
    }
    if mins.is_empty() || maxs.is_empty() {
        return Err(ErrCode::WrongParam);
    }
    mins[0].write_slot(42.0);
    maxs[0].write_slot(42.0);
    Ok(())
}

fn stub_lerc2_get_blob_info(
    blob: &[u8],
    _band_ranges: Option<crate::lerc1::BandRanges<'_, f64>>,
) -> LercResult<Lerc2BlobInfo> {
    if blob.len() < 62 || &blob[..6] != b"Lerc2 " {
        return Err(ErrCode::Failed);
    }
    Ok(Lerc2BlobInfo {
        version: 2,
        dt: DataType::UChar,
        n_depth: 1,
        n_cols: 1,
        n_rows: 1,
        n_bands: 1,
        num_valid_pixel: 1,
        blob_size: 62,
        n_masks: 0,
        n_uses_no_data_value: 0,
        max_z_error: 0.5,
        z_min: 42.0,
        z_max: 42.0,
    })
}

fn stub_lerc1_peek_header(blob: &[u8]) -> LercResult<crate::lerc1::cntz_image::CntZHeader> {
    if blob.len() < 67 || &blob[..9] != b"CntZImage" {
        return Err(ErrCode::Failed);
    }
    Ok(crate::lerc1::cntz_image::CntZHeader { width: 1, height: 1, max_z_error: 0.0 })
}

#[kani::proof]
#[kani::unwind(8)]
fn kani_ffi_byte_range_and_ensure_disjoint() {
    let mut buf = [0u8; 16];
    let base = buf.as_mut_ptr();

    let off1: usize = kani::any();
    let len1: usize = kani::any();
    let off2: usize = kani::any();
    let len2: usize = kani::any();
    kani::assume(off1 <= 16 && len1 <= 16 && off1 + len1 <= 16);
    kani::assume(off2 <= 16 && len2 <= 16 && off2 + len2 <= 16);

    // SAFETY: `off1`, `off2` stay inside `buf`.
    let p1 = unsafe { base.add(off1) };
    // SAFETY: `off2` stays inside `buf`.
    let p2 = unsafe { base.add(off2) };
    let r1 = ByteRange::from_ptr(p1, len1).unwrap();
    let r2 = ByteRange::from_ptr(p2, len2).unwrap();

    let disjoint_math = off1 + len1 <= off2 || off2 + len2 <= off1;
    assert_eq!(!r1.overlaps(r2), disjoint_math);
    assert_eq!(ensure_disjoint(&[Some(r1), Some(r2)], &[]).is_ok(), disjoint_math);
    assert_eq!(ensure_disjoint(&[Some(r1)], &[Some(r2)]).is_ok(), disjoint_math);

    // Address wrap-around must fail with `WrongParam` rather than silently wrapping.
    let overflow_ptr = core::ptr::without_provenance::<u8>(usize::MAX - 3);
    assert_eq!(ByteRange::from_ptr(overflow_ptr, 8).err(), Some(ErrCode::WrongParam));
}

#[kani::proof]
#[kani::unwind(10)]
fn kani_ffi_unaligned_slot_misaligned_u32_f64() {
    let mut backing = [0u8; 24];
    let off: usize = kani::any();
    kani::assume(off <= 3);

    // Misaligned `*mut c_uint` (4-byte unaligned writes).
    // SAFETY: `off + 8 <= 24`.
    let p_u32 = unsafe { backing.as_mut_ptr().add(off).cast::<c_uint>() };
    let slots_u32 = unsafe { raw_unaligned_slots_opt::<c_uint, 4>(p_u32, 2) }.unwrap().unwrap();
    let v0: u32 = kani::any();
    let v1: u32 = kani::any();
    slots_u32[0].write_slot(v0);
    slots_u32[1].write_slot(v1);
    assert_eq!(u32::from_ne_bytes(backing[off..off + 4].try_into().unwrap()), v0);
    assert_eq!(u32::from_ne_bytes(backing[off + 4..off + 8].try_into().unwrap()), v1);

    // Misaligned `*mut c_double` (8-byte unaligned writes).
    // SAFETY: `off + 16 <= 24`.
    let p_f64 = unsafe { backing.as_mut_ptr().add(off).cast::<c_double>() };
    let slots_f64 = unsafe { raw_unaligned_slots_opt::<c_double, 8>(p_f64, 2) }.unwrap().unwrap();
    let f0: f64 = kani::any();
    slots_f64[0].write_slot(f0);
    assert_eq!(backing[off..off + 8], f0.to_ne_bytes());

    // Null pointer returns `Ok(None)`; length > `isize::MAX / N` fails cleanly.
    assert!(unsafe { raw_unaligned_slots_opt::<c_uint, 4>(core::ptr::null_mut(), 4) }
        .unwrap()
        .is_none());
    assert!(unsafe { raw_unaligned_slots_opt::<c_uint, 4>(p_u32, usize::MAX / 2) }.is_err());
}

#[kani::proof]
#[kani::unwind(12)]
fn kani_ffi_out_bytes_and_raw_helpers() {
    let mut storage = [MaybeUninit::<u8>::uninit(); 12];
    {
        let mut sink = OutBytes::new(&mut storage);
        assert_eq!(sink.len(), 12);
        let src: [u8; 4] = kani::any();
        let off: usize = kani::any();
        kani::assume(off <= 12);
        let copy_res = sink.copy_from_slice_at(off, &src);
        if off <= 8 {
            assert!(copy_res.is_ok());
        } else {
            assert_eq!(copy_res.err(), Some(ErrCode::BufferTooSmall));
        }

        let z_res = sink.with_zeroed_range(2..6, |sub| {
            assert_eq!(sub, &[0u8, 0, 0, 0]);
            sub[0] = 0xAA;
            Ok(42usize)
        });
        assert_eq!(z_res, Ok(42));

        let p_res = sink.with_prefix_and_zeroed_tail(4, 3, |prefix, tail| {
            assert_eq!(prefix.len(), 4);
            assert_eq!(tail, &[0u8, 0, 0]);
            Ok(7usize)
        });
        assert_eq!(p_res, Ok(7));
        assert!(sink.zero_range(8..12).is_ok());
        assert!(sink.zero_range(10..14).is_err());
    }

    // Raw pointer helpers: null, OOB size, valid non-zero slicing.
    let mut out_u32_buf = [0xFFu8; 8];
    let u32_off: usize = kani::any();
    kani::assume(u32_off <= 3);
    // SAFETY: `u32_off + 4 <= 8`.
    let out_u32_ptr = unsafe { out_u32_buf.as_mut_ptr().add(u32_off).cast::<c_uint>() };
    assert!(unsafe { check_out_u32(core::ptr::null_mut()) }.is_err());
    assert!(unsafe { check_out_u32(out_u32_ptr) }.is_ok());
    assert_eq!(u32::from_le_bytes(out_u32_buf[u32_off..u32_off + 4].try_into().unwrap()), 0);

    let read_in = [1u8, 2, 3, 4];
    assert!(unsafe { raw_read_bytes(core::ptr::null(), 1) }.is_err());
    assert!(unsafe { raw_read_bytes(read_in.as_ptr(), isize::MAX as usize + 1) }.is_err());
    assert_eq!(unsafe { raw_read_bytes(read_in.as_ptr(), 4) }.unwrap(), &read_in);

    assert!(unsafe { raw_out_bytes(core::ptr::null_mut(), 1) }.is_err());
    assert!(unsafe { raw_out_bytes(storage.as_mut_ptr(), isize::MAX as usize + 1) }.is_err());
    assert!(unsafe { raw_out_bytes(storage.as_mut_ptr(), 12) }.is_ok());

    let mut raw_bytes = [0u8; 4];
    assert!(unsafe { raw_uninit_u8_opt(core::ptr::null_mut(), 4) }.unwrap().is_none());
    assert!(unsafe { raw_uninit_u8_opt(raw_bytes.as_mut_ptr(), isize::MAX as usize + 1) }.is_err());
    assert_eq!(unsafe { raw_uninit_u8_opt(raw_bytes.as_mut_ptr(), 4) }.unwrap().unwrap().len(), 4);
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(crate::codec::compute_compressed_size, stub_compute_compressed_size)]
#[kani::stub(crate::codec::encode, stub_encode)]
fn kani_ffi_encode_size_null_and_overlap_guards() {
    let mut shared = [0u8; 32];
    let data = shared.as_ptr().cast::<c_void>();
    let out_buf = shared.as_mut_ptr();
    let mut out_n: c_uint = 999;

    // Invalid `dataType` rejected before dereferencing `pData`.
    let st_bad_dt = unsafe {
        lerc_computeCompressedSize(data, 99, 1, 1, 1, 1, 0, core::ptr::null(), 0.0, &mut out_n)
    };
    assert_eq!(st_bad_dt, ErrCode::WrongParam as lerc_status);
    assert_eq!(out_n, 0);

    // Null output / null data rejected across remaining encode/size C API entry points.
    assert_ne!(
        unsafe {
            lerc_computeCompressedSizeForVersion(
                core::ptr::null(),
                -1,
                1,
                1,
                1,
                1,
                1,
                0,
                core::ptr::null(),
                0.0,
                &mut out_n,
            )
        },
        0
    );
    assert_ne!(
        unsafe {
            lerc_computeCompressedSize_4D(
                data,
                1,
                1,
                1,
                1,
                1,
                0,
                core::ptr::null(),
                f64::NAN,
                &mut out_n,
                core::ptr::null(),
                core::ptr::null(),
            )
        },
        0
    );

    // Overlapping `pOutBuffer` and `pData` must be rejected by `ensure_disjoint`.
    let st_overlap = unsafe {
        lerc_encode(
            data,
            1,
            1,
            2,
            2,
            1,
            0,
            core::ptr::null(),
            0.0,
            out_buf,
            32,
            &mut out_n,
        )
    };
    assert_eq!(st_overlap, ErrCode::WrongParam as lerc_status);

    assert_ne!(
        unsafe {
            lerc_encodeForVersion(
                core::ptr::null(),
                6,
                1,
                1,
                1,
                1,
                1,
                0,
                core::ptr::null(),
                0.0,
                out_buf,
                32,
                &mut out_n,
            )
        },
        0
    );
    assert_ne!(
        unsafe {
            lerc_encode_4D(
                data,
                1,
                1,
                1,
                1,
                1,
                2,
                core::ptr::null(),
                0.0,
                out_buf,
                32,
                &mut out_n,
                core::ptr::null(),
                core::ptr::null(),
            )
        },
        0
    );
}

#[kani::proof]
#[kani::unwind(66)]
#[kani::stub(crate::codec::compute_compressed_size, stub_compute_compressed_size)]
#[kani::stub(crate::codec::encode, stub_encode)]
fn kani_ffi_encode_valid_1x1_misaligned_and_4d() {
    let off: usize = kani::any();
    kani::assume(off <= 3);

    let px: [u8; 1] = [kani::any()];
    let mut num_backing = [0u8; 8];
    // SAFETY: `off + 4 <= 8`.
    let num_ptr = unsafe { num_backing.as_mut_ptr().add(off).cast::<c_uint>() };

    let mut out_blob = [0u8; 64];
    let st_sz = unsafe {
        lerc_computeCompressedSize(
            px.as_ptr().cast::<c_void>(),
            1,
            1,
            1,
            1,
            1,
            0,
            core::ptr::null(),
            0.0,
            num_ptr,
        )
    };
    assert_eq!(st_sz, 0);
    assert_eq!(
        u32::from_ne_bytes(num_backing[off..off + 4].try_into().unwrap()),
        VALID_V2_1X1_UCHAR_42.len() as u32
    );

    let uses_nd: [u8; 1] = [if kani::any() { 1 } else { 0 }];
    let mut nd_backing = [0u8; 12];
    nd_backing[off..off + 8].copy_from_slice(&(-99.0_f64).to_ne_bytes());
    // SAFETY: `off + 8 <= 12`.
    let nd_ptr = unsafe { nd_backing.as_ptr().add(off).cast::<c_double>() };
    let valid_b: [u8; 1] = [1u8];

    let st_enc = unsafe {
        lerc_encode_4D(
            px.as_ptr().cast::<c_void>(),
            1,
            1,
            1,
            1,
            1,
            1,
            valid_b.as_ptr(),
            0.0,
            out_blob.as_mut_ptr(),
            out_blob.len() as c_uint,
            num_ptr,
            uses_nd.as_ptr(),
            nd_ptr,
        )
    };
    assert_eq!(st_enc, 0);
    assert_eq!(&out_blob[..62], &VALID_V2_1X1_UCHAR_42);
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(crate::codec::get_blob_info, stub_get_blob_info)]
#[kani::stub(crate::codec::get_data_ranges, stub_get_data_ranges)]
#[kani::stub(crate::lerc2::ranges::get_blob_info, stub_lerc2_get_blob_info)]
#[kani::stub(crate::lerc1::cntz_image::peek_header, stub_lerc1_peek_header)]
#[kani::stub(crate::codec::decode_lerc2_with_info, stub_decode_lerc2_with_info)]
#[kani::stub(crate::codec::decode_to_double_with_info, stub_decode_to_double_with_info)]
#[kani::stub(crate::lerc1::decode::decode_bands, stub_decode_bands)]
fn kani_ffi_decode_and_info_null_and_overlap_guards() {
    let mut shared = [0u8; 32];
    let blob_len: c_uint = kani::any();
    kani::assume(blob_len > 0 && blob_len <= 4);
    shared[0] = b'X';
    let blob_ptr = shared.as_ptr();

    let mut info = [0 as c_uint; 11];
    let mut ranges = [0.0 as c_double; 2];

    let st_info_ov = unsafe {
        lerc_getBlobInfo(
            blob_ptr,
            blob_len,
            shared.as_mut_ptr().cast::<c_uint>(),
            core::ptr::null_mut(),
            4,
            0,
        )
    };
    assert_eq!(st_info_ov, ErrCode::WrongParam as lerc_status);
    assert_ne!(
        unsafe { lerc_getBlobInfo(blob_ptr, blob_len, info.as_mut_ptr(), ranges.as_mut_ptr(), 11, 2) },
        0
    );

    let mut mins = [0.0 as c_double; 1];
    let mut maxs = [0.0 as c_double; 1];
    assert_eq!(
        unsafe { lerc_getDataRanges(blob_ptr, blob_len, 1, 1, mins.as_mut_ptr(), mins.as_mut_ptr()) },
        ErrCode::WrongParam as lerc_status
    );
    assert_ne!(
        unsafe { lerc_getDataRanges(blob_ptr, blob_len, 1, 1, mins.as_mut_ptr(), maxs.as_mut_ptr()) },
        0
    );

    let mut dst_u8 = [0u8; 8];
    assert_eq!(
        unsafe {
            lerc_decode(
                blob_ptr,
                blob_len,
                0,
                core::ptr::null_mut(),
                1,
                1,
                1,
                1,
                99,
                dst_u8.as_mut_ptr().cast::<c_void>(),
            )
        },
        ErrCode::WrongParam as lerc_status
    );
    assert_eq!(
        unsafe {
            lerc_decode_4D(
                blob_ptr,
                blob_len,
                3,
                core::ptr::null_mut(),
                1,
                1,
                1,
                1,
                1,
                dst_u8.as_mut_ptr().cast::<c_void>(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
            )
        },
        ErrCode::WrongParam as lerc_status
    );
    assert_ne!(
        unsafe {
            lerc_decodeToDouble(
                core::ptr::null(),
                0,
                0,
                core::ptr::null_mut(),
                1,
                1,
                1,
                1,
                ranges.as_mut_ptr(),
            )
        },
        0
    );
    assert_ne!(
        unsafe {
            lerc_decodeToDouble_4D(
                blob_ptr,
                blob_len,
                0,
                core::ptr::null_mut(),
                1,
                1,
                1,
                1,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
            )
        },
        0
    );
}

#[kani::proof]
#[kani::unwind(14)]
#[kani::stub(crate::codec::get_blob_info, stub_get_blob_info)]
fn kani_ffi_valid_blob_misaligned_outputs_info() {
    let off: usize = kani::any();
    kani::assume(off <= 3);

    let mut info_backing = [0u8; 48];
    let mut range_backing = [0u8; 28];
    // SAFETY: `off + 44 <= 48`, `off + 24 <= 28`; `write_slot` writes bytes without alignment UB.
    let info_ptr = unsafe { info_backing.as_mut_ptr().add(off).cast::<c_uint>() };
    let range_ptr = unsafe { range_backing.as_mut_ptr().add(off).cast::<c_double>() };

    let st_info = unsafe {
        lerc_getBlobInfo(
            VALID_V2_1X1_UCHAR_42.as_ptr(),
            VALID_V2_1X1_UCHAR_42.len() as c_uint,
            info_ptr,
            range_ptr,
            11,
            3,
        )
    };
    assert_eq!(st_info, 0);
    let version = u32::from_ne_bytes(info_backing[off..off + 4].try_into().unwrap());
    let dt = u32::from_ne_bytes(info_backing[off + 4..off + 8].try_into().unwrap());
    assert_eq!(version, 2);
    assert_eq!(dt, 1);

    let z_min = f64::from_ne_bytes(range_backing[off..off + 8].try_into().unwrap());
    let z_max = f64::from_ne_bytes(range_backing[off + 8..off + 16].try_into().unwrap());
    let max_z_err = f64::from_ne_bytes(range_backing[off + 16..off + 24].try_into().unwrap());
    assert_eq!(z_min, 42.0);
    assert_eq!(z_max, 42.0);
    assert_eq!(max_z_err, 0.5);
}

#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::codec::get_data_ranges, stub_get_data_ranges)]
fn kani_ffi_valid_blob_misaligned_outputs_ranges() {
    let off: usize = kani::any();
    kani::assume(off <= 3);

    let mut mins_backing = [0u8; 12];
    let mut maxs_backing = [0u8; 12];
    // SAFETY: `off + 8 <= 12`.
    let p_mins = unsafe { mins_backing.as_mut_ptr().add(off).cast::<c_double>() };
    let p_maxs = unsafe { maxs_backing.as_mut_ptr().add(off).cast::<c_double>() };
    let st_ranges = unsafe {
        lerc_getDataRanges(
            VALID_V2_1X1_UCHAR_42.as_ptr(),
            VALID_V2_1X1_UCHAR_42.len() as c_uint,
            1,
            1,
            p_mins,
            p_maxs,
        )
    };
    assert_eq!(st_ranges, 0);
    assert_eq!(f64::from_ne_bytes(mins_backing[off..off + 8].try_into().unwrap()), 42.0);
    assert_eq!(f64::from_ne_bytes(maxs_backing[off..off + 8].try_into().unwrap()), 42.0);
}

#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::codec::get_blob_info, stub_get_blob_info)]
#[kani::stub(crate::lerc2::ranges::get_blob_info, stub_lerc2_get_blob_info)]
#[kani::stub(crate::lerc1::cntz_image::peek_header, stub_lerc1_peek_header)]
#[kani::stub(crate::codec::decode_lerc2_with_info, stub_decode_lerc2_with_info)]
#[kani::stub(crate::codec::decode_to_double_with_info, stub_decode_to_double_with_info)]
#[kani::stub(crate::lerc1::decode::decode_bands, stub_decode_bands)]
fn kani_ffi_valid_blob_misaligned_outputs_decode() {
    let off: usize = kani::any();
    kani::assume(off <= 3);

    let mut px_out = [0u8; 4];
    // SAFETY: `off < 4`.
    let px_ptr = unsafe { px_out.as_mut_ptr().add(off).cast::<c_void>() };
    let st_dec = unsafe {
        lerc_decode_4D(
            VALID_V2_1X1_UCHAR_42.as_ptr(),
            VALID_V2_1X1_UCHAR_42.len() as c_uint,
            0,
            core::ptr::null_mut(),
            1,
            1,
            1,
            1,
            1,
            px_ptr,
            core::ptr::null_mut(),
            core::ptr::null_mut(),
        )
    };
    assert_eq!(st_dec, 0);
    assert_eq!(px_out[off], 42);

    let mut dbl_backing = [0u8; 12];
    // SAFETY: `off + 8 <= 12`.
    let dbl_ptr = unsafe { dbl_backing.as_mut_ptr().add(off).cast::<c_double>() };
    let st_dbl = unsafe {
        lerc_decodeToDouble_4D(
            VALID_V2_1X1_UCHAR_42.as_ptr(),
            VALID_V2_1X1_UCHAR_42.len() as c_uint,
            0,
            core::ptr::null_mut(),
            1,
            1,
            1,
            1,
            dbl_ptr,
            core::ptr::null_mut(),
            core::ptr::null_mut(),
        )
    };
    assert_eq!(st_dbl, 0);
    assert_eq!(f64::from_le_bytes(dbl_backing[off..off + 8].try_into().unwrap()), 42.0);
}
