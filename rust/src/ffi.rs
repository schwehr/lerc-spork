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

//! C ABI bindings matching `Lerc_c_api.h`.
//!
//! This is the only module permitted to contain `unsafe` code; all compression and decompression
//! logic runs inside `#![forbid(unsafe_code)]` modules using [`OutBytes`] over
//! `&mut [MaybeUninit<u8>]`.

#![allow(non_snake_case)]

use core::ffi::{c_double, c_int, c_uchar, c_uint, c_void};
use core::mem::{size_of, MaybeUninit};
use core::slice;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::c_types::lerc_status;
use crate::codec::{self, EncodeParams, NoDataIn, NoDataOut};
use crate::error::{DataType, ErrCode, LercResult};
use crate::lerc1;
use crate::lerc2::header::peek_header_info;
use crate::lerc2::ranges;
use crate::limits::{check_dimensions, try_vec_zeroed, ByteSink, WriteSlot};

const _: () = assert!(size_of::<c_uint>() == 4 && size_of::<c_double>() == 8);

/// Unaligned write-only slot wrapper (`u32` or `f64`) backed by `MaybeUninit<u8>` bytes.
#[repr(transparent)]
struct UnalignedSlot<const N: usize>([MaybeUninit<u8>; N]);

impl WriteSlot<u32> for UnalignedSlot<4> {
    #[inline]
    fn write_slot(&mut self, value: u32) {
        let [b0, b1, b2, b3] = value.to_ne_bytes();
        self.0 = [MaybeUninit::new(b0), MaybeUninit::new(b1), MaybeUninit::new(b2), MaybeUninit::new(b3)];
    }
}

impl WriteSlot<f64> for UnalignedSlot<8> {
    #[inline]
    fn write_slot(&mut self, value: f64) {
        let [b0, b1, b2, b3, b4, b5, b6, b7] = value.to_ne_bytes();
        self.0 = [
            MaybeUninit::new(b0),
            MaybeUninit::new(b1),
            MaybeUninit::new(b2),
            MaybeUninit::new(b3),
            MaybeUninit::new(b4),
            MaybeUninit::new(b5),
            MaybeUninit::new(b6),
            MaybeUninit::new(b7),
        ];
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Copy, Clone)]
struct ByteRange {
    start: usize,
    end: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn spec_ranges_overlap(a: ByteRange, b: ByteRange) -> bool {
        a.start < b.end && b.start < a.end
    }

    spec fn spec_mut_disjoint_from_mut(mut_ranges: Seq<Option<ByteRange>>) -> bool {
        forall|i: int, j: int|
            0 <= i < mut_ranges.len() && 0 <= j < mut_ranges.len() && i != j ==>
            match (#[trigger] mut_ranges[i], #[trigger] mut_ranges[j]) {
                (Some(a), Some(b)) => !spec_ranges_overlap(a, b),
                _ => true,
            }
    }

    spec fn spec_mut_disjoint_from_read(
        mut_ranges: Seq<Option<ByteRange>>,
        read_ranges: Seq<Option<ByteRange>>,
    ) -> bool {
        forall|i: int, j: int|
            0 <= i < mut_ranges.len() && 0 <= j < read_ranges.len() ==>
            match (#[trigger] mut_ranges[i], #[trigger] read_ranges[j]) {
                (Some(a), Some(r)) => !spec_ranges_overlap(a, r),
                _ => true,
            }
    }
}

impl ByteRange {
    fn from_ptr<T>(ptr: *const T, byte_len: usize) -> LercResult<Self> {
        let start = ptr.addr();
        let end = start.checked_add(byte_len).ok_or(ErrCode::WrongParam)?;
        Ok(Self { start, end })
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures
            ret == spec_ranges_overlap(self, other),
    ))]
    const fn overlaps(self, other: Self) -> bool {
        self.start < other.end && other.start < self.end
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret is Ok <==> (
            spec_mut_disjoint_from_mut(mut_ranges@)
            && spec_mut_disjoint_from_read(mut_ranges@, read_ranges@)
        ),
        ret is Err ==> ret.unwrap_err() == ErrCode::WrongParam,
))]
fn ensure_disjoint(
    mut_ranges: &[Option<ByteRange>],
    read_ranges: &[Option<ByteRange>],
) -> LercResult<()> {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= mut_ranges@.len(),
            forall|ii: int, jj: int|
                0 <= ii < i && 0 <= jj < mut_ranges@.len() && ii != jj ==>
                match (#[trigger] mut_ranges@[ii], #[trigger] mut_ranges@[jj]) {
                    (Some(a), Some(b)) => !spec_ranges_overlap(a, b),
                    _ => true,
                },
            forall|ii: int, jj: int|
                0 <= ii < i && 0 <= jj < read_ranges@.len() ==>
                match (#[trigger] mut_ranges@[ii], #[trigger] read_ranges@[jj]) {
                    (Some(a), Some(r)) => !spec_ranges_overlap(a, r),
                    _ => true,
                },
        decreases mut_ranges@.len() - i,
    ))]
    while i < mut_ranges.len() {
        if let Some(Some(a)) = mut_ranges.get(i).copied() {
            let mut j = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < mut_ranges@.len(),
                    mut_ranges@[i as int] == Some(a),
                    j <= mut_ranges@.len(),
                    forall|jj: int|
                        0 <= jj < j && i as int != jj ==>
                        match #[trigger] mut_ranges@[jj] {
                            Some(b) => !spec_ranges_overlap(a, b),
                            None => true,
                        },
                decreases mut_ranges@.len() - j,
            ))]
            while j < mut_ranges.len() {
                match mut_ranges.get(j).copied() {
                    Some(Some(b)) if i != j && a.overlaps(b) => {
                        return Err(ErrCode::WrongParam);
                    }
                    _ => {}
                }
                j += 1;
            }
            let mut k = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < mut_ranges@.len(),
                    mut_ranges@[i as int] == Some(a),
                    k <= read_ranges@.len(),
                    forall|kk: int|
                        0 <= kk < k ==>
                        match #[trigger] read_ranges@[kk] {
                            Some(r) => !spec_ranges_overlap(a, r),
                            None => true,
                        },
                decreases read_ranges@.len() - k,
            ))]
            while k < read_ranges.len() {
                match read_ranges.get(k).copied() {
                    Some(Some(r)) if a.overlaps(r) => {
                        return Err(ErrCode::WrongParam);
                    }
                    _ => {}
                }
                k += 1;
            }
        }
        i += 1;
    }
    Ok(())
}

/// Safe zero-UB wrapper around uninitialized caller byte buffers (`&'a mut [MaybeUninit<u8>]`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct OutBytes<'a>(&'a mut [MaybeUninit<u8>]);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> OutBytes<'a> {
    #[inline]
    pub(crate) fn new(buf: &'a mut [MaybeUninit<u8>]) -> Self {
        Self(buf)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ByteSink for OutBytes<'_> {
    type Byte = MaybeUninit<u8>;

    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    fn as_write_bytes_mut(&mut self) -> &mut [MaybeUninit<u8>] {
        self.0
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    fn with_zeroed_range<R>(
        &mut self,
        range: core::ops::Range<usize>,
        f: impl FnOnce(&mut [u8]) -> LercResult<R>,
    ) -> LercResult<R> {
        let sub = self.0.get_mut(range).ok_or(ErrCode::Failed)?;
        sub.fill(MaybeUninit::new(0));
        let len = sub.len();
        // SAFETY: Every element in `sub` was initialized to `0u8` via `fill`, `u8` and
        // `MaybeUninit<u8>` have identical size/alignment (1/1), and `sub` uniquely borrows `len`
        // bytes inside a single contiguous allocation for the closure call.
        let bytes = unsafe { slice::from_raw_parts_mut(sub.as_mut_ptr().cast::<u8>(), len) };
        f(bytes)
    }

    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    fn with_prefix_and_zeroed_tail<R>(
        &mut self,
        tail_offset: usize,
        tail_len: usize,
        f: impl FnOnce(&mut [MaybeUninit<u8>], &mut [u8]) -> LercResult<R>,
    ) -> LercResult<R> {
        let end = tail_offset.checked_add(tail_len).ok_or(ErrCode::Failed)?;
        let active = self.0.get_mut(..end).ok_or(ErrCode::Failed)?;
        let (prefix, tail) = active.split_at_mut_checked(tail_offset).ok_or(ErrCode::Failed)?;
        tail.fill(MaybeUninit::new(0));
        let len = tail.len();
        // SAFETY: `prefix` and `tail` are disjoint mutable sub-slices from `split_at_mut_checked`;
        // every element in `tail` was initialized to `0u8` via `fill`, and `MaybeUninit<u8>` is
        // layout-identical to `u8`.
        let tail_bytes = unsafe { slice::from_raw_parts_mut(tail.as_mut_ptr().cast::<u8>(), len) };
        f(prefix, tail_bytes)
    }

    #[inline]
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    fn copy_from_slice_at(&mut self, offset: usize, src: &[u8]) -> LercResult<()> {
        let end = offset.checked_add(src.len()).ok_or(ErrCode::BufferTooSmall)?;
        let dst = self.0.get_mut(offset..end).ok_or(ErrCode::BufferTooSmall)?;
        // SAFETY: `dst` uniquely borrows `src.len()` bytes inside `self.0` (`offset..end` verified
        // in-bounds), `src` is valid for `src.len()` initialized bytes and cannot alias `&mut self`.
        unsafe {
            core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr().cast::<u8>(), src.len());
        }
        Ok(())
    }

    #[inline]
    fn zero_range(&mut self, range: core::ops::Range<usize>) -> LercResult<()> {
        self.0.get_mut(range).ok_or(ErrCode::Failed)?.fill(MaybeUninit::new(0));
        Ok(())
    }
}

fn ffi_guard(f: impl FnOnce() -> LercResult<()>) -> lerc_status {
    #[cfg(kani)]
    {
        match f() {
            Ok(()) => ErrCode::Ok.as_status(),
            Err(err) => err.as_status(),
        }
    }
    #[cfg(not(kani))]
    match std::panic::catch_unwind(core::panic::AssertUnwindSafe(f)) {
        Ok(Ok(())) => ErrCode::Ok.as_status(),
        Ok(Err(err)) => err.as_status(),
        Err(payload) => {
            let _ = std::panic::catch_unwind(core::panic::AssertUnwindSafe(move || drop(payload)));
            ErrCode::Failed.as_status()
        }
    }
}

/// # Safety
///
/// `ptr` must be non-null, inside one single contiguous allocation valid for reads of `len`
/// initialized bytes (`len <= isize::MAX`), and unmutated concurrently for lifetime `'a`.
unsafe fn raw_read_bytes<'a>(ptr: *const u8, len: usize) -> LercResult<&'a [u8]> {
    if ptr.is_null() || len > isize::MAX as usize {
        return Err(ErrCode::WrongParam);
    }
    // SAFETY: Caller guarantees `ptr` points within one allocation to `len` readable initialized
    // bytes unmutated for `'a`, and we verified `!ptr.is_null() && len <= isize::MAX as usize`.
    Ok(unsafe { slice::from_raw_parts(ptr, len) })
}

/// # Safety
///
/// `ptr` must be non-null, inside one single contiguous allocation valid for exclusive writes of
/// `len` bytes (`len <= isize::MAX`), and disjoint from every other active reference for `'a`.
unsafe fn raw_out_bytes<'a>(ptr: *mut MaybeUninit<u8>, len: usize) -> LercResult<OutBytes<'a>> {
    if ptr.is_null() || len > isize::MAX as usize {
        return Err(ErrCode::WrongParam);
    }
    // SAFETY: Caller guarantees `ptr` is valid for exclusive non-aliased writes over `len` bytes
    // inside one allocation for `'a`, `MaybeUninit<u8>` requires no init, and `len <= isize::MAX`.
    Ok(OutBytes::new(unsafe { slice::from_raw_parts_mut(ptr, len) }))
}

/// # Safety
///
/// If non-null, `ptr` must point within one single contiguous allocation valid for exclusive writes
/// of `len * N` bytes (`len * N <= isize::MAX`), disjoint from all other borrowed buffers for `'a`.
unsafe fn raw_unaligned_slots_opt<'a, T, const N: usize>(
    ptr: *mut T,
    len: usize,
) -> LercResult<Option<&'a mut [UnalignedSlot<N>]>> {
    const { assert!(size_of::<T>() == N) };
    if ptr.is_null() {
        return Ok(None);
    }
    if len.checked_mul(N).is_none_or(|b| b > isize::MAX as usize) {
        return Err(ErrCode::WrongParam);
    }
    // SAFETY: `UnalignedSlot<N>` has alignment 1 and size `N == size_of::<T>()`, requires no prior
    // initialization, caller guarantees exclusive non-aliased write access inside one allocation
    // for `'a`, and `len * N <= isize::MAX` was verified above.
    Ok(Some(unsafe { slice::from_raw_parts_mut(ptr.cast::<UnalignedSlot<N>>(), len) }))
}

/// # Safety
///
/// If non-null, `ptr` must point within one single contiguous allocation valid for exclusive writes
/// of `len` bytes (`len <= isize::MAX`), disjoint from all other borrowed buffers for `'a`.
unsafe fn raw_uninit_u8_opt<'a>(
    ptr: *mut u8,
    len: usize,
) -> LercResult<Option<&'a mut [MaybeUninit<u8>]>> {
    if ptr.is_null() {
        return Ok(None);
    }
    if len > isize::MAX as usize {
        return Err(ErrCode::WrongParam);
    }
    // SAFETY: `MaybeUninit<u8>` has size/align 1/1 and requires no prior init; caller guarantees
    // exclusive non-aliased write access over `len` bytes in one allocation for `'a`.
    Ok(Some(unsafe { slice::from_raw_parts_mut(ptr.cast::<MaybeUninit<u8>>(), len) }))
}

/// # Safety
///
/// If non-null, `ptr` must point to writable storage for `1` `c_uint` inside a valid allocation,
/// disjoint from all other buffers accessed during the FFI call.
unsafe fn check_out_u32(ptr: *mut c_uint) -> LercResult<()> {
    if ptr.is_null() {
        return Err(ErrCode::WrongParam);
    }
    // SAFETY: Non-null verified; caller guarantees exclusive writable storage for 1 `c_uint`, and
    // `write_unaligned` handles arbitrary C caller alignment cleanly.
    unsafe { ptr.write_unaligned(0) };
    Ok(())
}

/// # Safety
///
/// Same caller preconditions as `lerc_encode_4D` (with `pOutBuffer` optional when only computing size).
#[allow(clippy::too_many_arguments)]
unsafe fn encode_or_size_ffi(
    pData: *const c_void,
    codecVersion: c_int,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    pOutBuffer: Option<(*mut c_uchar, c_uint)>,
    pNumBytesOut: *mut c_uint,
    pUsesNoData: *const c_uchar,
    noDataValues: *const c_double,
) -> LercResult<()> {
    // SAFETY: Forwards caller contract on `pNumBytesOut`; checks non-null and zeroes upfront.
    unsafe { check_out_u32(pNumBytesOut)? };

    let dt = DataType::from_u32(dataType).ok_or(ErrCode::WrongParam)?;
    if pData.is_null()
        || nDepth <= 0
        || nCols <= 0
        || nRows <= 0
        || nBands <= 0
        || !maxZErr.is_finite()
        || maxZErr < 0.0
    {
        return Err(ErrCode::WrongParam);
    }
    if !(nMasks == 0 || nMasks == 1 || nMasks == nBands) || (nMasks > 0 && pValidBytes.is_null()) {
        return Err(ErrCode::WrongParam);
    }
    if let Some((out_ptr, out_size)) = pOutBuffer
        && (out_ptr.is_null() || out_size == 0)
    {
        return Err(ErrCode::WrongParam);
    }

    let elem_size = dt.size_bytes();
    let num_elem_per_band = check_dimensions(nDepth, nCols, nRows, elem_size)
        .map_err(|_| ErrCode::DimensionsTooLarge)?;
    let band_bytes = num_elem_per_band.checked_mul(elem_size).ok_or(ErrCode::DimensionsTooLarge)?;
    let total_data_bytes =
        band_bytes.checked_mul(nBands as usize).ok_or(ErrCode::DimensionsTooLarge)?;
    if total_data_bytes > isize::MAX as usize {
        return Err(ErrCode::DimensionsTooLarge);
    }

    let n_bands_usize = nBands as usize;
    let mask_len = if nMasks > 0 {
        let n_pix = (nCols as usize) * (nRows as usize);
        Some(n_pix.checked_mul(nMasks as usize).ok_or(ErrCode::DimensionsTooLarge)?)
    } else {
        None
    };

    let num_bytes_range = Some(ByteRange::from_ptr(pNumBytesOut, size_of::<c_uint>())?);
    let out_buf_range = pOutBuffer
        .map(|(out_ptr, out_size)| ByteRange::from_ptr(out_ptr, out_size as usize))
        .transpose()?;
    let data_range = Some(ByteRange::from_ptr(pData, total_data_bytes)?);
    let mask_range = mask_len.map(|len| ByteRange::from_ptr(pValidBytes, len)).transpose()?;
    let uses_range = if pUsesNoData.is_null() {
        None
    } else {
        Some(ByteRange::from_ptr(pUsesNoData, n_bands_usize)?)
    };
    ensure_disjoint(&[num_bytes_range, out_buf_range], &[data_range, mask_range, uses_range])?;

    // SAFETY: Non-null, `<= isize::MAX`, and disjoint from outputs checked; caller guarantees
    // `total_data_bytes` initialized readable bytes for call duration.
    let data = unsafe { raw_read_bytes(pData.cast::<u8>(), total_data_bytes)? };

    let valid_bytes = if let Some(len) = mask_len {
        // SAFETY: Non-null and disjointness checked; caller guarantees `len` initialized bytes.
        Some(unsafe { raw_read_bytes(pValidBytes, len)? })
    } else {
        None
    };

    let uses_no_data = if pUsesNoData.is_null() {
        None
    } else {
        // SAFETY: Non-null and disjointness checked; caller guarantees `nBands` readable bytes.
        Some(unsafe { raw_read_bytes(pUsesNoData, n_bands_usize)? })
    };

    // Only touch `noDataValues[i]` when `uses_no_data[i] != 0` so inactive slots may be unaligned,
    // uninitialized, or null (`Lerc.cpp:690-691`, `Lerc_c_api.h:304`).
    let no_data_vals_owned = if let Some(uses) = uses_no_data
        && uses.iter().any(|&v| v != 0)
    {
        if noDataValues.is_null() {
            return Err(ErrCode::WrongParam);
        }
        let nd_bytes = n_bands_usize
            .checked_mul(size_of::<c_double>())
            .filter(|&b| b <= isize::MAX as usize)
            .ok_or(ErrCode::WrongParam)?;
        let nd_range = Some(ByteRange::from_ptr(noDataValues, nd_bytes)?);
        ensure_disjoint(&[num_bytes_range, out_buf_range], &[nd_range])?;
        let mut vals = try_vec_zeroed::<f64>(n_bands_usize)?;
        for (i, (&use_flag, slot)) in uses.iter().zip(vals.iter_mut()).enumerate() {
            if use_flag != 0 {
                // SAFETY: `i < n_bands_usize`, `nd_bytes <= isize::MAX`, disjointness checked,
                // and caller guarantees `noDataValues[i]` is initialized when `pUsesNoData[i] != 0`.
                *slot = unsafe { noDataValues.add(i).read_unaligned() };
            }
        }
        Some(vals)
    } else {
        None
    };

    let params = EncodeParams {
        version: codecVersion,
        dt,
        n_depth: nDepth,
        n_cols: nCols,
        n_rows: nRows,
        n_bands: nBands,
        n_masks: nMasks,
        max_z_err: maxZErr,
    };
    let no_data = NoDataIn { uses_no_data, no_data_values: no_data_vals_owned.as_deref() };

    let written = if let Some((out_ptr, out_size)) = pOutBuffer {
        // SAFETY: Verified non-null, non-zero, and disjoint from inputs; caller guarantees exclusive
        // writable `outBufferSize` bytes for call duration.
        let mut out_sink =
            unsafe { raw_out_bytes(out_ptr.cast::<MaybeUninit<u8>>(), out_size as usize)? };
        codec::encode(data, params, valid_bytes, no_data, &mut out_sink)?
    } else {
        codec::compute_compressed_size(data, params, valid_bytes, no_data)?
    };

    // SAFETY: `pNumBytesOut` was verified non-null, writable, and disjoint from all other buffers.
    unsafe { pNumBytesOut.write_unaligned(written) };
    Ok(())
}

/// # Safety
///
/// Caller must satisfy all `Lerc_c_api.h` pointer contracts:
/// - `pData`: non-null single contiguous readable allocation of
///   `nDepth * nCols * nRows * nBands * sizeof(dataType)` initialized bytes (`<= isize::MAX`),
///   including masked-out bytes when FPL (`maxZErr == 0.0` float/double) inspects whole tiles.
/// - `pValidBytes`: if `nMasks > 0`, non-null readable allocation of `nCols * nRows * nMasks` bytes.
/// - `numBytes`: non-null writable storage for `1` `c_uint`, disjoint from all input buffers.
/// - All buffers remain valid and unmutated (with `numBytes` exclusively accessible) for the call.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_computeCompressedSize"))]
pub unsafe extern "C" fn lerc_computeCompressedSize(
    pData: *const c_void,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    numBytes: *mut c_uint,
) -> lerc_status {
    // SAFETY: Forwards exact pointer contracts to `lerc_computeCompressedSizeForVersion`.
    unsafe {
        lerc_computeCompressedSizeForVersion(
            pData,
            -1,
            dataType,
            nDepth,
            nCols,
            nRows,
            nBands,
            nMasks,
            pValidBytes,
            maxZErr,
            numBytes,
        )
    }
}

/// # Safety
///
/// Same pointer contracts as `lerc_computeCompressedSize`.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_computeCompressedSizeForVersion"))]
pub unsafe extern "C" fn lerc_computeCompressedSizeForVersion(
    pData: *const c_void,
    codecVersion: c_int,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    numBytes: *mut c_uint,
) -> lerc_status {
    ffi_guard(|| {
        // SAFETY: Validated inside `encode_or_size_ffi` under this function's pointer preconditions.
        unsafe {
            encode_or_size_ffi(
                pData,
                codecVersion,
                dataType,
                nDepth,
                nCols,
                nRows,
                nBands,
                nMasks,
                pValidBytes,
                maxZErr,
                None,
                numBytes,
                core::ptr::null(),
                core::ptr::null(),
            )
        }
    })
}

/// # Safety
///
/// Same pointer contracts as `lerc_computeCompressedSize`, replacing `numBytes` with non-null
/// `nBytesWritten` (`c_uint`) and adding non-null exclusive writable `pOutBuffer` of `outBufferSize`
/// bytes inside one contiguous allocation, mutually disjoint from all other buffers.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_encode"))]
pub unsafe extern "C" fn lerc_encode(
    pData: *const c_void,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    pOutBuffer: *mut c_uchar,
    outBufferSize: c_uint,
    nBytesWritten: *mut c_uint,
) -> lerc_status {
    // SAFETY: Forwards exact pointer contracts to `lerc_encodeForVersion`.
    unsafe {
        lerc_encodeForVersion(
            pData,
            -1,
            dataType,
            nDepth,
            nCols,
            nRows,
            nBands,
            nMasks,
            pValidBytes,
            maxZErr,
            pOutBuffer,
            outBufferSize,
            nBytesWritten,
        )
    }
}

/// # Safety
///
/// Same pointer contracts as `lerc_encode`.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_encodeForVersion"))]
pub unsafe extern "C" fn lerc_encodeForVersion(
    pData: *const c_void,
    codecVersion: c_int,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    pOutBuffer: *mut c_uchar,
    outBufferSize: c_uint,
    nBytesWritten: *mut c_uint,
) -> lerc_status {
    ffi_guard(|| {
        // SAFETY: Validated inside `encode_or_size_ffi` under this function's pointer preconditions.
        unsafe {
            encode_or_size_ffi(
                pData,
                codecVersion,
                dataType,
                nDepth,
                nCols,
                nRows,
                nBands,
                nMasks,
                pValidBytes,
                maxZErr,
                Some((pOutBuffer, outBufferSize)),
                nBytesWritten,
                core::ptr::null(),
                core::ptr::null(),
            )
        }
    })
}

/// # Safety
///
/// Same pointer contracts as `lerc_computeCompressedSize`, plus optional `pUsesNoData` (`nBands`
/// initialized readable bytes when non-null) and `noDataValues` (readable initialized `f64` at
/// every index `i < nBands` where `pUsesNoData[i] != 0`, inside one `nBands * 8`-byte allocation).
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_computeCompressedSize_4D"))]
pub unsafe extern "C" fn lerc_computeCompressedSize_4D(
    pData: *const c_void,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    numBytes: *mut c_uint,
    pUsesNoData: *const c_uchar,
    noDataValues: *const c_double,
) -> lerc_status {
    ffi_guard(|| {
        // SAFETY: Validated inside `encode_or_size_ffi` under this function's pointer preconditions.
        unsafe {
            encode_or_size_ffi(
                pData,
                -1,
                dataType,
                nDepth,
                nCols,
                nRows,
                nBands,
                nMasks,
                pValidBytes,
                maxZErr,
                None,
                numBytes,
                pUsesNoData,
                noDataValues,
            )
        }
    })
}

/// # Safety
///
/// Same pointer contracts as `lerc_encode`, plus optional `pUsesNoData` (`nBands` initialized
/// readable bytes when non-null) and `noDataValues` (readable initialized `f64` at every index
/// `i < nBands` where `pUsesNoData[i] != 0`, inside one `nBands * 8`-byte allocation).
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_encode_4D"))]
pub unsafe extern "C" fn lerc_encode_4D(
    pData: *const c_void,
    dataType: c_uint,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    nMasks: c_int,
    pValidBytes: *const c_uchar,
    maxZErr: c_double,
    pOutBuffer: *mut c_uchar,
    outBufferSize: c_uint,
    nBytesWritten: *mut c_uint,
    pUsesNoData: *const c_uchar,
    noDataValues: *const c_double,
) -> lerc_status {
    ffi_guard(|| {
        // SAFETY: Validated inside `encode_or_size_ffi` under this function's pointer preconditions.
        unsafe {
            encode_or_size_ffi(
                pData,
                -1,
                dataType,
                nDepth,
                nCols,
                nRows,
                nBands,
                nMasks,
                pValidBytes,
                maxZErr,
                Some((pOutBuffer, outBufferSize)),
                nBytesWritten,
                pUsesNoData,
                noDataValues,
            )
        }
    })
}

/// # Safety
///
/// `pLercBlob` must point within one single allocation to `blobSize` initialized readable bytes;
/// non-null `infoArray` / `dataRangeArray` (when positive size) must point within single contiguous
/// allocations writable for `infoArraySize` `c_uint`s / `dataRangeArraySize` `c_double`s, mutually
/// disjoint from each other and `pLercBlob` for the duration of the call.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_getBlobInfo"))]
pub unsafe extern "C" fn lerc_getBlobInfo(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    infoArray: *mut c_uint,
    dataRangeArray: *mut c_double,
    infoArraySize: c_int,
    dataRangeArraySize: c_int,
) -> lerc_status {
    ffi_guard(|| {
        if pLercBlob.is_null()
            || blobSize == 0
            || (infoArray.is_null() && dataRangeArray.is_null())
            || (infoArraySize <= 0 && dataRangeArraySize <= 0)
        {
            return Err(ErrCode::WrongParam);
        }
        let info_len = if !infoArray.is_null() && infoArraySize > 0 {
            let n = infoArraySize as usize;
            let bytes = n
                .checked_mul(size_of::<c_uint>())
                .filter(|&b| b <= isize::MAX as usize)
                .ok_or(ErrCode::WrongParam)?;
            Some((n, ByteRange::from_ptr(infoArray, bytes)?))
        } else {
            None
        };
        let range_len = if !dataRangeArray.is_null() && dataRangeArraySize > 0 {
            let n = dataRangeArraySize as usize;
            let bytes = n
                .checked_mul(size_of::<c_double>())
                .filter(|&b| b <= isize::MAX as usize)
                .ok_or(ErrCode::WrongParam)?;
            Some((n, ByteRange::from_ptr(dataRangeArray, bytes)?))
        } else {
            None
        };
        let blob_range = Some(ByteRange::from_ptr(pLercBlob, blobSize as usize)?);
        ensure_disjoint(&[info_len.map(|(_, r)| r), range_len.map(|(_, r)| r)], &[blob_range])?;

        let info = {
            // SAFETY: Non-null, `blobSize > 0`, and disjointness checked; caller guarantees readable
            // initialized bytes for call duration.
            let blob = unsafe { raw_read_bytes(pLercBlob, blobSize as usize)? };
            codec::get_blob_info(blob)?
        };
        if let Some((n, _)) = info_len {
            // SAFETY: Checked non-null, disjoint, and `n * 4 <= isize::MAX` above.
            if let Some(arr) = unsafe { raw_unaligned_slots_opt::<c_uint, 4>(infoArray, n)? } {
                info.write_info_array(arr);
            }
        }
        if let Some((n, _)) = range_len {
            // SAFETY: Checked non-null, disjoint, and `n * 8 <= isize::MAX` above.
            if let Some(arr) = unsafe { raw_unaligned_slots_opt::<c_double, 8>(dataRangeArray, n)? }
            {
                info.write_data_range_array(arr);
            }
        }
        Ok(())
    })
}

/// # Safety
///
/// `pLercBlob` must point within one allocation to `blobSize` initialized readable bytes; `pMins`
/// and `pMaxs` must point within single contiguous allocations writable for `nDepth * nBands`
/// `c_double` elements each, mutually disjoint from each other and `pLercBlob` for the call.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_getDataRanges"))]
pub unsafe extern "C" fn lerc_getDataRanges(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nDepth: c_int,
    nBands: c_int,
    pMins: *mut c_double,
    pMaxs: *mut c_double,
) -> lerc_status {
    ffi_guard(|| {
        if pLercBlob.is_null()
            || blobSize == 0
            || pMins.is_null()
            || pMaxs.is_null()
            || nDepth <= 0
            || nBands <= 0
        {
            return Err(ErrCode::WrongParam);
        }
        let n_elem =
            (nDepth as usize).checked_mul(nBands as usize).ok_or(ErrCode::DimensionsTooLarge)?;
        let nd_bytes = n_elem
            .checked_mul(size_of::<c_double>())
            .filter(|&b| b <= isize::MAX as usize)
            .ok_or(ErrCode::WrongParam)?;
        ensure_disjoint(
            &[
                Some(ByteRange::from_ptr(pMins, nd_bytes)?),
                Some(ByteRange::from_ptr(pMaxs, nd_bytes)?),
            ],
            &[Some(ByteRange::from_ptr(pLercBlob, blobSize as usize)?)],
        )?;

        // SAFETY: Non-null, `blobSize > 0`, and disjointness checked; caller guarantees initialized
        // readable bytes for call duration.
        let blob = unsafe { raw_read_bytes(pLercBlob, blobSize as usize)? };
        // SAFETY: Disjointness and `nd_bytes <= isize::MAX` verified above.
        let mins = unsafe { raw_unaligned_slots_opt::<c_double, 8>(pMins, n_elem)? }
            .ok_or(ErrCode::WrongParam)?;
        // SAFETY: Disjointness and `nd_bytes <= isize::MAX` verified above.
        let maxs = unsafe { raw_unaligned_slots_opt::<c_double, 8>(pMaxs, n_elem)? }
            .ok_or(ErrCode::WrongParam)?;
        codec::get_data_ranges(blob, nDepth, nBands, mins, maxs)
    })
}

/// # Safety
///
/// Same caller preconditions as `lerc_decode_4D`.
#[allow(clippy::too_many_arguments)]
unsafe fn decode_4d_ffi(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nMasks: c_int,
    pValidBytes: *mut c_uchar,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    dataType: c_uint,
    pData: *mut c_void,
    pUsesNoData: *mut c_uchar,
    noDataValues: *mut c_double,
) -> LercResult<()> {
    let dt = DataType::from_u32(dataType).ok_or(ErrCode::WrongParam)?;
    if pLercBlob.is_null()
        || blobSize == 0
        || pData.is_null()
        || nDepth <= 0
        || nCols <= 0
        || nRows <= 0
        || nBands <= 0
    {
        return Err(ErrCode::WrongParam);
    }
    if !(nMasks == 0 || nMasks == 1 || nMasks == nBands) || (nMasks > 0 && pValidBytes.is_null()) {
        return Err(ErrCode::WrongParam);
    }

    let elem_size = dt.size_bytes();
    let num_elem_per_band = check_dimensions(nDepth, nCols, nRows, elem_size)
        .map_err(|_| ErrCode::DimensionsTooLarge)?;
    let n_pix = (nCols as usize) * (nRows as usize);
    let band_bytes = num_elem_per_band.checked_mul(elem_size).ok_or(ErrCode::DimensionsTooLarge)?;
    let total_dst_bytes =
        band_bytes.checked_mul(nBands as usize).ok_or(ErrCode::DimensionsTooLarge)?;
    if total_dst_bytes > isize::MAX as usize {
        return Err(ErrCode::DimensionsTooLarge);
    }

    let mask_len = if nMasks > 0 {
        Some(n_pix.checked_mul(nMasks as usize).ok_or(ErrCode::DimensionsTooLarge)?)
    } else {
        None
    };

    let blob_range = Some(ByteRange::from_ptr(pLercBlob, blobSize as usize)?);
    // Validate that `pData` / `pValidBytes` are disjoint only against `blob_range` before parsing,
    // or better: read-only inspect `blob` first so dimension mismatches fail without creating
    // out-of-bounds `&mut` slices over a blob-sized caller `pData`.
    // SAFETY: Verified non-null and `blobSize > 0`; caller guarantees readable initialized blob
    // bytes for the call duration, and we check disjointness against every writable buffer below
    // before forming any `&mut` reference into caller memory.
    let blob = unsafe { raw_read_bytes(pLercBlob, blobSize as usize)? };

    if let Ok((hd0, _)) = peek_header_info(blob)
        && hd0.version >= 1
    {
        let info = ranges::get_blob_info(blob, None)?;
        if nMasks < info.n_masks || nBands > info.n_bands {
            return Err(ErrCode::WrongParam);
        }
        let n_bands_usize = nBands as usize;
        let has_4d_nodata = info.n_uses_no_data_value > 0 && nDepth > 1;
        if has_4d_nodata && (pUsesNoData.is_null() || noDataValues.is_null()) {
            return Err(ErrCode::HasNoData);
        }
        if info.n_depth != nDepth || info.n_cols != nCols || info.n_rows != nRows {
            return Err(ErrCode::Failed);
        }
        if info.dt != dt {
            return Err(ErrCode::WrongParam);
        }

        let data_range = Some(ByteRange::from_ptr(pData, total_dst_bytes)?);
        let mask_range = mask_len.map(|len| ByteRange::from_ptr(pValidBytes, len)).transpose()?;
        let (uses_range, vals_range) = if has_4d_nodata {
            let nd_bytes = n_bands_usize
                .checked_mul(size_of::<c_double>())
                .filter(|&b| b <= isize::MAX as usize)
                .ok_or(ErrCode::WrongParam)?;
            (
                Some(ByteRange::from_ptr(pUsesNoData, n_bands_usize)?),
                Some(ByteRange::from_ptr(noDataValues, nd_bytes)?),
            )
        } else {
            (None, None)
        };
        ensure_disjoint(&[data_range, mask_range, uses_range, vals_range], &[blob_range])?;

        let (uses_out, vals_out) = if has_4d_nodata {
            // SAFETY: Non-null, bounded, and disjointness checked above.
            let u = unsafe { raw_uninit_u8_opt(pUsesNoData, n_bands_usize)? };
            // SAFETY: Non-null, bounded, and disjointness checked above.
            let v = unsafe { raw_unaligned_slots_opt::<c_double, 8>(noDataValues, n_bands_usize)? };
            (u, v)
        } else {
            (None, None)
        };

        // SAFETY: Verified non-null, blob-dimension-matched, bounded, and disjoint from all other
        // buffers; caller guarantees exclusive writable `pData` bytes for call duration.
        let mut dst = unsafe { raw_out_bytes(pData.cast::<MaybeUninit<u8>>(), total_dst_bytes)? };
        let mut valid_out = if let Some(len) = mask_len {
            // SAFETY: Verified non-null, bounded, and disjoint from all other buffers.
            Some(unsafe { raw_out_bytes(pValidBytes.cast::<MaybeUninit<u8>>(), len)? })
        } else {
            None
        };

        codec::decode_lerc2_with_info(
            blob,
            &info,
            nMasks,
            valid_out.as_mut(),
            nDepth,
            nCols,
            nRows,
            nBands,
            n_pix,
            band_bytes,
            dt,
            &mut dst,
            NoDataOut { uses_no_data: uses_out, no_data_values: vals_out },
        )
    } else {
        let hdr0 = lerc1::cntz_image::peek_header(blob)?;
        if hdr0.width != nCols || hdr0.height != nRows {
            return Err(ErrCode::Failed);
        }
        // LERC1 ignores `nDepth > 1` (`Lerc.cpp:511-512`), writing `n_pix * nBands * elem_size`.
        let lerc1_dst_bytes = n_pix
            .checked_mul(elem_size)
            .and_then(|b| b.checked_mul(nBands as usize))
            .ok_or(ErrCode::DimensionsTooLarge)?;
        if lerc1_dst_bytes > isize::MAX as usize {
            return Err(ErrCode::DimensionsTooLarge);
        }
        let data_range = Some(ByteRange::from_ptr(pData, lerc1_dst_bytes)?);
        let mask_range = mask_len.map(|len| ByteRange::from_ptr(pValidBytes, len)).transpose()?;
        ensure_disjoint(&[data_range, mask_range], &[blob_range])?;

        // SAFETY: Verified non-null, LERC1-dimension-matched, bounded, and disjoint.
        let mut dst = unsafe { raw_out_bytes(pData.cast::<MaybeUninit<u8>>(), lerc1_dst_bytes)? };
        let mut valid_out = if let Some(len) = mask_len {
            // SAFETY: Verified non-null, bounded, and disjoint from all other buffers.
            Some(unsafe { raw_out_bytes(pValidBytes.cast::<MaybeUninit<u8>>(), len)? })
        } else {
            None
        };
        lerc1::decode::decode_bands(
            blob,
            nCols,
            nRows,
            nBands,
            nMasks,
            dt,
            dst.as_write_bytes_mut(),
            valid_out.as_mut().map(ByteSink::as_write_bytes_mut),
        )
    }
}

/// # Safety
///
/// Same caller preconditions as `lerc_decodeToDouble_4D`.
#[allow(clippy::too_many_arguments)]
unsafe fn decode_to_double_4d_ffi(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nMasks: c_int,
    pValidBytes: *mut c_uchar,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    pData: *mut c_double,
    pUsesNoData: *mut c_uchar,
    noDataValues: *mut c_double,
) -> LercResult<()> {
    if pLercBlob.is_null()
        || blobSize == 0
        || pData.is_null()
        || nDepth <= 0
        || nCols <= 0
        || nRows <= 0
        || nBands <= 0
    {
        return Err(ErrCode::WrongParam);
    }
    if !(nMasks == 0 || nMasks == 1 || nMasks == nBands) || (nMasks > 0 && pValidBytes.is_null()) {
        return Err(ErrCode::WrongParam);
    }

    let n_pix = (nCols as usize).checked_mul(nRows as usize).ok_or(ErrCode::DimensionsTooLarge)?;
    let total_f64_bytes = n_pix
        .checked_mul(nDepth as usize)
        .and_then(|v| v.checked_mul(nBands as usize))
        .and_then(|v| v.checked_mul(size_of::<f64>()))
        .ok_or(ErrCode::DimensionsTooLarge)?;
    if total_f64_bytes > isize::MAX as usize {
        return Err(ErrCode::DimensionsTooLarge);
    }
    let mask_len = if nMasks > 0 {
        Some(n_pix.checked_mul(nMasks as usize).ok_or(ErrCode::DimensionsTooLarge)?)
    } else {
        None
    };

    let blob_range = Some(ByteRange::from_ptr(pLercBlob, blobSize as usize)?);
    // SAFETY: Verified non-null and `blobSize > 0`; disjointness against all mutable outputs is
    // checked below before forming any `&mut` reference into caller memory.
    let blob = unsafe { raw_read_bytes(pLercBlob, blobSize as usize)? };
    let info = codec::get_blob_info(blob)?;
    if info.n_depth != nDepth
        || info.n_cols != nCols
        || info.n_rows != nRows
        || info.n_bands != nBands
    {
        return Err(ErrCode::Failed);
    }

    let n_bands_usize = nBands as usize;
    let has_4d_nodata = info.version > 0 && info.n_uses_no_data_value > 0 && nDepth > 1;
    let data_range = Some(ByteRange::from_ptr(pData, total_f64_bytes)?);
    let mask_range = mask_len.map(|len| ByteRange::from_ptr(pValidBytes, len)).transpose()?;
    let (uses_range, vals_range) = if has_4d_nodata {
        if nMasks < info.n_masks {
            return Err(ErrCode::WrongParam);
        }
        if pUsesNoData.is_null() || noDataValues.is_null() {
            return Err(ErrCode::HasNoData);
        }
        let nd_bytes = n_bands_usize
            .checked_mul(size_of::<c_double>())
            .filter(|&b| b <= isize::MAX as usize)
            .ok_or(ErrCode::WrongParam)?;
        (
            Some(ByteRange::from_ptr(pUsesNoData, n_bands_usize)?),
            Some(ByteRange::from_ptr(noDataValues, nd_bytes)?),
        )
    } else {
        (None, None)
    };
    ensure_disjoint(&[data_range, mask_range, uses_range, vals_range], &[blob_range])?;

    let (uses_out, vals_out) = if has_4d_nodata {
        // SAFETY: Non-null, bounded, and disjointness checked above.
        let u = unsafe { raw_uninit_u8_opt(pUsesNoData, n_bands_usize)? };
        // SAFETY: Non-null, bounded, and disjointness checked above.
        let v = unsafe { raw_unaligned_slots_opt::<c_double, 8>(noDataValues, n_bands_usize)? };
        (u, v)
    } else {
        (None, None)
    };

    // SAFETY: Verified non-null, bounded, and disjoint from all other buffers; `OutBytes` writes
    // bytes without requiring `c_double` pointer alignment.
    let mut dst = unsafe { raw_out_bytes(pData.cast::<MaybeUninit<u8>>(), total_f64_bytes)? };

    let mut valid_out = if let Some(len) = mask_len {
        // SAFETY: Verified non-null, bounded, and disjoint from all other buffers.
        Some(unsafe { raw_out_bytes(pValidBytes.cast::<MaybeUninit<u8>>(), len)? })
    } else {
        None
    };

    codec::decode_to_double_with_info(
        blob,
        &info,
        nMasks,
        valid_out.as_mut(),
        nDepth,
        nCols,
        nRows,
        nBands,
        &mut dst,
        NoDataOut { uses_no_data: uses_out, no_data_values: vals_out },
    )
}

/// # Safety
///
/// Caller must satisfy all `Lerc_c_api.h` pointer contracts:
/// - `pLercBlob`: non-null single contiguous allocation of `blobSize` initialized readable bytes.
/// - `pData`: non-null single allocation valid for exclusive writes of
///   `nDepth * nCols * nRows * nBands * sizeof(dataType)` bytes (`<= isize::MAX`).
/// - `pValidBytes`: if `nMasks > 0`, non-null exclusive writable `nCols * nRows * nMasks` bytes.
/// - Mutable output buffers are mutually disjoint from each other and `pLercBlob` for the call.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_decode"))]
pub unsafe extern "C" fn lerc_decode(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nMasks: c_int,
    pValidBytes: *mut c_uchar,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    dataType: c_uint,
    pData: *mut c_void,
) -> lerc_status {
    // SAFETY: Forwards exact pointer contracts to `lerc_decode_4D`.
    unsafe {
        lerc_decode_4D(
            pLercBlob,
            blobSize,
            nMasks,
            pValidBytes,
            nDepth,
            nCols,
            nRows,
            nBands,
            dataType,
            pData,
            core::ptr::null_mut(),
            core::ptr::null_mut(),
        )
    }
}

/// # Safety
///
/// Same pointer contracts as `lerc_decode`, with `pData` pointing within one single contiguous
/// allocation valid for exclusive writes of `nDepth * nCols * nRows * nBands * 8` bytes.
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_decodeToDouble"))]
pub unsafe extern "C" fn lerc_decodeToDouble(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nMasks: c_int,
    pValidBytes: *mut c_uchar,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    pData: *mut c_double,
) -> lerc_status {
    // SAFETY: Forwards exact pointer contracts to `lerc_decodeToDouble_4D`.
    unsafe {
        lerc_decodeToDouble_4D(
            pLercBlob,
            blobSize,
            nMasks,
            pValidBytes,
            nDepth,
            nCols,
            nRows,
            nBands,
            pData,
            core::ptr::null_mut(),
            core::ptr::null_mut(),
        )
    }
}

/// # Safety
///
/// Same pointer contracts as `lerc_decode`, plus `pUsesNoData` (`nBands` bytes) and `noDataValues`
/// (`nBands * 8` bytes) required non-null, exclusively writable, and mutually disjoint from all
/// other buffers when decoding a 4D blob (`nUsesNoDataValue > 0 && nDepth > 1`).
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_decode_4D"))]
pub unsafe extern "C" fn lerc_decode_4D(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nMasks: c_int,
    pValidBytes: *mut c_uchar,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    dataType: c_uint,
    pData: *mut c_void,
    pUsesNoData: *mut c_uchar,
    noDataValues: *mut c_double,
) -> lerc_status {
    ffi_guard(|| {
        // SAFETY: Validated inside `decode_4d_ffi` under this function's pointer preconditions.
        unsafe {
            decode_4d_ffi(
                pLercBlob,
                blobSize,
                nMasks,
                pValidBytes,
                nDepth,
                nCols,
                nRows,
                nBands,
                dataType,
                pData,
                pUsesNoData,
                noDataValues,
            )
        }
    })
}

/// # Safety
///
/// Same pointer contracts as `lerc_decodeToDouble`, plus `pUsesNoData` (`nBands` bytes) and
/// `noDataValues` (`nBands * 8` bytes) required non-null, exclusively writable, and mutually
/// disjoint from all other buffers when decoding a 4D blob (`nUsesNoDataValue > 0 && nDepth > 1`).
// SAFETY: Exported symbol matches `Lerc_c_api.h` C signature (verified by
// `lerc_rs_signatures_test`) and uniqueness is enforced by `--cfg=prefixed` / `mutually_exclusive_guard`.
#[unsafe(export_name = prefix!("lerc_decodeToDouble_4D"))]
pub unsafe extern "C" fn lerc_decodeToDouble_4D(
    pLercBlob: *const c_uchar,
    blobSize: c_uint,
    nMasks: c_int,
    pValidBytes: *mut c_uchar,
    nDepth: c_int,
    nCols: c_int,
    nRows: c_int,
    nBands: c_int,
    pData: *mut c_double,
    pUsesNoData: *mut c_uchar,
    noDataValues: *mut c_double,
) -> lerc_status {
    ffi_guard(|| {
        // SAFETY: Validated inside `decode_to_double_4d_ffi` under this function's preconditions.
        unsafe {
            decode_to_double_4d_ffi(
                pLercBlob,
                blobSize,
                nMasks,
                pValidBytes,
                nDepth,
                nCols,
                nRows,
                nBands,
                pData,
                pUsesNoData,
                noDataValues,
            )
        }
    })
}

#[cfg(test)]
#[path = "ffi_tests.rs"]
mod tests;

#[cfg(kani)]
#[path = "ffi_kani.rs"]
mod ffi_kani;
