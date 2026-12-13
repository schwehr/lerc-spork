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
use crate::limits::try_push_i32_le;

fn make_lerc1_header(width: i32, height: i32, max_z_error: f64) -> Vec<u8> {
    let mut hdr = Vec::new();
    hdr.extend_from_slice(LERC1_MAGIC);
    try_push_i32_le(&mut hdr, LERC1_VERSION).unwrap();
    try_push_i32_le(&mut hdr, LERC1_TYPE_CNTZ).unwrap();
    try_push_i32_le(&mut hdr, height).unwrap();
    try_push_i32_le(&mut hdr, width).unwrap();
    hdr.extend_from_slice(&max_z_error.to_le_bytes());
    hdr
}

fn push_part_header(buf: &mut Vec<u8>, nv: i32, nh: i32, num_bytes: i32, max_val: f32) {
    try_push_i32_le(buf, nv).unwrap();
    try_push_i32_le(buf, nh).unwrap();
    try_push_i32_le(buf, num_bytes).unwrap();
    buf.extend_from_slice(&max_val.to_le_bytes());
}

#[test]
fn lerc1_cntz_header_s1_nan_and_s2_only_z_part_dims() {
    let valid_blob = include_bytes!("../../testdata/valid/lerc1_v0_unsigned_offset_u8_2x2.lerc");

    // S1 parity: `NaN` `maxZErrorInFile` is accepted (matching `CntZImage.cpp:121`), while `> 1e12` rejects.
    let mut nan_err = valid_blob.to_vec();
    nan_err[26..34].copy_from_slice(&f64::NAN.to_le_bytes());
    let mut img = CntZImage::new();
    let hdr = img
        .read(&mut ByteReader::new(&nan_err), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ)
        .unwrap();
    assert!(hdr.max_z_error.is_nan());

    // Wrong magic fails; OOM/invalid dims in `BandPart::CntAndZ` reset `width`/`height` cleanly.
    let mut bad_magic = valid_blob.to_vec();
    bad_magic[0] = b'X';
    assert_eq!(
        img.read(&mut ByteReader::new(&bad_magic), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
        Err(ErrCode::Failed)
    );
    let zero_hdr = make_lerc1_header(0, 0, 0.5);
    assert_eq!(
        img.read(&mut ByteReader::new(&zero_hdr), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
        Err(ErrCode::Failed)
    );

    // Calling `BandPart::ZOnly` on an empty uninitialized `CntZImage` fails cleanly.
    let empty_img = CntZImage::new();
    let mut empty_mut = empty_img;
    assert_eq!(
        empty_mut.read(&mut ByteReader::new(valid_blob), LERC1_MAX_Z_ERROR_LIMIT, BandPart::ZOnly),
        Err(ErrCode::Failed)
    );
}

#[test]
fn lerc1_cntz_reuse_resets_ignore_mask_and_handles_masked_zero_elem_ztile() {
    let unmasked_blob = include_bytes!("../../testdata/valid/lerc1_v0_unsigned_offset_u8_2x2.lerc");
    let all_invalid = include_bytes!("../../testdata/valid/lerc1_v0_all_invalid_2x2.lerc");

    let mut img = CntZImage::new();
    img.read(&mut ByteReader::new(unmasked_blob), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ)
        .unwrap();
    assert_eq!(img.width(), 2);
    assert_eq!(img.height(), 2);

    // Reuse same `CntZImage` to decode an all-invalid masked stream (resets `decoder_can_ignore_mask`).
    img.read(&mut ByteReader::new(all_invalid), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ)
        .unwrap();
    assert!(img.pixels().iter().all(|px| px.cnt == 0.0));

    // Masked all-invalid tile with `compr_flag == 1, num_elements == 0` succeeds.
    let mut masked_empty_tile = make_lerc1_header(2, 2, 0.25);
    push_part_header(&mut masked_empty_tile, 0, 0, 0, 0.0); // cnt const 0 -> decoder_can_ignore_mask = false
    let z_payload = [0x81u8, 0x00, 0x81, 0x00]; // comprFlag=1 (1B offset=0) + bitstuffer(numElements=0)
    push_part_header(&mut masked_empty_tile, 1, 1, z_payload.len() as i32, 0.0);
    masked_empty_tile.extend_from_slice(&z_payload);
    img.read(&mut ByteReader::new(&masked_empty_tile), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ)
        .unwrap();
    assert!(img.pixels().iter().all(|px| px.cnt == 0.0));
}

#[test]
fn lerc1_cntz_remainder_tiles_5x5_2x2_and_s2_mismatched_zonly_header() {
    // Build a 5x5 2x2-tiled LERC1 image (nominal tile 2x2 + remainder edge row/col of width/height 1).
    let mut blob = make_lerc1_header(5, 5, 0.5);
    // Cnt part: 2x2 tiles -> 9 sub-tiles visited (sizes: 2x2, 2x2, 2x1; 2x2, 2x2, 2x1; 1x2, 1x2, 1x1).
    // All 9 tiles use `comprFlag = 4` (const valid cnt = 1.0).
    let cnt_payload = vec![4u8; 9];
    push_part_header(&mut blob, 2, 2, cnt_payload.len() as i32, 1.0);
    blob.extend_from_slice(&cnt_payload);

    // Z part: 2x2 tiles -> 9 sub-tiles, raw f32 (`comprFlag = 0`) filling values `0.0..25.0`.
    let mut z_payload = Vec::new();
    let mut tile_z = vec![0.0f32; 25];
    let dims = [
        (0..2, 0..2),
        (0..2, 2..4),
        (0..2, 4..5),
        (2..4, 0..2),
        (2..4, 2..4),
        (2..4, 4..5),
        (4..5, 0..2),
        (4..5, 2..4),
        (4..5, 4..5),
    ];
    let mut val = 1.0f32;
    for (rows, cols) in dims {
        z_payload.push(0u8); // comprFlag = 0 (raw f32)
        for r in rows {
            for c in cols.clone() {
                tile_z[r * 5 + c] = val;
                z_payload.extend_from_slice(&val.to_le_bytes());
                val += 1.0;
            }
        }
    }
    push_part_header(&mut blob, 2, 2, z_payload.len() as i32, 25.0);
    blob.extend_from_slice(&z_payload);

    let mut img = CntZImage::new();
    img.read(&mut ByteReader::new(&blob), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ).unwrap();
    let actual_z: Vec<f32> = img.pixels().iter().map(|p| p.z).collect();
    assert_eq!(actual_z, tile_z);

    // S2 parity: band 1 with `onlyZPart` (`BandPart::ZOnly`) having header dims `7x9` or `0x0` still
    // decodes using band 0's active `5x5` grid (`CntZImage.cpp:127`).
    for (b1_w, b1_h) in [(7, 9), (0, 0)] {
        let mut z_only = make_lerc1_header(b1_w, b1_h, 0.5);
        push_part_header(&mut z_only, 2, 2, z_payload.len() as i32, 25.0);
        z_only.extend_from_slice(&z_payload);
        let h1 = img
            .read(&mut ByteReader::new(&z_only), LERC1_MAX_Z_ERROR_LIMIT, BandPart::ZOnly)
            .unwrap();
        assert_eq!((h1.width, h1.height), (b1_w, b1_h));
        assert_eq!((img.width(), img.height()), (5, 5));
    }
}

#[test]
fn lerc1_cntz_part_tile_and_flt_error_paths() {
    let hdr = make_lerc1_header(2, 2, 0.5);
    let mut img = CntZImage::new();

    // Out-of-range part header (numBytes < 0, numTilesVert > height, numTilesHori > width).
    for (nv, nh, nb) in [(0, 0, -1), (3, 1, 0), (1, 3, 0)] {
        let mut bad_part = hdr.clone();
        push_part_header(&mut bad_part, nv, nh, nb, 1.0);
        assert_eq!(
            img.read(&mut ByteReader::new(&bad_part), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
            Err(ErrCode::Failed)
        );
    }

    // Z part has numTilesVert == 0 (invalid for `TilePart::Z`).
    let mut bad_z_tiles = hdr.clone();
    push_part_header(&mut bad_z_tiles, 0, 0, 0, 1.0);
    push_part_header(&mut bad_z_tiles, 0, 1, 1, 1.0);
    bad_z_tiles.push(2);
    assert_eq!(
        img.read(&mut ByteReader::new(&bad_z_tiles), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
        Err(ErrCode::Failed)
    );

    // Tiled cnt errors: invalid comprFlag > 4, read_flt(0) via bits67 == 3, unconsumed cnt trailer
    // in a complete 2-part image, and unconsumed Z trailer.
    for cnt_payload in [vec![5u8], vec![0xC1u8], vec![2u8, 0xFFu8]] {
        let mut b = hdr.clone();
        push_part_header(&mut b, 1, 1, cnt_payload.len() as i32, 1.0);
        b.extend_from_slice(&cnt_payload);
        push_part_header(&mut b, 1, 1, 1, 0.0);
        b.push(2);
        assert_eq!(
            img.read(&mut ByteReader::new(&b), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
            Err(ErrCode::Failed)
        );
    }
    let mut trailing_z = hdr.clone();
    push_part_header(&mut trailing_z, 0, 0, 0, 1.0);
    push_part_header(&mut trailing_z, 1, 1, 2, 0.0);
    trailing_z.extend_from_slice(&[2u8, 0xFF]);
    assert_eq!(
        img.read(&mut ByteReader::new(&trailing_z), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
        Err(ErrCode::Failed)
    );

    // Bit-stuffed cnt tile with `numElements < tile num_pixel`.
    let mut short_cnt = hdr.clone();
    let short_cnt_payload = [0x81u8, 0x01, 0x81, 0x01, 0x00];
    push_part_header(&mut short_cnt, 1, 1, short_cnt_payload.len() as i32, 1.0);
    short_cnt.extend_from_slice(&short_cnt_payload);
    assert_eq!(
        img.read(&mut ByteReader::new(&short_cnt), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
        Err(ErrCode::Failed)
    );

    // Unmasked Z tile (`decoder_can_ignore_mask == true`) with `tmp_data_vec.len() != max_num_pixel` + 2B offset.
    let mut unmasked_short_z = hdr.clone();
    push_part_header(&mut unmasked_short_z, 0, 0, 0, 1.0);
    push_part_header(&mut unmasked_short_z, 1, 1, 6, 5.0);
    unmasked_short_z.extend_from_slice(&[0x41u8, 0x0A, 0x00, 0x81, 0x01, 0x00]);
    assert_eq!(
        img.read(
            &mut ByteReader::new(&unmasked_short_z),
            LERC1_MAX_Z_ERROR_LIMIT,
            BandPart::CntAndZ
        ),
        Err(ErrCode::Failed)
    );

    // Masked Z tile (`decoder_can_ignore_mask == false`) exhausting `src_iter` across valid pixels.
    let mut masked_short_z = hdr;
    let rle_payload =
        [(-1i16).to_le_bytes().as_slice(), &[0xF0u8], (-32768i16).to_le_bytes().as_slice()]
            .concat();
    push_part_header(&mut masked_short_z, 0, 0, rle_payload.len() as i32, 1.0);
    masked_short_z.extend_from_slice(&rle_payload);
    push_part_header(&mut masked_short_z, 1, 1, 6, 5.0);
    masked_short_z.extend_from_slice(&[0x41u8, 0x0A, 0x00, 0x81, 0x01, 0x00]);
    assert_eq!(
        img.read(&mut ByteReader::new(&masked_short_z), LERC1_MAX_Z_ERROR_LIMIT, BandPart::CntAndZ),
        Err(ErrCode::Failed)
    );
}
