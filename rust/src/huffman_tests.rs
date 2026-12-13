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
fn huffman_matches_libcxx_tie_break_golden_vector() {
    // Histogram with multiple equal-weight tie-breaks; libstdc++ differs on syms 9 and 10.
    let histo = [2i32, 2, 0, 1, 0, 1, 1, 2, 0, 1, 1, 3];
    let mut h = Huffman::new();
    h.compute_codes(&histo).unwrap();

    let expected = [
        (3, 2),
        (3, 3),
        (0, 0),
        (4, 0),
        (0, 0),
        (4, 1),
        (4, 2),
        (3, 4),
        (0, 0),
        (3, 5),
        (4, 3),
        (2, 3),
    ];
    for (idx, &(len, code)) in expected.iter().enumerate() {
        assert_eq!(h.codes()[idx], HuffmanCode { len, code }, "sym={idx}");
    }

    let mut tbl = Vec::new();
    h.write_code_table(&mut tbl, 6).unwrap();
    let expected_hex = [
        0x04, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x0e, 0x00, 0x00,
        0x00, 0x83, 0x0b, 0x04, 0x39, 0x8c, 0xda, 0x00, 0x4c, 0x4f, 0x29, 0x01,
    ];
    assert_eq!(tbl, expected_hex);
}

#[test]
fn huffman_round_trip_code_table_trailing_zeros_and_32bit_aligned_end() {
    // Include trailing zeros `[.., 0, 0, 0]` to exercise `j_rev` backward scan in `get_range`,
    // and wrap-around peak near boundaries.
    let mut histo = vec![0i32; 256];
    histo[2] = 500;
    histo[5] = 250;
    histo[240] = 120;
    histo[245] = 60;
    histo[250] = 30;

    let mut enc = Huffman::new();
    enc.compute_codes(&histo).unwrap();
    let (est_bytes, avg_bpp) = enc.compute_compressed_size(&histo).unwrap();
    assert!(avg_bpp > 0.0 && est_bytes > 16);

    let mut stream = Vec::new();
    enc.write_code_table(&mut stream, 6).unwrap();
    let syms = [2usize, 5, 240, 245, 250, 2, 2, 250, 5, 240];
    let mut bit_pos = 0;
    for &s in &syms {
        let code = enc.codes()[s];
        Huffman::push_value(&mut stream, &mut bit_pos, code.code, usize::from(code.len)).unwrap();
    }
    stream.extend_from_slice(&[0u8; 4]);

    let mut dec = Huffman::new();
    let mut r = ByteReader::new(&stream);
    dec.read_code_table(&mut r, 6).unwrap();
    assert_eq!(dec.codes(), enc.codes());
    let lut_bits = dec.build_tree_from_codes().unwrap();
    assert!(lut_bits <= 12);

    let mut dec_bit_pos = 0;
    let mut decoded = Vec::new();
    for _ in 0..syms.len() {
        decoded.push(dec.decode_one_value(&mut r, &mut dec_bit_pos).unwrap());
    }
    assert_eq!(decoded, syms);

    // Non-wrap-around range with trailing zeros + exact 32-bit-aligned table codes (`bit_pos == 0`).
    let histo_aligned = [10i32, 10, 10, 10, 10, 10, 10, 10, 0, 0];
    let mut h_aligned = Huffman::new();
    h_aligned.compute_codes(&histo_aligned).unwrap();
    let mut tbl_aligned = Vec::new();
    h_aligned.write_code_table(&mut tbl_aligned, 6).unwrap();
    let mut dec_aligned = Huffman::new();
    let mut r_aligned = ByteReader::new(&tbl_aligned);
    dec_aligned.read_code_table(&mut r_aligned, 6).unwrap();
    assert_eq!(r_aligned.remaining(), 0);
}

#[test]
fn huffman_deep_tree_over_12_bits_and_depth_over_32_limit() {
    // 16 Fibonacci weights -> max code length 15 (> 12-bit LUT threshold) -> tree fallback path.
    let mut histo = vec![0i32; 16];
    let (mut a, mut b) = (1i32, 1i32);
    for slot in &mut histo {
        *slot = a;
        let next = a + b;
        a = b;
        b = next;
    }

    let mut enc = Huffman::new();
    enc.compute_codes(&histo).unwrap();
    let max_len = enc.codes().iter().map(|c| c.len).max().unwrap();
    assert!(max_len > 12 && max_len <= 32, "max_len={max_len}");

    let mut stream = Vec::new();
    enc.write_code_table(&mut stream, 6).unwrap();
    let mut bit_pos = 0;
    for sym in 0..histo.len() {
        let c = enc.codes()[sym];
        Huffman::push_value(&mut stream, &mut bit_pos, c.code, usize::from(c.len)).unwrap();
    }
    stream.extend_from_slice(&[0u8; 8]);

    let mut dec = Huffman::new();
    let mut r = ByteReader::new(&stream);
    dec.read_code_table(&mut r, 6).unwrap();
    assert_eq!(dec.build_tree_from_codes().unwrap(), 12);

    let mut dec_bp = 0;
    for expected in 0..histo.len() {
        assert_eq!(dec.decode_one_value(&mut r, &mut dec_bp).unwrap(), expected);
    }

    // Truncated stream inside deep tree must fail cleanly (`decode_one_value` returns Failed).
    // Starting at bit_pos=20 in a 4-byte buffer leaves only 12 bits, exhausting `w0` inside the 15-bit tree.
    let short_buf = vec![0u8; 4];
    let mut short_r = ByteReader::new(&short_buf);
    let mut short_bp = 20;
    assert_eq!(dec.decode_one_value(&mut short_r, &mut short_bp), Err(ErrCode::Failed));

    // 34 Fibonacci weights force a Huffman tree of depth 33 (> 32 bit limit) -> ErrCode::Failed.
    let mut fib34 = vec![0i32; 34];
    let (mut x, mut y) = (1i32, 1i32);
    for slot in &mut fib34 {
        *slot = x;
        let next = x + y;
        x = y;
        y = next;
    }
    assert_eq!(enc.compute_codes(&fib34), Err(ErrCode::Failed));
}

#[test]
fn huffman_handles_u16_truncation_unassigned_lut_and_error_paths() {
    let mut h = Huffman::new();
    assert_eq!(h.compute_codes(&[]), Err(ErrCode::Failed));
    assert_eq!(h.compute_codes(&[5, 0, 0]), Err(ErrCode::Failed));
    assert_eq!(h.compute_codes(&vec![1; MAX_HISTO_SIZE]), Err(ErrCode::Failed));
    assert_eq!(h.set_codes(Vec::new()), Err(ErrCode::Failed));
    assert_eq!(h.compute_compressed_size(&[1, 1]), Err(ErrCode::Failed));

    // Version 1, invalid range, and wrap-around overflow headers fail cleanly.
    for hdr in [[1i32, 4, 0, 4], [4, 4, 3, 2], [4, 0, 0, 1], [4, 4, 0, 9]] {
        let mut buf = Vec::new();
        for w in hdr {
            try_push_i32_le(&mut buf, w).unwrap();
        }
        assert_eq!(h.read_code_table(&mut ByteReader::new(&buf), 6), Err(ErrCode::Failed));
    }

    // Mismatch on length count (`i1 - i0 == 3`, BitStuffer says 2).
    let mut mismatch = Vec::new();
    for w in [4i32, 4, 0, 3] {
        try_push_i32_le(&mut mismatch, w).unwrap();
    }
    bitstuffer2::encode_simple(&mut mismatch, &[1, 1], 6).unwrap();
    assert_eq!(h.read_code_table(&mut ByteReader::new(&mismatch), 6), Err(ErrCode::Failed));

    // C++ `(unsigned short)` truncation parity golden (`Huffman.cpp:226`):
    // Three 19-bit lengths [26, 196608, 131072] truncate to [26, 0, 0] -> succeeds!
    let cpp_u16_trunc = [
        0x04, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00,
        0x00, 0x93, 0x03, 0x1a, 0x00, 0x00, 0x00, 0x18, 0x00, 0x80, 0x26, 0x42, 0x00, 0x00, 0x00,
        0x00,
    ];
    h.read_code_table(&mut ByteReader::new(&cpp_u16_trunc), 3).unwrap();
    assert!(h.build_tree_from_codes().is_ok());

    // `compute_compressed_size` on all-zero or >i32::MAX-byte inputs, and empty/invalid `get_range`.
    assert_eq!(h.compute_compressed_size(&[0, 0]), Err(ErrCode::Failed));
    assert_eq!(h.compute_compressed_size(&[i32::MAX, i32::MAX]), Err(ErrCode::Failed));
    h.clear();
    assert_eq!(h.compute_num_bytes_code_table(), Err(ErrCode::Failed));
    h.set_codes(vec![HuffmanCode { len: 0, code: 0 }]).unwrap();
    assert_eq!(h.compute_num_bytes_code_table(), Err(ErrCode::Failed));
    h.set_codes(vec![HuffmanCode { len: 33, code: 0 }]).unwrap();
    assert_eq!(h.compute_num_bytes_code_table(), Err(ErrCode::Failed));

    // `bit_unstuff_codes` rejects len > 32 and truncated code bitstreams.
    let mut too_long_len = Vec::new();
    for w in [4i32, 4, 0, 2] {
        try_push_i32_le(&mut too_long_len, w).unwrap();
    }
    bitstuffer2::encode_simple(&mut too_long_len, &[33, 1], 6).unwrap();
    assert_eq!(h.read_code_table(&mut ByteReader::new(&too_long_len), 6), Err(ErrCode::Failed));

    let mut trunc_codes = Vec::new();
    for w in [4i32, 4, 0, 2] {
        try_push_i32_le(&mut trunc_codes, w).unwrap();
    }
    bitstuffer2::encode_simple(&mut trunc_codes, &[1, 1], 6).unwrap();
    assert_eq!(h.read_code_table(&mut ByteReader::new(&trunc_codes), 6), Err(ErrCode::Failed));

    // OOB LUT code: len = 2, code = 7 (>= 1 << 2) must fail instead of indexing past decode_lut.
    h.clear();
    h.set_codes(vec![HuffmanCode { len: 1, code: 0 }, HuffmanCode { len: 2, code: 7 }]).unwrap();
    assert_eq!(h.build_tree_from_codes(), Err(ErrCode::Failed));

    // Incomplete code table (`len = 2, code = 0` only in 2-bit LUT): hitting unassigned slot fails.
    h.set_codes(vec![HuffmanCode { len: 2, code: 0 }, HuffmanCode { len: 2, code: 1 }]).unwrap();
    assert_eq!(h.build_tree_from_codes().unwrap(), 2);
    let mut bad_sym = ByteReader::new(&[0xFF, 0xFF, 0xFF, 0xFF]);
    let mut bp = 0;
    assert_eq!(h.decode_one_value(&mut bad_sym, &mut bp), Err(ErrCode::Failed));

    // Corrupt `push_value` / `decode_one_value` parameter checks.
    let mut out = Vec::new();
    let mut bad_bp = 32;
    assert_eq!(Huffman::push_value(&mut out, &mut bad_bp, 0, 1), Err(ErrCode::Failed));
    assert_eq!(
        h.decode_one_value(&mut ByteReader::new(&[0u8; 4]), &mut bad_bp),
        Err(ErrCode::Failed)
    );
}

#[test]
fn huffman_throughput_sanity_check() {
    let mut histo = vec![0i32; 256];
    for (i, slot) in histo.iter_mut().enumerate() {
        *slot = ((i * 13 + 7) & 63) as i32 + 1;
    }
    let mut h = Huffman::new();
    h.compute_codes(&histo).unwrap();
    let mut buf = Vec::with_capacity(20_000);
    h.write_code_table(&mut buf, 6).unwrap();
    let mut bp = 0;
    for i in 0..4096usize {
        let c = h.codes()[i & 255];
        Huffman::push_value(&mut buf, &mut bp, c.code, usize::from(c.len)).unwrap();
    }
    buf.extend_from_slice(&[0u8; 8]);

    let mut dec = Huffman::new();
    let mut r = ByteReader::new(&buf);
    dec.read_code_table(&mut r, 6).unwrap();
    dec.build_tree_from_codes().unwrap();
    let mut dbp = 0;
    for i in 0..4096usize {
        assert_eq!(dec.decode_one_value(&mut r, &mut dbp).unwrap(), i & 255);
    }
}

#[test]
fn decode_delta_all_valid_stride3_lut_miss_resync_and_zero_height() {
    // 14-symbol unbalanced distribution forcing code lengths > 12 bits (exceeds 12-bit LUT)
    // so `decode_delta_all_valid` exercises LUT-miss slow-path resync at stride 3.
    let mut codes = Vec::new();
    for len in 1..=13_u16 {
        let code = ((1_u32 << len) - 1) ^ 1; // all 1s except LSB 0 -> deep tree
        codes.push(HuffmanCode { len, code });
    }
    codes.push(HuffmanCode { len: 13, code: (1_u32 << 13) - 1 }); // sym 13 = all 1s (13 bits)

    let mut h = Huffman::new();
    h.set_codes(codes).unwrap();
    h.build_tree_from_codes().unwrap();

    // 2x2x3 = 12 symbols across 3 bands: mix short (len 1..3) and long (len 13, sym 12 & 13) codes.
    let syms: [usize; 12] = [0, 12, 1, 13, 12, 2, 13, 0, 1, 13, 12, 3];
    let mut stream = Vec::new();
    let mut bp = 0usize;
    for &s in &syms {
        let c = h.codes()[s];
        Huffman::push_value(&mut stream, &mut bp, c.code, usize::from(c.len)).unwrap();
    }
    stream.extend_from_slice(&[0u8; 8]);

    let mut dec = HuffmanBitDecoder::new(&h, &ByteReader::new(&stream)).unwrap();
    let mut dst = [0u8; 12];
    dec.decode_delta_all_valid(&mut dst, 2, 2, 3, 0).unwrap();

    // Compare against sequential `decode_one_value` reference with identical delta prediction.
    let mut ref_dst = [0u8; 12];
    let mut r_ref = ByteReader::new(&stream);
    let mut bp_ref = 0usize;
    for d in 0..3usize {
        let mut row0_prev = 0u8;
        for i in 0..2usize {
            let s0 = h.decode_one_value(&mut r_ref, &mut bp_ref).unwrap() as i32;
            let mut prev = row0_prev.wrapping_add(s0 as u8);
            ref_dst[i * 6 + d] = prev;
            row0_prev = prev;
            let s1 = h.decode_one_value(&mut r_ref, &mut bp_ref).unwrap() as i32;
            prev = prev.wrapping_add(s1 as u8);
            ref_dst[i * 6 + 3 + d] = prev;
        }
    }
    assert_eq!(dst, ref_dst);

    // Zero height with `width = usize::MAX` returns `Ok(())` without multiplication overflow.
    let mut zero_dec = HuffmanBitDecoder::new(&h, &ByteReader::new(&[0u8; 8])).unwrap();
    zero_dec.decode_delta_all_valid(&mut [], usize::MAX, 0, 3, 0).unwrap();
}

#[test]
fn huffman_bit_writer_decoder_lut_widths_and_error_paths() {
    // 1. `compute_compressed_size` error paths: zero histogram & > i32::MAX total bytes.
    let mut h2 = Huffman::new();
    h2.compute_codes(&[5, 5]).unwrap();
    assert_eq!(h2.compute_compressed_size(&[0, 0]), Err(ErrCode::Failed));
    let mut h16 = Huffman::new();
    h16.set_codes(vec![HuffmanCode { len: 16, code: 0 }, HuffmanCode { len: 16, code: 1 }])
        .unwrap();
    assert_eq!(h16.compute_compressed_size(&[i32::MAX, 1]), Err(ErrCode::Failed));

    // 2. `HuffmanBitWriter::default()`, invalid len, and unreserved Vec growth on push & finish.
    let mut w = HuffmanBitWriter::default();
    assert_eq!(w.push(&mut Vec::new(), 0, 0), Err(ErrCode::Failed));
    assert_eq!(w.push(&mut Vec::new(), 0, 33), Err(ErrCode::Failed));
    let mut out = Vec::new();
    w.push(&mut out, 0xAB_CDEF, 24).unwrap();
    w.push(&mut out, 0x555, 12).unwrap();
    w.finish(&mut out).unwrap();

    // 3. `HuffmanBitDecoder` empty/unbuilt/slow-path/EOF error paths.
    assert!(HuffmanBitDecoder::new(&Huffman::new(), &ByteReader::new(&[0u8; 8])).is_err());
    h2.build_tree_from_codes().unwrap();
    let mut empty_dec = HuffmanBitDecoder::new(&h2, &ByteReader::new(&[])).unwrap();
    assert_eq!(empty_dec.decode_next(), Err(ErrCode::Failed));

    // >12-bit tree triggers `decode_tree_slow` via `decode_next`, plus truncation & skip branches.
    let mut codes13 = Vec::new();
    for len in 1..=13_u16 {
        codes13.push(HuffmanCode { len, code: ((1_u32 << len) - 1) ^ 1 });
    }
    codes13.push(HuffmanCode { len: 13, code: (1_u32 << 13) - 1 });
    let mut h13 = Huffman::new();
    h13.set_codes(codes13).unwrap();
    h13.build_tree_from_codes().unwrap();

    let mut w13 = HuffmanBitWriter::new();
    let mut s13 = Vec::new();
    for &sym in &[13usize, 0, 12] {
        let c = h13.codes()[sym];
        w13.push(&mut s13, c.code, u32::from(c.len)).unwrap();
    }
    w13.finish(&mut s13).unwrap();
    let mut dec13 = HuffmanBitDecoder::new(&h13, &ByteReader::new(&s13)).unwrap();
    assert_eq!(dec13.decode_next().unwrap(), 13);
    assert_eq!(dec13.decode_next().unwrap(), 0);
    assert_eq!(dec13.decode_next().unwrap(), 12);

    // 4 bytes of 0xFF (32 bits): decode 2 long syms (26 bits), 3rd hits EOF inside `decode_tree_slow`.
    let mut short_ff = HuffmanBitDecoder::new(&h13, &ByteReader::new(&[0xFF; 4])).unwrap();
    let _ = short_ff.decode_next().unwrap();
    let _ = short_ff.decode_next().unwrap();
    assert_eq!(short_ff.decode_next(), Err(ErrCode::Failed));

    // Direct slow-path coverage for empty `tree_nodes` and `skip > 0` refill branches.
    let mut dec_skip_empty = HuffmanBitDecoder::new(&h13, &ByteReader::new(&[])).unwrap();
    dec_skip_empty.num_bits_to_skip = 1;
    assert_eq!(dec_skip_empty.decode_tree_slow(), Err(ErrCode::Failed));
    dec_skip_empty.tree_nodes = &[];
    assert_eq!(dec_skip_empty.decode_tree_slow(), Err(ErrCode::Failed));

    let mut dec_skip_ok = HuffmanBitDecoder::new(&h13, &ByteReader::new(&[0xFF; 4])).unwrap();
    dec_skip_ok.avail = 0;
    dec_skip_ok.num_bits_to_skip = 1;
    let _ = dec_skip_ok.decode_tree_slow();

    // 4. `decode_delta_all_valid` invalid `n_depth`, LUT bit widths 1..=11, `dst` too small, bad LUT bits.
    let mut d_bad = HuffmanBitDecoder::new(&h2, &ByteReader::new(&[0u8; 8])).unwrap();
    assert_eq!(d_bad.decode_delta_all_valid(&mut [0u8; 8], 2, 2, 2, 0), Err(ErrCode::Failed));

    for max_len in [1usize, 3, 5, 6, 7, 8, 9, 10, 11] {
        let mut codes = Vec::new();
        if max_len == 1 {
            codes.push(HuffmanCode { len: 1, code: 0 });
            codes.push(HuffmanCode { len: 1, code: 1 });
        } else {
            for l in 1..=max_len {
                codes.push(HuffmanCode { len: l as u16, code: ((1_u32 << l) - 1) ^ 1 });
            }
            codes.push(HuffmanCode { len: max_len as u16, code: (1_u32 << max_len) - 1 });
        }
        let mut hl = Huffman::new();
        hl.set_codes(codes).unwrap();
        assert_eq!(hl.build_tree_from_codes().unwrap(), max_len);

        let mut wr = HuffmanBitWriter::new();
        let mut stream = Vec::new();
        for &s in &[0usize, 1, 0, 1] {
            let c = hl.codes()[s];
            wr.push(&mut stream, c.code, u32::from(c.len)).unwrap();
        }
        wr.finish(&mut stream).unwrap();

        let mut dec = HuffmanBitDecoder::new(&hl, &ByteReader::new(&stream)).unwrap();
        let mut dst = [0u8; 4];
        dec.decode_delta_all_valid(&mut dst, 2, 2, 1, 0).unwrap();

        assert_eq!(dec.decode_delta_all_valid(&mut [0u8; 1], 2, 2, 1, 0), Err(ErrCode::Failed));
        dec.num_bits_lut = 99;
        assert_eq!(dec.decode_delta_all_valid(&mut [0u8; 4], 2, 2, 1, 0), Err(ErrCode::Failed));
    }
}
