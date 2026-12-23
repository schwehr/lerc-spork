// Pure-safe integer/bitvector kernels extracted verbatim from `lerc-rs` for Aeneas/Charon
// Lean extraction testing (`fpl/unit_types.rs`, `checksum.rs`, `limits.rs`).

pub fn move_bits_to_front_u32(a: u32) -> u32 {
    let mant = a & 0x007f_ffff;
    let exp = (a & 0x7f80_0000) << 1;
    let sign = (a >> 8) & 0x0080_0000;
    mant | exp | sign
}

pub fn undo_move_bits_to_front_u32(a: u32) -> u32 {
    let mant = a & 0x007f_ffff;
    let exp = (a >> 1) & 0x7f80_0000;
    let sign = (a & 0x0080_0000) << 8;
    mant | exp | sign
}

pub fn sub32_bit_flt(a: u32, b: u32) -> u32 {
    let mant = a.wrapping_sub(b) & 0x007f_ffff;
    let ae = (a >> 23) & 0x1ff;
    let be = (b >> 23) & 0x1ff;
    mant | ((ae.wrapping_sub(be) & 0x1ff) << 23)
}

pub fn add32_bit_flt(a: u32, b: u32) -> u32 {
    let mant = a.wrapping_add(b) & 0x007f_ffff;
    let ae = (a >> 23) & 0x1ff;
    let be = (b >> 23) & 0x1ff;
    mant | ((ae.wrapping_add(be) & 0x1ff) << 23)
}

pub fn sub64_bit_dbl(a: u64, b: u64) -> u64 {
    let am = a & 0x000f_ffff_ffff_ffff;
    let bm = b & 0x000f_ffff_ffff_ffff;
    let mant = am.wrapping_sub(bm) & 0x000f_ffff_ffff_ffff;
    let ae = (a >> 52) & 0xfff;
    let be = (b >> 52) & 0xfff;
    mant | ((ae.wrapping_sub(be) & 0xfff) << 52)
}

pub fn add64_bit_dbl(a: u64, b: u64) -> u64 {
    let am = a & 0x000f_ffff_ffff_ffff;
    let bm = b & 0x000f_ffff_ffff_ffff;
    let mant = am.wrapping_add(bm) & 0x000f_ffff_ffff_ffff;
    let ae = (a >> 52) & 0xfff;
    let be = (b >> 52) & 0xfff;
    mant | ((ae.wrapping_add(be) & 0xfff) << 52)
}

pub fn fletcher_fold_u32(x: u32) -> u32 {
    (x & 0xffff).wrapping_add(x >> 16)
}

pub fn check_dimensions_u64(
    n_depth: i32,
    n_cols: i32,
    n_rows: i32,
    elem_size: u64,
) -> Option<u64> {
    if n_depth <= 0 || n_cols <= 0 || n_rows <= 0 || elem_size == 0 {
        return None;
    }
    let rc = (n_cols as u64) * (n_rows as u64);
    let num_elems = rc.checked_mul(n_depth as u64)?;
    let band_bytes = num_elems.checked_mul(elem_size)?;
    if band_bytes > 2_147_483_648 {
        return None;
    }
    Some(num_elems)
}
