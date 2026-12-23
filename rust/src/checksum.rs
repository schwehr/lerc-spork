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

//! Fletcher-32 checksum matching `Lerc2::ComputeChecksumFletcher32`.

#![forbid(unsafe_code)]

#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

/// Maximum number of 16-bit pairs summed before folding to keep sums within `u32`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const FLETCHER_CHUNK_PAIRS: usize = 359;

#[cfg(verus_keep_ghost)]
verus! {
    /// Combines two adjacent bytes `(b0, b1)` big-endian as `(b0 << 8) + b1`.
    pub open spec fn spec_pair_word(p: [u8; 2]) -> int {
        (p[0] as int) * 256 + (p[1] as int)
    }

    /// Exact integer accumulation of the scalar C++ inner loop (`Lerc2.cpp:1016-1019`) over `pairs`.
    pub open spec fn spec_fletcher_accum(s1: int, s2: int, pairs: Seq<[u8; 2]>) -> (int, int)
        decreases pairs.len(),
    {
        if pairs.len() == 0 {
            (s1, s2)
        } else {
            let (p1, p2) = spec_fletcher_accum(s1, s2, pairs.drop_last());
            let n1 = p1 + spec_pair_word(pairs.last());
            let n2 = p2 + n1;
            (n1, n2)
        }
    }

    /// Single 16-bit carry fold `(x & 0xffff) + (x >> 16)`.
    pub open spec fn spec_fold_u32(x: u32) -> u32 {
        add(x & 0xffffu32, x >> 16u32)
    }

    /// Exact C++ 359-pair chunked folding loop (`Lerc2.cpp:1013-1023`).
    pub open spec fn spec_fletcher_chunks(s1: u32, s2: u32, pairs: Seq<[u8; 2]>) -> (u32, u32)
        decreases pairs.len(),
    {
        if pairs.len() == 0 {
            (s1, s2)
        } else {
            let take: int = if pairs.len() >= 359 {
                359int
            } else {
                pairs.len() as int
            };
            let (a1, a2) = spec_fletcher_accum(s1 as int, s2 as int, pairs.subrange(0, take));
            let f1 = spec_fold_u32(a1 as u32);
            let f2 = spec_fold_u32(a2 as u32);
            spec_fletcher_chunks(f1, f2, pairs.subrange(take, pairs.len() as int))
        }
    }

    /// Exact bit-for-bit specification of C++ `Lerc2::ComputeChecksumFletcher32` (`Lerc2.cpp:1009-1033`).
    pub open spec fn spec_fletcher32_exact(bytes: Seq<u8>) -> u32 {
        let n_pairs = bytes.len() / 2;
        let pairs = Seq::new(n_pairs as nat, |i: int| [bytes[2 * i], bytes[2 * i + 1]]);
        let (c1, c2) = spec_fletcher_chunks(0xffffu32, 0xffffu32, pairs);
        let (t1, t2) = if bytes.len() % 2 == 1 {
            let w: u32 = ((bytes[bytes.len() - 1] as u32) << 8u32);
            let n1: u32 = add(c1, w);
            let n2: u32 = add(c2, n1);
            (n1, n2)
        } else {
            (c1, c2)
        };
        let r1 = spec_fold_u32(t1);
        let r2 = spec_fold_u32(t2);
        (r2 << 16u32) | r1
    }

    proof fn lemma_fold_bounds(x: u32)
        ensures
            spec_fold_u32(x) as int == (x & 0xffffu32) as int + (x >> 16u32) as int,
            spec_fold_u32(x) <= 0x1_fffeu32,
            x <= 0x1_fffeu32 ==> spec_fold_u32(x) <= 0xffffu32,
            (x & 0xffffu32).wrapping_add(x >> 16u32) == spec_fold_u32(x),
    {
        assert(((x & 0xffffu32) as u64) + ((x >> 16u32) as u64) <= 0x1_fffeu64) by (bit_vector);
        assert(add(x & 0xffffu32, x >> 16u32) <= 0x1_fffeu32) by (bit_vector);
        assert(x <= 0x1_fffeu32 ==> add(x & 0xffffu32, x >> 16u32) <= 0xffffu32) by (bit_vector);
    }

    proof fn lemma_word_shift_or(b0: u8, b1: u8)
        ensures
            ((b0 as u32) << 8u32) | (b1 as u32) == ((b0 as u32) * 256u32 + (b1 as u32)),
            (((b0 as u32) << 8u32) | (b1 as u32)) <= 0xffffu32,
    {
        assert((((b0 as u32) << 8u32) | (b1 as u32)) == ((b0 as u32) * 256u32 + (b1 as u32))) by (bit_vector);
        assert((((b0 as u32) << 8u32) | (b1 as u32)) <= 0xffffu32) by (bit_vector);
    }

    proof fn lemma_fletcher_accum_append(s1: int, s2: int, a: Seq<[u8; 2]>, b: Seq<[u8; 2]>)
        ensures
            spec_fletcher_accum(s1, s2, a + b)
                == spec_fletcher_accum(
                    spec_fletcher_accum(s1, s2, a).0,
                    spec_fletcher_accum(s1, s2, a).1,
                    b,
                ),
        decreases b.len(),
    {
        if b.len() == 0 {
            assert(a + b =~= a);
        } else {
            let b_init = b.drop_last();
            assert((a + b).drop_last() =~= a + b_init);
            assert((a + b).last() == b.last());
            lemma_fletcher_accum_append(s1, s2, a, b_init);
        }
    }

    /// Proves that the 8-pair unrolled weighted-sum formula equals 8 scalar accumulation steps.
    proof fn lemma_fletcher_block8_exact(s1: int, s2: int, b: [[u8; 2]; 8])
        ensures
            ({
                let w0 = spec_pair_word(b[0]);
                let w1 = spec_pair_word(b[1]);
                let w2 = spec_pair_word(b[2]);
                let w3 = spec_pair_word(b[3]);
                let w4 = spec_pair_word(b[4]);
                let w5 = spec_pair_word(b[5]);
                let w6 = spec_pair_word(b[6]);
                let w7 = spec_pair_word(b[7]);
                let s_words = w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7;
                let s_weighted = w0 * 8 + w1 * 7 + w2 * 6 + w3 * 5 + w4 * 4 + w5 * 3 + w6 * 2 + w7;
                spec_fletcher_accum(s1, s2, b@) == (s1 + s_words, s2 + s1 * 8 + s_weighted)
            }),
    {
        let seq = b@;
        assert(seq.subrange(0, 1).drop_last() =~= seq.subrange(0, 0));
        assert(seq.subrange(0, 2).drop_last() =~= seq.subrange(0, 1));
        assert(seq.subrange(0, 3).drop_last() =~= seq.subrange(0, 2));
        assert(seq.subrange(0, 4).drop_last() =~= seq.subrange(0, 3));
        assert(seq.subrange(0, 5).drop_last() =~= seq.subrange(0, 4));
        assert(seq.subrange(0, 6).drop_last() =~= seq.subrange(0, 5));
        assert(seq.subrange(0, 7).drop_last() =~= seq.subrange(0, 6));
        assert(seq.drop_last() =~= seq.subrange(0, 7));
        assert(spec_fletcher_accum(s1, s2, seq.subrange(0, 0)) == (s1, s2));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 1));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 2));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 3));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 4));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 5));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 6));
        let _ = spec_fletcher_accum(s1, s2, seq.subrange(0, 7));
    }

    /// Triangular upper bound `k*(k+1)/2 * 0xffff` on the weighted contribution to `sum2`.
    pub closed spec fn spec_tri_bound(k: int) -> int {
        (k * (k + 1) / 2) * 0xffff
    }

    /// Proves that `FLETCHER_CHUNK_PAIRS = 359` keeps `sum1` and `sum2` strictly within `u32::MAX`
    /// during both 8-pair blocks and remainder pairs.
    proof fn lemma_block8_no_u32_overflow(
        k: int,
        pre_s1: int,
        pre_s2: int,
        cur_s1: int,
        cur_s2: int,
        s_words: int,
        s_weighted: int,
    )
        requires
            0 <= k && k + 8 <= FLETCHER_CHUNK_PAIRS,
            0 <= pre_s1 <= 0x1_fffe,
            0 <= pre_s2 <= 0x1_fffe,
            0 <= cur_s1 <= pre_s1 + k * 0xffff,
            0 <= cur_s2 <= pre_s2 + k * pre_s1 + spec_tri_bound(k),
            0 <= s_words <= 8 * 0xffff,
            0 <= s_weighted <= 36 * 0xffff,
        ensures
            cur_s1 + s_words <= pre_s1 + (k + 8) * 0xffff,
            cur_s1 + s_words <= u32::MAX as int,
            cur_s1 * 8 <= u32::MAX as int,
            cur_s2 + cur_s1 * 8 + s_weighted <= pre_s2 + (k + 8) * pre_s1 + spec_tri_bound(k + 8),
            cur_s2 + cur_s1 * 8 + s_weighted <= u32::MAX as int,
    {
        assert(cur_s1 * 8 + s_weighted + cur_s2 <= pre_s2 + (k + 8) * pre_s1 + ((k + 8) * (k + 9) / 2) * 0xffff) by (nonlinear_arith)
            requires
                0 <= k && k + 8 <= 359,
                0 <= pre_s1,
                cur_s1 <= pre_s1 + k * 0xffff,
                cur_s2 <= pre_s2 + k * pre_s1 + (k * (k + 1) / 2) * 0xffff,
                s_weighted <= 36 * 0xffff;
        assert(pre_s2 + (k + 8) * pre_s1 + ((k + 8) * (k + 9) / 2) * 0xffff <= u32::MAX as int) by (nonlinear_arith)
            requires
                0 <= k && k + 8 <= 359,
                0 <= pre_s1 <= 0x1_fffe,
                0 <= pre_s2 <= 0x1_fffe;
    }

    proof fn lemma_rem1_no_u32_overflow(
        k: int,
        pre_s1: int,
        pre_s2: int,
        cur_s1: int,
        cur_s2: int,
        w: int,
    )
        requires
            0 <= k && k + 1 <= FLETCHER_CHUNK_PAIRS,
            0 <= pre_s1 <= 0x1_fffe,
            0 <= pre_s2 <= 0x1_fffe,
            0 <= cur_s1 <= pre_s1 + k * 0xffff,
            0 <= cur_s2 <= pre_s2 + k * pre_s1 + spec_tri_bound(k),
            0 <= w <= 0xffff,
        ensures
            cur_s1 + w <= pre_s1 + (k + 1) * 0xffff,
            cur_s1 + w <= u32::MAX as int,
            cur_s2 + cur_s1 + w <= pre_s2 + (k + 1) * pre_s1 + spec_tri_bound(k + 1),
            cur_s2 + cur_s1 + w <= u32::MAX as int,
    {
        assert(cur_s2 + cur_s1 + w <= pre_s2 + (k + 1) * pre_s1 + ((k + 1) * (k + 2) / 2) * 0xffff) by (nonlinear_arith)
            requires
                0 <= k && k + 1 <= 359,
                0 <= pre_s1,
                cur_s1 <= pre_s1 + k * 0xffff,
                cur_s2 <= pre_s2 + k * pre_s1 + (k * (k + 1) / 2) * 0xffff,
                w <= 0xffff;
        assert(pre_s2 + (k + 1) * pre_s1 + ((k + 1) * (k + 2) / 2) * 0xffff <= u32::MAX as int) by (nonlinear_arith)
            requires
                0 <= k && k + 1 <= 359,
                0 <= pre_s1 <= 0x1_fffe,
                0 <= pre_s2 <= 0x1_fffe;
    }

    /// Splitting a `359`-pair prefix out of `spec_fletcher_chunks`.
    proof fn lemma_fletcher_chunks_step(s1: u32, s2: u32, pairs: Seq<[u8; 2]>, idx: int)
        requires
            0 <= idx,
            idx * FLETCHER_CHUNK_PAIRS < pairs.len(),
        ensures
            ({
                let start = idx * FLETCHER_CHUNK_PAIRS;
                let end = if start + FLETCHER_CHUNK_PAIRS <= pairs.len() {
                    start + FLETCHER_CHUNK_PAIRS
                } else {
                    pairs.len() as int
                };
                let chunk = pairs.subrange(start, end);
                let (a1, a2) = spec_fletcher_accum(s1 as int, s2 as int, chunk);
                let f1 = spec_fold_u32(a1 as u32);
                let f2 = spec_fold_u32(a2 as u32);
                spec_fletcher_chunks(s1, s2, pairs.subrange(start, pairs.len() as int))
                    == spec_fletcher_chunks(f1, f2, pairs.subrange(end, pairs.len() as int))
            }),
    {
        let start = idx * FLETCHER_CHUNK_PAIRS;
        let suffix = pairs.subrange(start, pairs.len() as int);
        let take: int = if suffix.len() >= FLETCHER_CHUNK_PAIRS {
            FLETCHER_CHUNK_PAIRS as int
        } else {
            suffix.len() as int
        };
        let end = start + take;
        assert(suffix.subrange(0, take) =~= pairs.subrange(start, end));
        assert(suffix.subrange(take, suffix.len() as int) =~= pairs.subrange(end, pairs.len() as int));
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret as int == spec_pair_word(pair),
        ret <= 0xffffu32,
))]
fn fletcher_word(pair: [u8; 2]) -> u32 {
    let [b0, b1] = pair;
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_word_shift_or(b0, b1);
    }
    (u32::from(b0) << 8) | u32::from(b1)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret.0 as int == spec_pair_word(blk[0]) + spec_pair_word(blk[1])
            + spec_pair_word(blk[2]) + spec_pair_word(blk[3])
            + spec_pair_word(blk[4]) + spec_pair_word(blk[5])
            + spec_pair_word(blk[6]) + spec_pair_word(blk[7]),
        ret.1 as int == spec_pair_word(blk[0]) * 8 + spec_pair_word(blk[1]) * 7
            + spec_pair_word(blk[2]) * 6 + spec_pair_word(blk[3]) * 5
            + spec_pair_word(blk[4]) * 4 + spec_pair_word(blk[5]) * 3
            + spec_pair_word(blk[6]) * 2 + spec_pair_word(blk[7]),
        ret.0 as int <= 8 * 0xffff,
        ret.1 as int <= 36 * 0xffff,
))]
fn fletcher_block8_contrib(blk: [[u8; 2]; 8]) -> (u32, u32) {
    let [p0, p1, p2, p3, p4, p5, p6, p7] = blk;
    let w0 = fletcher_word(p0);
    let w1 = fletcher_word(p1);
    let w2 = fletcher_word(p2);
    let w3 = fletcher_word(p3);
    let w4 = fletcher_word(p4);
    let w5 = fletcher_word(p5);
    let w6 = fletcher_word(p6);
    let w7 = fletcher_word(p7);
    let s_words = ((w0 + w1) + (w2 + w3)) + ((w4 + w5) + (w6 + w7));
    let s_weighted = (w0 * 8 + w1 * 7)
        + (w2 * 6 + w3 * 5)
        + ((w4 * 4 + w5 * 3) + (w6 * 2 + w7));
    (s_words, s_weighted)
}

/// Computes LERC2's modified byte-wise Fletcher-32 checksum over `bytes` (`Lerc2.cpp:1037-1064`).
///
/// Adjacent bytes `(b0, b1)` are combined big-endian as `(b0 << 8) + b1`, with any trailing odd
/// byte treated as `(b << 8)`. Empty slices return `0xffff_ffff`.
#[must_use]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        ret == spec_fletcher32_exact(bytes@),
        bytes@.len() == 0 ==> ret == 0xffff_ffffu32,
))]
pub fn compute_checksum_fletcher32(bytes: &[u8]) -> u32 {
    let mut sum1: u32 = 0xffff;
    let mut sum2: u32 = 0xffff;

    let (pairs, tail) = bytes.as_chunks::<2>();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost ref_pairs: Seq<[u8; 2]> =
            Seq::new((bytes@.len() / 2) as nat, |i: int| [bytes@[2 * i], bytes@[2 * i + 1]]);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pairs@ =~= ref_pairs) by {
            assert(pairs@.len() == ref_pairs.len());
            assert forall|i: int| 0 <= i < pairs@.len() implies #[trigger] pairs@[i] == ref_pairs[i] by {
                assert(pairs@[i]@[0] == bytes@[i * 2 + 0]);
                assert(pairs@[i]@[1] == bytes@[i * 2 + 1]);
                assert(pairs@[i] == [pairs@[i]@[0], pairs@[i]@[1]]);
            };
        };
        assert(pairs@.subrange(0, pairs@.len() as int) =~= pairs@);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        it =>
        invariant
            sum1 <= 0x1_fffeu32,
            sum2 <= 0x1_fffeu32,
            pairs@ == ref_pairs,
            it.seq().len() == (pairs@.len() + FLETCHER_CHUNK_PAIRS as int - 1) / (FLETCHER_CHUNK_PAIRS as int),
            forall|ci: int| #![trigger it.seq()[ci]]
                0 <= ci < it.seq().len() ==> {
                    let s = ci * FLETCHER_CHUNK_PAIRS as int;
                    let e = if s + FLETCHER_CHUNK_PAIRS as int <= pairs@.len() {
                        s + FLETCHER_CHUNK_PAIRS as int
                    } else {
                        pairs@.len() as int
                    };
                    it.seq()[ci]@ == pairs@.subrange(s, e)
                },
            ({
                let done: int = if it.index() * FLETCHER_CHUNK_PAIRS <= pairs@.len() {
                    it.index() * FLETCHER_CHUNK_PAIRS
                } else {
                    pairs@.len() as int
                };
                spec_fletcher_chunks(0xffffu32, 0xffffu32, pairs@)
                    == spec_fletcher_chunks(sum1, sum2, pairs@.subrange(done, pairs@.len() as int))
            }),
    ))]
    for chunk in pairs.chunks(FLETCHER_CHUNK_PAIRS) {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre_s1: int = sum1 as int;
            let ghost pre_s2: int = sum2 as int;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let ci = it.index();
            assert(chunk@ == it.seq()[ci]@);
            assert(ci * FLETCHER_CHUNK_PAIRS < pairs@.len()) by (nonlinear_arith)
                requires
                    0 <= ci,
                    ci < (pairs@.len() + 358) / 359;
            assert(chunk@.len() <= FLETCHER_CHUNK_PAIRS);
        }
        let (blocks8, rem) = chunk.as_chunks::<8>();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            b_it =>
            invariant
                chunk@.len() <= FLETCHER_CHUNK_PAIRS,
                blocks8@.len() == chunk@.len() / 8,
                b_it.seq().len() == blocks8@.len(),
                forall|bi: int| 0 <= bi < blocks8@.len() ==> *#[trigger] b_it.seq()[bi] == blocks8@[bi],
                forall|bi: int, bj: int|
                    0 <= bi < blocks8@.len() && 0 <= bj < 8 ==> #[trigger] blocks8@[bi]@[bj] == chunk@[bi * 8 + bj],
                pre_s1 <= 0x1_fffe,
                pre_s2 <= 0x1_fffe,
                0 <= pre_s1,
                0 <= pre_s2,
                sum1 as int <= pre_s1 + (b_it.index() * 8) * 0xffff,
                sum2 as int <= pre_s2 + (b_it.index() * 8) * pre_s1
                    + spec_tri_bound(b_it.index() * 8),
                spec_fletcher_accum(pre_s1, pre_s2, chunk@.subrange(0, b_it.index() * 8))
                    == (sum1 as int, sum2 as int),
        ))]
        for &blk in blocks8 {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost cur_s1: int = sum1 as int;
                let ghost cur_s2: int = sum2 as int;
            }
            let (s_words, s_weighted) = fletcher_block8_contrib(blk);
            #[cfg(verus_keep_ghost)]
            proof! {
                let k: int = b_it.index() * 8;
                assert(k + 8 <= FLETCHER_CHUNK_PAIRS);
                lemma_block8_no_u32_overflow(k, pre_s1, pre_s2, cur_s1, cur_s2, s_words as int, s_weighted as int);
            }
            sum2 = sum2.wrapping_add(sum1.wrapping_mul(8)).wrapping_add(s_weighted);
            sum1 = sum1.wrapping_add(s_words);
            #[cfg(verus_keep_ghost)]
            proof! {
                let k: int = b_it.index() * 8;
                assert(blk == blocks8@[b_it.index()]);
                assert(chunk@.subrange(0, k + 8) =~= chunk@.subrange(0, k) + blk@) by {
                    assert(chunk@.subrange(0, k + 8).len() == k + 8);
                    assert forall|j: int| 0 <= j < 8 implies chunk@[k + j] == blk@[j] by {
                        assert(blocks8@[b_it.index()]@[j] == chunk@[b_it.index() * 8 + j]);
                    };
                };
                lemma_fletcher_accum_append(pre_s1, pre_s2, chunk@.subrange(0, k), blk@);
                lemma_fletcher_block8_exact(cur_s1, cur_s2, blk);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost base_rem: int = (blocks8@.len() * 8) as int;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            r_it =>
            invariant
                chunk@.len() <= FLETCHER_CHUNK_PAIRS,
                0 <= base_rem,
                base_rem + rem@.len() == chunk@.len(),
                r_it.seq().len() == rem@.len(),
                forall|rj: int| 0 <= rj < rem@.len() ==> *#[trigger] r_it.seq()[rj] == rem@[rj],
                forall|rj: int| 0 <= rj < rem@.len() ==> #[trigger] rem@[rj] == chunk@[base_rem + rj],
                pre_s1 <= 0x1_fffe,
                pre_s2 <= 0x1_fffe,
                0 <= pre_s1,
                0 <= pre_s2,
                sum1 as int <= pre_s1 + (base_rem + r_it.index()) * 0xffff,
                sum2 as int <= pre_s2 + (base_rem + r_it.index()) * pre_s1
                    + spec_tri_bound(base_rem + r_it.index()),
                spec_fletcher_accum(pre_s1, pre_s2, chunk@.subrange(0, base_rem + r_it.index()))
                    == (sum1 as int, sum2 as int),
        ))]
        for &[b0, b1] in rem {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost cur_s1: int = sum1 as int;
                let ghost cur_s2: int = sum2 as int;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(((b0 as u32) << 8u32) == (b0 as u32) * 256u32) by (bit_vector);
                let k: int = base_rem + r_it.index();
                let w: int = (b0 as int) * 256 + (b1 as int);
                lemma_rem1_no_u32_overflow(k, pre_s1, pre_s2, cur_s1, cur_s2, w);
            }
            sum1 = sum1.wrapping_add(u32::from(b0) << 8).wrapping_add(u32::from(b1));
            sum2 = sum2.wrapping_add(sum1);
            #[cfg(verus_keep_ghost)]
            proof! {
                let k: int = base_rem + r_it.index();
                assert(chunk@.subrange(0, k + 1).drop_last() =~= chunk@.subrange(0, k));
                assert(chunk@[k] == rem@[r_it.index()]);
                assert(chunk@.subrange(0, k + 1).last() == [b0, b1]);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(chunk@.subrange(0, chunk@.len() as int) =~= chunk@);
            lemma_fold_bounds(sum1);
            lemma_fold_bounds(sum2);
            lemma_fletcher_chunks_step(pre_s1 as u32, pre_s2 as u32, pairs@, it.index());
        }
        sum1 = (sum1 & 0xffff).wrapping_add(sum1 >> 16);
        sum2 = (sum2 & 0xffff).wrapping_add(sum2 >> 16);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        let final_idx = (pairs@.len() + FLETCHER_CHUNK_PAIRS as int - 1) / (FLETCHER_CHUNK_PAIRS as int);
        assert(final_idx * FLETCHER_CHUNK_PAIRS >= pairs@.len()) by (nonlinear_arith)
            requires final_idx == (pairs@.len() + 358) / 359, pairs@.len() >= 0;
        assert(pairs@.subrange(pairs@.len() as int, pairs@.len() as int) =~= Seq::<[u8; 2]>::empty());
        assert(spec_fletcher_chunks(0xffffu32, 0xffffu32, pairs@) == (sum1, sum2));
    }

    if let Some(&b) = tail.first() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(tail@.len() == 1);
            assert(bytes@.len() % 2 == 1);
            assert(b == bytes@[bytes@.len() - 1]);
            assert(((b as u32) << 8u32) <= 0xff00u32) by (bit_vector);
        }
        sum1 = sum1.wrapping_add(u32::from(b) << 8);
        sum2 = sum2.wrapping_add(sum1);
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_fold_bounds(sum1);
        lemma_fold_bounds(sum2);
        assert(spec_fold_u32(0xffffu32) == 0xffffu32) by (bit_vector);
        assert(bytes@.len() == 0 ==> sum1 == 0xffffu32 && sum2 == 0xffffu32);
    }
    sum1 = (sum1 & 0xffff).wrapping_add(sum1 >> 16);
    sum2 = (sum2 & 0xffff).wrapping_add(sum2 >> 16);

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bytes@.len() == 0 ==> sum1 == 0xffffu32 && sum2 == 0xffffu32);
        assert(((0xffffu32 << 16u32) | 0xffffu32) == 0xffff_ffffu32) by (bit_vector);
    }
    (sum2 << 16) | sum1
}

#[cfg(test)]
#[path = "checksum_tests.rs"]
mod tests;
