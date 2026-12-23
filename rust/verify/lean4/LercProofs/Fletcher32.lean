/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace LercProofs.Fletcher32

/-- Single 16-bit carry fold `(x & 0xffff) + (x >> 16)` in `Nat`. -/
def foldNat (x : Nat) : Nat :=
  x % 65536 + x / 65536

/-- Exact arithmetic fold preserves value modulo `65535 = 2^16 - 1`. -/
theorem foldNat_mod_65535 (x : Nat) : foldNat x % 65535 = x % 65535 := by
  dsimp [foldNat]
  have hdecomp : x = x % 65536 + 65536 * (x / 65536) := (Nat.mod_add_div x 65536).symm
  omega

/-- Single fold output bound: for any 32-bit `x < 2^32`, `foldNat x ≤ 0x1fffe = 131070`. -/
theorem foldNat_le_max (x : Nat) (hx : x < 2 ^ 32) : foldNat x ≤ 131070 := by
  dsimp [foldNat]
  omega

/-- Second fold closes into `≤ 0xffff = 65535` whenever input `≤ 0x1fffe = 131070`. -/
theorem double_fold_le_65535 (x : Nat) (hx : x ≤ 131070) : foldNat x ≤ 65535 := by
  dsimp [foldNat]
  omega

/-- Worst-case 359-pair chunk accumulation on `u32`:
    Starting from `s1, s2 ≤ 0x1fffe` and accumulating `k ≤ 359` 16-bit words (`≤ 0xffff`),
    the running sum `s2` never reaches `2^32 = 4294967296`. -/
theorem chunk_359_no_u32_overflow :
    let s0 := 131070
    let wmax := 65535
    let s1_end := s0 + 359 * wmax
    let s2_end := s0 + 359 * s0 + (359 * 360 / 2) * wmax
    s1_end < 2 ^ 32 ∧ s2_end < 2 ^ 32 := by
  decide

/-- Chunk size `360` DOES exceed `2^32` under worst-case inputs, proving `359` is tight! -/
theorem chunk_360_overflows_u32 :
    let s0 := 131070
    let wmax := 65535
    let s2_360 := s0 + 360 * s0 + (360 * 361 / 2) * wmax
    2 ^ 32 ≤ s2_360 := by
  decide

private def toPairs : List Nat → List (Nat × Nat)
  | b0 :: b1 :: rest => (b0, b1) :: toPairs rest
  | _ => []

private def accumPairs (s1 s2 : UInt32) : List (Nat × Nat) → UInt32 × UInt32
  | [] => (s1, s2)
  | (b0, b1) :: tl =>
    let s1' := s1 + (UInt32.ofNat b0 <<< (8 : UInt32)) + UInt32.ofNat b1
    let s2' := s2 + s1'
    accumPairs s1' s2' tl

private def foldU32 (x : UInt32) : UInt32 :=
  (x &&& (0xffff : UInt32)) + (x >>> (16 : UInt32))

private def chunkLoop (s1 s2 : UInt32) (ps : List (Nat × Nat)) : UInt32 × UInt32 :=
  match ps with
  | [] => (s1, s2)
  | p :: rest =>
    let chunk := p :: rest.take 358
    let rem := rest.drop 358
    let (a1, a2) := accumPairs s1 s2 chunk
    chunkLoop (foldU32 a1) (foldU32 a2) rem
termination_by ps.length

/-- Exact simulation of C++ `Lerc2::ComputeChecksumFletcher32` (`Lerc2.cpp:1009-1033`) on `UInt32`. -/
def fletcher32CppLoop (bytes : List Nat) : UInt32 :=
  let (c1, c2) := chunkLoop (0xffff : UInt32) (0xffff : UInt32) (toPairs bytes)
  let (t1, t2) :=
    if bytes.length % 2 == 1 then
      let last := bytes.getLast!
      let n1 := c1 + (UInt32.ofNat last <<< (8 : UInt32))
      (n1, c2 + n1)
    else
      (c1, c2)
  let r1 := foldU32 t1
  let r2 := foldU32 t2
  (r2 <<< (16 : UInt32)) ||| r1

/-- Exact 32-bit unsigned simulation of `Lerc2::ComputeChecksumFletcher32` (`Lerc2.cpp:1009-1033`)
    for `nPairs` repeated `(b0, b1)` pairs followed by `[t0, t1]` + odd straggler byte. -/
def fletcher32RepeatedBug001 (nPairs b0 b1 t0 t1 straggler : Nat) : Nat :=
  let m32 := 4294967296
  let rec rep (k s1 s2 : Nat) : Nat × Nat :=
    match k with
    | 0 => (s1, s2)
    | k' + 1 =>
      let s1' := (s1 + b0 * 256 + b1) % m32
      rep k' s1' ((s2 + s1') % m32)
  let (a1, a2) := rep nPairs 65535 65535
  let b1' := (a1 + t0 * 256 + t1) % m32
  let b2' := (a2 + b1') % m32
  let c1 := foldNat b1' % m32
  let c2 := foldNat b2' % m32
  let n1 := (c1 + straggler * 256) % m32
  let n2 := (c2 + n1) % m32
  let r1 := foldNat n1 % m32
  let r2 := foldNat n2 % m32
  ((r2 * 65536) % m32) ||| r1

set_option maxRecDepth 4096 in
/-- Machine-checked `BUG-001` counterexample (`r1 = 0x10000` ORs 1 into LSB of `r2` on odd straggler). -/
theorem bug001_exact_witness : fletcher32RepeatedBug001 256 0xff 0xff 0x01 0x00 0xff = 0x01010000 := by
  rfl

end LercProofs.Fletcher32
