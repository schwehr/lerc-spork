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

namespace LercProofs.FloatBits

/-- Matches `limits::abs_f64` bit mask `bits & 0x7fff_ffff_ffff_ffff`. -/
def absBits64 (bits : BitVec 64) : BitVec 64 :=
  bits &&& 0x7fffffffffffffff#64

/-- Matches `limits::floor_f64` sign-magnitude check and bit-mask constants. -/
def isNanOrInf64 (bits : BitVec 64) : Prop :=
  0x7ff0000000000000#64 ≤ absBits64 bits

/-- Clearing bit 63 yields a non-negative sign bit (`msb = false`). -/
theorem absBits64_nonneg (bits : BitVec 64) : (absBits64 bits).msb = false := by
  dsimp [absBits64]
  rw [BitVec.msb_and]
  have h : (0x7fffffffffffffff#64).msb = false := by decide
  rw [h]
  simp

/-- `absBits64` is idempotent. -/
theorem absBits64_idempotent (bits : BitVec 64) :
    absBits64 (absBits64 bits) = absBits64 bits := by
  dsimp [absBits64]
  rw [BitVec.and_assoc]
  have h : 0x7fffffffffffffff#64 &&& 0x7fffffffffffffff#64 = 0x7fffffffffffffff#64 := by decide
  rw [h]

/-- `absBits64` agrees with `bits` on bits `0..62` and zeros bit 63. -/
theorem absBits64_lt_pow63 (bits : BitVec 64) : (absBits64 bits).toNat < 2 ^ 63 := by
  dsimp [absBits64]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Low `k`-bit fraction mask used in `floor_f64` and `round_f64` (`(1 <<< (52 - exp)) - 1`)
    is strictly below `2^52` whenever `exp ≥ 0`. -/
theorem fracMask_lt_pow52 (sh : Nat) (_h1 : 1 ≤ sh) (h52 : sh ≤ 52) :
    (1 <<< sh) - 1 < 2 ^ 52 := by
  have hpow : 1 <<< sh = 2 ^ sh := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hle : 2 ^ sh ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) h52
  have hpos : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
  omega

/-- Halfway rounding bit `(1 <<< (51 - exp))` never overlaps sign or exponent bits (`≥ 52`). -/
theorem halfBit_lt_pow52 (halfSh : Nat) (h : halfSh ≤ 51) :
    1 <<< halfSh < 2 ^ 52 := by
  have hpow : 1 <<< halfSh = 2 ^ halfSh := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hle : 2 ^ halfSh ≤ 2 ^ 51 := Nat.pow_le_pow_right (by decide) h
  have hgap : 2 ^ 51 < 2 ^ 52 := by decide
  exact Nat.lt_of_le_of_lt hle hgap

end LercProofs.FloatBits
