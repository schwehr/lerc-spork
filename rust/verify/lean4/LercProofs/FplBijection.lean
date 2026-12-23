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

namespace LercProofs.FplBijection

/-- Matches `fpl::unit_types::move_bits_to_front_u32` (`rust/src/fpl/unit_types.rs:142`). -/
def moveBitsToFront32 (a : BitVec 32) : BitVec 32 :=
  let mant := a &&& 0x007fffff#32
  let exp := (a &&& 0x7f800000#32) <<< 1
  let sign := (a >>> 8) &&& 0x00800000#32
  mant ||| exp ||| sign

/-- Matches `fpl::unit_types::undo_move_bits_to_front_u32` (`rust/src/fpl/unit_types.rs:155`). -/
def undoMoveBitsToFront32 (a : BitVec 32) : BitVec 32 :=
  let mant := a &&& 0x007fffff#32
  let exp := (a >>> 1) &&& 0x7f800000#32
  let sign := (a &&& 0x00800000#32) <<< 8
  mant ||| exp ||| sign

/-- Matches `fpl::unit_types::sub32_bit_flt`. -/
def sub32BitFlt (a b : BitVec 32) : BitVec 32 :=
  let mant := (a - b) &&& 0x007fffff#32
  let ae := (a >>> 23) &&& 0x1ff#32
  let be := (b >>> 23) &&& 0x1ff#32
  mant ||| (((ae - be) &&& 0x1ff#32) <<< 23)

/-- Matches `fpl::unit_types::add32_bit_flt`. -/
def add32BitFlt (a b : BitVec 32) : BitVec 32 :=
  let mant := (a + b) &&& 0x007fffff#32
  let ae := (a >>> 23) &&& 0x1ff#32
  let be := (b >>> 23) &&& 0x1ff#32
  mant ||| (((ae + be) &&& 0x1ff#32) <<< 23)

/-- Matches `fpl::unit_types::sub64_bit_dbl`. -/
def sub64BitDbl (a b : BitVec 64) : BitVec 64 :=
  let am := a &&& 0x000fffffffffffff#64
  let bm := b &&& 0x000fffffffffffff#64
  let mant := (am - bm) &&& 0x000fffffffffffff#64
  let ae := (a >>> 52) &&& 0xfff#64
  let be := (b >>> 52) &&& 0xfff#64
  mant ||| (((ae - be) &&& 0xfff#64) <<< 52)

/-- Matches `fpl::unit_types::add64_bit_dbl`. -/
def add64BitDbl (a b : BitVec 64) : BitVec 64 :=
  let am := a &&& 0x000fffffffffffff#64
  let bm := b &&& 0x000fffffffffffff#64
  let mant := (am + bm) &&& 0x000fffffffffffff#64
  let ae := (a >>> 52) &&& 0xfff#64
  let be := (b >>> 52) &&& 0xfff#64
  mant ||| (((ae + be) &&& 0xfff#64) <<< 52)

-- Closed `Nat`-indexed mask lemmas backed by finite `decide` over `Fin 32` / `Fin 64`.
private theorem m23_lo (k : Nat) (h1 : k < 23) : (0x007fffff#32).getLsbD k = true :=
  (by decide : ∀ j : Fin 32, j.1 < 23 → (0x007fffff#32).getLsbD j.1 = true) ⟨k, by omega⟩ h1
private theorem m23_hi (k : Nat) (h1 : 23 ≤ k) (h2 : k < 32) : (0x007fffff#32).getLsbD k = false :=
  (by decide : ∀ j : Fin 32, 23 ≤ j.1 → (0x007fffff#32).getLsbD j.1 = false) ⟨k, h2⟩ h1
private theorem m8_lo (k : Nat) (h1 : k < 23) : (0x7f800000#32).getLsbD k = false :=
  (by decide : ∀ j : Fin 32, j.1 < 23 → (0x7f800000#32).getLsbD j.1 = false) ⟨k, by omega⟩ h1
private theorem m8_mid (k : Nat) (h1 : 23 ≤ k) (h2 : k ≤ 30) : (0x7f800000#32).getLsbD k = true :=
  (by decide : ∀ j : Fin 32, 23 ≤ j.1 → j.1 ≤ 30 → (0x7f800000#32).getLsbD j.1 = true) ⟨k, by omega⟩ h1 h2
private theorem m8_top : (0x7f800000#32).getLsbD 31 = false := by decide
private theorem ms_eq23 : (0x00800000#32).getLsbD 23 = true := by decide
private theorem ms_ne23 (k : Nat) (h1 : k ≠ 23) (h2 : k < 32) : (0x00800000#32).getLsbD k = false :=
  (by decide : ∀ j : Fin 32, j.1 ≠ 23 → (0x00800000#32).getLsbD j.1 = false) ⟨k, h2⟩ h1
private theorem m9_lo (k : Nat) (h1 : k < 9) : (0x1ff#32).getLsbD k = true :=
  (by decide : ∀ j : Fin 32, j.1 < 9 → (0x1ff#32).getLsbD j.1 = true) ⟨k, by omega⟩ h1
private theorem m9_hi (k : Nat) (h1 : 9 ≤ k) (h2 : k < 32) : (0x1ff#32).getLsbD k = false :=
  (by decide : ∀ j : Fin 32, 9 ≤ j.1 → (0x1ff#32).getLsbD j.1 = false) ⟨k, h2⟩ h1

private theorem m52_lo (k : Nat) (h1 : k < 52) : (0x000fffffffffffff#64).getLsbD k = true :=
  (by decide : ∀ j : Fin 64, j.1 < 52 → (0x000fffffffffffff#64).getLsbD j.1 = true) ⟨k, by omega⟩ h1
private theorem m52_hi (k : Nat) (h1 : 52 ≤ k) (h2 : k < 64) : (0x000fffffffffffff#64).getLsbD k = false :=
  (by decide : ∀ j : Fin 64, 52 ≤ j.1 → (0x000fffffffffffff#64).getLsbD j.1 = false) ⟨k, h2⟩ h1
private theorem m12_lo (k : Nat) (h1 : k < 12) : (0xfff#64).getLsbD k = true :=
  (by decide : ∀ j : Fin 64, j.1 < 12 → (0xfff#64).getLsbD j.1 = true) ⟨k, by omega⟩ h1
private theorem m12_hi (k : Nat) (h1 : 12 ≤ k) (h2 : k < 64) : (0xfff#64).getLsbD k = false :=
  (by decide : ∀ j : Fin 64, 12 ≤ j.1 → (0xfff#64).getLsbD j.1 = false) ⟨k, h2⟩ h1

set_option linter.deprecated false in
private theorem move_bit_eq (a : BitVec 32) (k : Nat) (hk : k < 32) :
    (moveBitsToFront32 a).getLsbD k =
      if k < 23 then a.getLsbD k
      else if k = 23 then a.getLsbD 31
      else a.getLsbD (k - 1) := by
  dsimp [moveBitsToFront32]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h23 : k < 23
  · rw [if_pos h23, m23_lo k h23, ms_ne23 k (by omega) hk]
    by_cases h1 : k < 1
    · have hk0 : k = 0 := by omega
      simp only [hk0, Nat.zero_lt_one, decide_true, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.or_false, Bool.and_true]
    · rw [m8_lo (k - 1) (by omega)]
      simp only [hk, h1, decide_true, decide_false, Bool.not_false, Bool.and_false, Bool.and_true,
        Bool.or_false]
  · by_cases heq23 : k = 23
    · subst heq23
      rw [if_neg h23, if_pos rfl, m23_hi 23 (by omega) (by decide), m8_lo 22 (by omega), ms_eq23]
      simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · have hge1 : ¬ k < 1 := by omega
      rw [if_neg h23, if_neg heq23, m23_hi k (by omega) hk,
        m8_mid (k - 1) (by omega) (by omega), ms_ne23 k heq23 hk]
      simp only [hk, hge1, decide_true, decide_false, Bool.not_false, Bool.true_and,
        Bool.and_false, Bool.false_or, Bool.or_false, Bool.and_true]

set_option linter.deprecated false in
private theorem undo_bit_eq (a : BitVec 32) (k : Nat) (hk : k < 32) :
    (undoMoveBitsToFront32 a).getLsbD k =
      if k < 23 then a.getLsbD k
      else if k = 31 then a.getLsbD 23
      else a.getLsbD (k + 1) := by
  dsimp [undoMoveBitsToFront32]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h23 : k < 23
  · rw [if_pos h23, m23_lo k h23, m8_lo k h23]
    by_cases h8 : k < 8
    · simp only [h8, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false,
        Bool.and_true]
    · rw [ms_ne23 (k - 8) (by omega) (by omega)]
      simp only [hk, h8, decide_true, decide_false, Bool.not_false, Bool.and_false,
        Bool.or_false, Bool.and_true]
  · by_cases heq31 : k = 31
    · subst heq31
      rw [if_neg h23, if_pos rfl, m23_hi 31 (by omega) (by decide), m8_top, ms_eq23]
      simp only [Bool.and_false, Bool.false_or, Bool.and_true]
      rfl
    · have hmid : 23 ≤ k ∧ k ≤ 30 := by omega
      have hge8 : ¬ k < 8 := by omega
      have hcomm : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [if_neg h23, if_neg heq31, m23_hi k hmid.1 hk, m8_mid k hmid.1 hmid.2,
        ms_ne23 (k - 8) (by omega) (by omega), hcomm]
      simp only [hk, hge8, decide_true, decide_false, Bool.not_false, Bool.and_false,
        Bool.false_or, Bool.or_false, Bool.and_true]

set_option linter.deprecated false in
theorem undo_move_left_inverse (a : BitVec 32) :
    undoMoveBitsToFront32 (moveBitsToFront32 a) = a := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [undo_bit_eq _ i hi]
  by_cases h23 : i < 23
  · rw [if_pos h23, move_bit_eq a i hi, if_pos h23]
  · by_cases h31 : i = 31
    · subst h31
      rw [if_neg h23, if_pos rfl, move_bit_eq a 23 (by decide)]
      simp only [show ¬ (23 < 23) by omega, ↓reduceIte]
    · have h1 : ¬ i + 1 < 23 := by omega
      have h2 : ¬ i + 1 = 23 := by omega
      rw [if_neg h23, if_neg h31, move_bit_eq a (i + 1) (by omega), if_neg h1, if_neg h2]
      simp only [Nat.add_sub_cancel]

set_option linter.deprecated false in
theorem move_undo_right_inverse (a : BitVec 32) :
    moveBitsToFront32 (undoMoveBitsToFront32 a) = a := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem]
  rw [move_bit_eq _ i hi]
  by_cases h23 : i < 23
  · rw [if_pos h23, undo_bit_eq a i hi, if_pos h23]
  · by_cases heq23 : i = 23
    · subst heq23
      rw [if_neg h23, if_pos rfl, undo_bit_eq a 31 (by decide)]
      simp only [show ¬ (31 < 23) by omega, ↓reduceIte]
    · have h1 : ¬ i - 1 < 23 := by omega
      have h2 : ¬ i - 1 = 31 := by omega
      have h3 : i - 1 + 1 = i := by omega
      rw [if_neg h23, if_neg heq23, undo_bit_eq a (i - 1) (by omega), if_neg h1, if_neg h2, h3]

-- Field packing/unpacking lemmas for `(23, 9)` 32-bit float and `(52, 12)` 64-bit double predictors.
private theorem split_reassemble32 (x : BitVec 32) :
    (x &&& 0x007fffff#32) ||| (((x >>> 23) &&& 0x1ff#32) <<< 23) = x := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h23 : i < 23
  · rw [m23_lo i h23]
    simp only [h23, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.and_true]
  · have hadd : 23 + (i - 23) = i := by omega
    rw [m23_hi i (by omega) hi, m9_lo (i - 23) (by omega), hadd]
    simp only [hi, h23, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false,
      Bool.false_or, Bool.and_true]

private theorem pack32_and_lo (lo hi : BitVec 32) :
    ((lo &&& 0x007fffff#32) ||| ((hi &&& 0x1ff#32) <<< 23)) &&& 0x007fffff#32 =
      lo &&& 0x007fffff#32 := by
  ext i hi_lt
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h23 : i < 23
  · rw [m23_lo i h23]
    simp only [h23, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.and_true]
  · rw [m23_hi i (by omega) hi_lt]
    simp only [Bool.and_false]

private theorem pack32_ushift (lo hi : BitVec 32) :
    (((lo &&& 0x007fffff#32) ||| ((hi &&& 0x1ff#32) <<< 23)) >>> 23) &&& 0x1ff#32 =
      hi &&& 0x1ff#32 := by
  ext i hi_lt
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h9 : i < 9
  · have hlt32 : 23 + i < 32 := by omega
    have hge23 : ¬ 23 + i < 23 := by omega
    have hsub : 23 + i - 23 = i := by omega
    rw [m23_hi (23 + i) (by omega) hlt32, hsub, m9_lo i h9]
    simp only [hlt32, hge23, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.and_false, Bool.false_or, Bool.and_true]
  · rw [m9_hi i (by omega) hi_lt]
    simp only [Bool.and_false]

private theorem mod_pow23 (x : BitVec 32) : (x &&& 0x007fffff#32).toNat = x.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_and]
  have hm : (0x007fffff#32).toNat = 2 ^ 23 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem mod_pow9 (x : BitVec 32) : (x &&& 0x1ff#32).toNat = x.toNat % 2 ^ 9 := by
  rw [BitVec.toNat_and]
  have hm : (0x1ff#32).toNat = 2 ^ 9 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem and_pow_toNat {w k : Nat} (hk : k ≤ w) (x : BitVec w) :
    (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one)
      (Nat.pow_le_pow_right (by omega) hk)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

private theorem add_congr_pow {w k : Nat} (hk : k ≤ w) (x y z : BitVec w)
    (h : x &&& BitVec.ofNat w (2 ^ k - 1) = z &&& BitVec.ofNat w (2 ^ k - 1)) :
    (x + y) &&& BitVec.ofNat w (2 ^ k - 1) = (z + y) &&& BitVec.ofNat w (2 ^ k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_pow_toNat hk, and_pow_toNat hk, BitVec.toNat_add, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk),
    Nat.add_mod x.toNat y.toNat (2 ^ k), Nat.add_mod z.toNat y.toNat (2 ^ k)]
  have hm := congrArg BitVec.toNat h
  rw [and_pow_toNat hk, and_pow_toNat hk] at hm
  rw [hm]

private theorem sub_congr_pow {w k : Nat} (hk : k ≤ w) (x y z : BitVec w)
    (h : x &&& BitVec.ofNat w (2 ^ k - 1) = z &&& BitVec.ofNat w (2 ^ k - 1)) :
    (x - y) &&& BitVec.ofNat w (2 ^ k - 1) = (z - y) &&& BitVec.ofNat w (2 ^ k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_pow_toNat hk, and_pow_toNat hk, BitVec.toNat_sub, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk),
    Nat.add_mod (2 ^ w - y.toNat) x.toNat (2 ^ k), Nat.add_mod (2 ^ w - y.toNat) z.toNat (2 ^ k)]
  have hm := congrArg BitVec.toNat h
  rw [and_pow_toNat hk, and_pow_toNat hk] at hm
  rw [hm]

theorem add32_sub32_left_inverse (a b : BitVec 32) :
    add32BitFlt (sub32BitFlt a b) b = a := by
  have hlo : (add32BitFlt (sub32BitFlt a b) b) &&& 0x007fffff#32 = a &&& 0x007fffff#32 := by
    have hm23 : (0x007fffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 23 - 1) := by decide
    have hsub_lo : (sub32BitFlt a b &&& 0x007fffff#32) = ((a - b) &&& 0x007fffff#32) := by
      dsimp [sub32BitFlt]; rw [pack32_and_lo]
    dsimp [add32BitFlt]
    rw [pack32_and_lo, hm23]
    rw [hm23] at hsub_lo
    rw [add_congr_pow (k := 23) (by omega) _ b _ hsub_lo, BitVec.sub_add_cancel]
  have hhi : (((add32BitFlt (sub32BitFlt a b) b) >>> 23) &&& 0x1ff#32) = (a >>> 23) &&& 0x1ff#32 := by
    have hm9 : (0x1ff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 9 - 1) := by decide
    have hsub_u : (((sub32BitFlt a b) >>> 23) &&& 0x1ff#32) =
        (((a >>> 23) &&& 0x1ff#32) - ((b >>> 23) &&& 0x1ff#32)) &&& 0x1ff#32 := by
      dsimp [sub32BitFlt]; rw [pack32_ushift]
    have hsub_idem : ((((a >>> 23) &&& 0x1ff#32) - ((b >>> 23) &&& 0x1ff#32)) &&& 0x1ff#32) &&&
        BitVec.ofNat 32 (2 ^ 9 - 1) =
        (((a >>> 23) &&& 0x1ff#32) - ((b >>> 23) &&& 0x1ff#32)) &&& BitVec.ofNat 32 (2 ^ 9 - 1) := by
      rw [← hm9, BitVec.and_assoc, BitVec.and_self]
    dsimp [add32BitFlt]
    rw [pack32_ushift, hsub_u, hm9, add_congr_pow (k := 9) (by omega) _ _ _ hsub_idem,
      BitVec.sub_add_cancel, ← hm9, BitVec.and_assoc, BitVec.and_self]
  rw [← split_reassemble32 (add32BitFlt (sub32BitFlt a b) b), hlo, hhi, split_reassemble32]

theorem sub32_add32_right_inverse (a b : BitVec 32) :
    sub32BitFlt (add32BitFlt a b) b = a := by
  have hlo : (sub32BitFlt (add32BitFlt a b) b) &&& 0x007fffff#32 = a &&& 0x007fffff#32 := by
    have hm23 : (0x007fffff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 23 - 1) := by decide
    have hadd_lo : (add32BitFlt a b &&& 0x007fffff#32) = ((a + b) &&& 0x007fffff#32) := by
      dsimp [add32BitFlt]; rw [pack32_and_lo]
    dsimp [sub32BitFlt]
    rw [pack32_and_lo, hm23]
    rw [hm23] at hadd_lo
    rw [sub_congr_pow (k := 23) (by omega) _ b _ hadd_lo, BitVec.add_sub_cancel]
  have hhi : (((sub32BitFlt (add32BitFlt a b) b) >>> 23) &&& 0x1ff#32) = (a >>> 23) &&& 0x1ff#32 := by
    have hm9 : (0x1ff#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 9 - 1) := by decide
    have hadd_u : (((add32BitFlt a b) >>> 23) &&& 0x1ff#32) =
        (((a >>> 23) &&& 0x1ff#32) + ((b >>> 23) &&& 0x1ff#32)) &&& 0x1ff#32 := by
      dsimp [add32BitFlt]; rw [pack32_ushift]
    have hadd_idem : ((((a >>> 23) &&& 0x1ff#32) + ((b >>> 23) &&& 0x1ff#32)) &&& 0x1ff#32) &&&
        BitVec.ofNat 32 (2 ^ 9 - 1) =
        (((a >>> 23) &&& 0x1ff#32) + ((b >>> 23) &&& 0x1ff#32)) &&& BitVec.ofNat 32 (2 ^ 9 - 1) := by
      rw [← hm9, BitVec.and_assoc, BitVec.and_self]
    dsimp [sub32BitFlt]
    rw [pack32_ushift, hadd_u, hm9, sub_congr_pow (k := 9) (by omega) _ _ _ hadd_idem,
      BitVec.add_sub_cancel, ← hm9, BitVec.and_assoc, BitVec.and_self]
  rw [← split_reassemble32 (sub32BitFlt (add32BitFlt a b) b), hlo, hhi, split_reassemble32]

private theorem split_reassemble64 (x : BitVec 64) :
    (x &&& 0x000fffffffffffff#64) ||| (((x >>> 52) &&& 0xfff#64) <<< 52) = x := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h52 : i < 52
  · rw [m52_lo i h52]
    simp only [h52, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.and_true]
  · have hadd : 52 + (i - 52) = i := by omega
    rw [m52_hi i (by omega) hi, m12_lo (i - 52) (by omega), hadd]
    simp only [hi, h52, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false,
      Bool.false_or, Bool.and_true]

private theorem pack64_and_lo (lo hi : BitVec 64) :
    ((lo &&& 0x000fffffffffffff#64) ||| ((hi &&& 0xfff#64) <<< 52)) &&& 0x000fffffffffffff#64 =
      lo &&& 0x000fffffffffffff#64 := by
  ext i hi_lt
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h52 : i < 52
  · rw [m52_lo i h52]
    simp only [h52, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.and_true]
  · rw [m52_hi i (by omega) hi_lt]
    simp only [Bool.and_false]

private theorem pack64_ushift (lo hi : BitVec 64) :
    (((lo &&& 0x000fffffffffffff#64) ||| ((hi &&& 0xfff#64) <<< 52)) >>> 52) &&& 0xfff#64 =
      hi &&& 0xfff#64 := by
  ext i hi_lt
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h12 : i < 12
  · have hlt64 : 52 + i < 64 := by omega
    have hge52 : ¬ 52 + i < 52 := by omega
    have hsub : 52 + i - 52 = i := by omega
    rw [m52_hi (52 + i) (by omega) hlt64, hsub, m12_lo i h12]
    simp only [hlt64, hge52, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.and_false, Bool.false_or, Bool.and_true]
  · rw [m12_hi i (by omega) hi_lt]
    simp only [Bool.and_false]

theorem add64_sub64_left_inverse (a b : BitVec 64) :
    add64BitDbl (sub64BitDbl a b) b = a := by
  have hlo : (add64BitDbl (sub64BitDbl a b) b) &&& 0x000fffffffffffff#64 = a &&& 0x000fffffffffffff#64 := by
    have hm52 : (0x000fffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 52 - 1) := by decide
    have hs_lo : (sub64BitDbl a b &&& 0x000fffffffffffff#64) =
        ((a &&& 0x000fffffffffffff#64) - (b &&& 0x000fffffffffffff#64)) &&& 0x000fffffffffffff#64 := by
      dsimp [sub64BitDbl]; rw [pack64_and_lo]
    have hsub_idem : (((a &&& 0x000fffffffffffff#64) - (b &&& 0x000fffffffffffff#64)) &&& 0x000fffffffffffff#64) &&&
        BitVec.ofNat 64 (2 ^ 52 - 1) =
        ((a &&& 0x000fffffffffffff#64) - (b &&& 0x000fffffffffffff#64)) &&& BitVec.ofNat 64 (2 ^ 52 - 1) := by
      rw [← hm52, BitVec.and_assoc, BitVec.and_self]
    have hb_idem : (b &&& 0x000fffffffffffff#64) &&& BitVec.ofNat 64 (2 ^ 52 - 1) =
        b &&& BitVec.ofNat 64 (2 ^ 52 - 1) := by
      rw [← hm52, BitVec.and_assoc, BitVec.and_self]
    -- Wait: add64BitDbl adds `lo &&& mask52` and `b &&& mask52`! Notice `(x + (b &&& m)) &&& m = (x + b) &&& m` too, or simpler: add `(b &&& mask52)` directly.
    dsimp [add64BitDbl]
    rw [pack64_and_lo, hs_lo, hm52, add_congr_pow (k := 52) (by omega) _ _ _ hsub_idem,
      BitVec.sub_add_cancel, ← hm52, BitVec.and_assoc, BitVec.and_self]
  have hhi : (((add64BitDbl (sub64BitDbl a b) b) >>> 52) &&& 0xfff#64) = (a >>> 52) &&& 0xfff#64 := by
    have hm12 : (0xfff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := by decide
    have hs_u : (((sub64BitDbl a b) >>> 52) &&& 0xfff#64) =
        (((a >>> 52) &&& 0xfff#64) - ((b >>> 52) &&& 0xfff#64)) &&& 0xfff#64 := by
      dsimp [sub64BitDbl]; rw [pack64_ushift]
    have hs_idem : ((((a >>> 52) &&& 0xfff#64) - ((b >>> 52) &&& 0xfff#64)) &&& 0xfff#64) &&&
        BitVec.ofNat 64 (2 ^ 12 - 1) =
        (((a >>> 52) &&& 0xfff#64) - ((b >>> 52) &&& 0xfff#64)) &&& BitVec.ofNat 64 (2 ^ 12 - 1) := by
      rw [← hm12, BitVec.and_assoc, BitVec.and_self]
    dsimp [add64BitDbl]
    rw [pack64_ushift, hs_u, hm12, add_congr_pow (k := 12) (by omega) _ _ _ hs_idem,
      BitVec.sub_add_cancel, ← hm12, BitVec.and_assoc, BitVec.and_self]
  rw [← split_reassemble64 (add64BitDbl (sub64BitDbl a b) b), hlo, hhi, split_reassemble64]

theorem sub64_add64_right_inverse (a b : BitVec 64) :
    sub64BitDbl (add64BitDbl a b) b = a := by
  have hlo : (sub64BitDbl (add64BitDbl a b) b) &&& 0x000fffffffffffff#64 = a &&& 0x000fffffffffffff#64 := by
    have hm52 : (0x000fffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 52 - 1) := by decide
    have ha_lo : (add64BitDbl a b &&& 0x000fffffffffffff#64) =
        ((a &&& 0x000fffffffffffff#64) + (b &&& 0x000fffffffffffff#64)) &&& 0x000fffffffffffff#64 := by
      dsimp [add64BitDbl]; rw [pack64_and_lo]
    have ha_idem : (((a &&& 0x000fffffffffffff#64) + (b &&& 0x000fffffffffffff#64)) &&& 0x000fffffffffffff#64) &&&
        BitVec.ofNat 64 (2 ^ 52 - 1) =
        ((a &&& 0x000fffffffffffff#64) + (b &&& 0x000fffffffffffff#64)) &&& BitVec.ofNat 64 (2 ^ 52 - 1) := by
      rw [← hm52, BitVec.and_assoc, BitVec.and_self]
    dsimp [sub64BitDbl]
    rw [pack64_and_lo, ha_lo, hm52, sub_congr_pow (k := 52) (by omega) _ _ _ ha_idem,
      BitVec.add_sub_cancel, ← hm52, BitVec.and_assoc, BitVec.and_self]
  have hhi : (((sub64BitDbl (add64BitDbl a b) b) >>> 52) &&& 0xfff#64) = (a >>> 52) &&& 0xfff#64 := by
    have hm12 : (0xfff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := by decide
    have ha_u : (((add64BitDbl a b) >>> 52) &&& 0xfff#64) =
        (((a >>> 52) &&& 0xfff#64) + ((b >>> 52) &&& 0xfff#64)) &&& 0xfff#64 := by
      dsimp [add64BitDbl]; rw [pack64_ushift]
    have ha_idem : ((((a >>> 52) &&& 0xfff#64) + ((b >>> 52) &&& 0xfff#64)) &&& 0xfff#64) &&&
        BitVec.ofNat 64 (2 ^ 12 - 1) =
        (((a >>> 52) &&& 0xfff#64) + ((b >>> 52) &&& 0xfff#64)) &&& BitVec.ofNat 64 (2 ^ 12 - 1) := by
      rw [← hm12, BitVec.and_assoc, BitVec.and_self]
    dsimp [sub64BitDbl]
    rw [pack64_ushift, ha_u, hm12, sub_congr_pow (k := 12) (by omega) _ _ _ ha_idem,
      BitVec.add_sub_cancel, ← hm12, BitVec.and_assoc, BitVec.and_self]
  rw [← split_reassemble64 (sub64BitDbl (add64BitDbl a b) b), hlo, hhi, split_reassemble64]

end LercProofs.FplBijection
