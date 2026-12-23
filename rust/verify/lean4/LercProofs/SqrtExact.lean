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

namespace LercProofs.SqrtExact

private theorem le_sqrt_of_sq_le {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n :=
  Classical.byContradiction fun hlt =>
    have hgt : Nat.sqrt n < a := Nat.lt_of_not_ge hlt
    have hlt_sq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have hns : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le hns hlt_sq) h

private theorem sqrt_lt_of_lt_sq {a n : Nat} (h : n < a * a) : Nat.sqrt n < a :=
  Classical.byContradiction fun hge =>
    have hle : a ≤ Nat.sqrt n := Nat.ge_of_not_lt hge
    have hsq : a * a ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hle hle
    Nat.not_le_of_gt h (Nat.le_trans hsq (Nat.sqrt_le n))

/-- `S = sig * 2^54` is even (multiple of 2). -/
theorem radicand_even (sig : Nat) : (sig * 2 ^ 54) % 2 = 0 := by
  have h : 2 ^ 54 = 2 * 2 ^ 53 := by decide
  rw [h, ← Nat.mul_assoc]
  omega

/-- An odd integer square can never equal `sig * 2^54`, so exact halfway `m + 1/2` is impossible. -/
theorem no_exact_halfway (sig m : Nat) : (2 * m + 1) * (2 * m + 1) ≠ sig * 2 ^ 54 := by
  have heven := radicand_even sig
  have hodd : ((2 * m + 1) * (2 * m + 1)) % 2 = 1 := by
    rw [Nat.mul_mod]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1]
  intro heq
  omega

/-- Bounds on `q = Nat.sqrt (sig * 2^54)` over normalized inputs `2^52 ≤ sig < 2^54`. -/
theorem sqrt_bounds (sig : Nat) (hlo : 2 ^ 52 ≤ sig) (hhi : sig < 2 ^ 54) :
    2 ^ 53 ≤ Nat.sqrt (sig * 2 ^ 54) ∧ Nat.sqrt (sig * 2 ^ 54) < 2 ^ 54 := by
  have h1 : 2 ^ 53 * 2 ^ 53 ≤ sig * 2 ^ 54 := by
    have heq : 2 ^ 53 * 2 ^ 53 = 2 ^ 52 * 2 ^ 54 := by decide
    rw [heq]
    exact Nat.mul_le_mul_right (2 ^ 54) hlo
  have h2 : sig * 2 ^ 54 < 2 ^ 54 * 2 ^ 54 :=
    Nat.mul_lt_mul_of_pos_right hhi (by decide)
  exact ⟨le_sqrt_of_sq_le h1, sqrt_lt_of_lt_sq h2⟩

/-- Strict 0.5-ULP optimality bracket: `mant = q / 2 + q % 2` satisfies
    `(2 * mant - 1)^2 < sig * 2^54 < (2 * mant + 1)^2`. -/
theorem round_nearest_strict_half_ulp (sig : Nat) (hpos : 0 < sig) :
    let q := Nat.sqrt (sig * 2 ^ 54)
    let mant := q / 2 + q % 2
    1 ≤ 2 * mant ∧
    (2 * mant - 1) * (2 * mant - 1) < sig * 2 ^ 54 ∧
    sig * 2 ^ 54 < (2 * mant + 1) * (2 * mant + 1) := by
  intro q mant
  have hq_pos : 1 ≤ q := by
    apply le_sqrt_of_sq_le
    have hge : 1 ≤ sig * 2 ^ 54 := Nat.mul_pos hpos (by decide)
    simpa using hge
  have hm_ge : 1 ≤ mant := by dsimp [mant]; omega
  have hle : q * q ≤ sig * 2 ^ 54 := Nat.sqrt_le (sig * 2 ^ 54)
  have hlt : sig * 2 ^ 54 < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (sig * 2 ^ 54)
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hmod with hev | hodd
  · have h2m : 2 * mant = q := by dsimp [mant]; omega
    rw [h2m]
    refine ⟨by omega, ?_, hlt⟩
    have hpred : (q - 1) * (q - 1) < q * q :=
      Nat.mul_self_lt_mul_self (by omega)
    exact Nat.lt_of_lt_of_le hpred hle
  · have h2m : 2 * mant = q + 1 := by dsimp [mant]; omega
    rw [h2m]
    refine ⟨by omega, ?_, ?_⟩
    · have hneq : q * q ≠ sig * 2 ^ 54 := by
        have hqeq : q = 2 * (q / 2) + 1 := by omega
        rw [hqeq]
        exact no_exact_halfway sig (q / 2)
      have hsub : q + 1 - 1 = q := by omega
      rw [hsub]
      exact Nat.lt_of_le_of_ne hle hneq
    · have hstep : (q + 1) * (q + 1) < (q + 2) * (q + 2) := Nat.mul_self_lt_mul_self (by omega)
      exact Nat.lt_trans hlt hstep

/-- No exponent carry can occur: for `sig ≤ 2^54 - 2`, `mant < 2^53`. -/
theorem mant_no_exponent_carry (sig : Nat) (hhi : sig ≤ 2 ^ 54 - 2) :
    let q := Nat.sqrt (sig * 2 ^ 54)
    q / 2 + q % 2 < 2 ^ 53 := by
  intro q
  have hS_lt : sig * 2 ^ 54 < (2 ^ 54 - 1) * (2 ^ 54 - 1) := by
    have hmul : sig * 2 ^ 54 ≤ (2 ^ 54 - 2) * 2 ^ 54 := Nat.mul_le_mul_right (2 ^ 54) hhi
    have hgap : (2 ^ 54 - 2) * 2 ^ 54 < (2 ^ 54 - 1) * (2 ^ 54 - 1) := by decide
    exact Nat.lt_of_le_of_lt hmul hgap
  have hq_lt : q < 2 ^ 54 - 1 := sqrt_lt_of_lt_sq hS_lt
  omega

end LercProofs.SqrtExact
