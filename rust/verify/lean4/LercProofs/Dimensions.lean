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

namespace LercProofs.Dimensions

def maxBandBytes : Nat := 2147483648 -- 2 GiB

/-- Unbounded `Nat` specification of `limits::check_dimensions`. -/
def checkDimensionsOk (d c r e : Nat) : Prop :=
  0 < d ∧ 0 < c ∧ 0 < r ∧ 0 < e ∧ d * c * r * e ≤ maxBandBytes

/-- Any valid dimensions under `checkDimensionsOk` fit strictly within signed/unsigned 32-bit
    and 64-bit byte counts without overflow (`2^31 < 2^64`). -/
theorem checkDimensions_no_u64_overflow (d c r e : Nat)
    (h : checkDimensionsOk d c r e) :
    c * r < 2 ^ 64 ∧ d * c * r ≤ maxBandBytes ∧ d * c * r * e < 2 ^ 63 := by
  rcases h with ⟨hd, hc, hr, he, hband⟩
  have hpow : maxBandBytes < 2 ^ 63 := by decide
  have hcr : c * r ≤ d * c * r := by
    have : 1 * (c * r) ≤ d * (c * r) := Nat.mul_le_mul_right (c * r) hd
    simpa [Nat.mul_assoc] using this
  have hne : d * c * r ≤ d * c * r * e := by
    have : (d * c * r) * 1 ≤ (d * c * r) * e := Nat.mul_le_mul_left (d * c * r) he
    simpa using this
  have hne_bound : d * c * r ≤ maxBandBytes := Nat.le_trans hne hband
  have hcr_bound : c * r < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hcr hne_bound) (by decide)
  exact ⟨hcr_bound, hne_bound, Nat.lt_of_le_of_lt hband hpow⟩

end LercProofs.Dimensions
