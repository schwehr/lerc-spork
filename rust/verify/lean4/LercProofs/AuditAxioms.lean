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

import LercProofs

-- Audit axioms for every public theorem across `LercProofs`.
-- Every theorem must rely only on Lean's standard core axioms
-- (`propext`, `Classical.choice`, `Quot.sound`) or none at all — zero `sorryAx`,
-- zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.

#print axioms LercProofs.SqrtExact.radicand_even
#print axioms LercProofs.SqrtExact.no_exact_halfway
#print axioms LercProofs.SqrtExact.sqrt_bounds
#print axioms LercProofs.SqrtExact.round_nearest_strict_half_ulp
#print axioms LercProofs.SqrtExact.mant_no_exponent_carry

#print axioms LercProofs.FloatBits.absBits64_nonneg
#print axioms LercProofs.FloatBits.absBits64_idempotent
#print axioms LercProofs.FloatBits.absBits64_lt_pow63
#print axioms LercProofs.FloatBits.fracMask_lt_pow52
#print axioms LercProofs.FloatBits.halfBit_lt_pow52

#print axioms LercProofs.FplBijection.undo_move_left_inverse
#print axioms LercProofs.FplBijection.move_undo_right_inverse
#print axioms LercProofs.FplBijection.add32_sub32_left_inverse
#print axioms LercProofs.FplBijection.sub32_add32_right_inverse
#print axioms LercProofs.FplBijection.add64_sub64_left_inverse
#print axioms LercProofs.FplBijection.sub64_add64_right_inverse

#print axioms LercProofs.Fletcher32.foldNat_mod_65535
#print axioms LercProofs.Fletcher32.foldNat_le_max
#print axioms LercProofs.Fletcher32.double_fold_le_65535
#print axioms LercProofs.Fletcher32.chunk_359_no_u32_overflow
#print axioms LercProofs.Fletcher32.chunk_360_overflows_u32
#print axioms LercProofs.Fletcher32.bug001_exact_witness

#print axioms LercProofs.Dimensions.checkDimensions_no_u64_overflow
