import Research.Zpd.V0F4Transversal

/-!
# Exact residual status input for `thm:v0-f4`

This module does not prove `thm:v0-f4`.  It records that, after the completed
transversal work, only a semantically correct status function and its filtered
length 230 remain.  Both are explicit hypotheses, never assumptions.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- The completed keyed transversal reduces the corrected theorem to exactly
semantic status correctness on its 691 points and filter length 230. -/
theorem statement_v0_f4_fixed_of_v0f4Reps_status
    (status : V0Space GF4c → Bool)
    (hstatus : ∀ x ∈ v0f4Reps,
      status (v0OfX x) = true ↔ NegativeV0 (v0OfX x))
    (hnegative : ((v0f4Reps.map v0OfX).filter status).length = 230) :
    Statement_v0_f4_fixed := by
  exact statement_v0_f4_fixed_of_keyedOrbitStatus v0f4Reps status
    v0f4Reps_codeKey_nodup v0f4Reps_length hstatus hnegative

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.statement_v0_f4_fixed_of_v0f4Reps_status
