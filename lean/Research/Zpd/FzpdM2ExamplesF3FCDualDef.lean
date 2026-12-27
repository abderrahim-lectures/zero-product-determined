import Research.Zpd.FzpdM2ExamplesF3FCFastData

/-!
# Dual certificates for the fC example

This module defines the dual certificate data and evaluation maps.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FC
open Zpd.FzpdM2.ExamplesF3

/-- Check only the 28 dense dual test forms at one zero tuple. -/
def dualCheckRow (i : Fin 251) : Bool := allFin 28 fun j =>
  if j.val < i.val then decide (evalDTerms (fastPsiTerms ⟨j.val, by exact Nat.lt_of_lt_of_le j.isLt (by norm_num)⟩) (Zcodes i) = 0)
  else true

/-- Soundness of the 28-entry dual row check. -/
lemma evalDTerms_eq_zero_of_dualRow {j i : Fin 251} (hji : j < i)
    (hd : j.val < 28) (h : dualCheckRow i = true) :
    evalDTerms (fastPsiTerms j) (Zcodes i) = 0 := by
  have h0 := allFin_spec h ⟨j.val, hd⟩
  have hnat : j.val < i.val := hji
  rw [if_pos hnat] at h0
  exact of_decide_eq_true h0

end Zpd.FzpdM2.ExamplesF3.FC
