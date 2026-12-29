import Research.Zpd.V0F3Neg023SparseData


open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.V0Dim
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023

local notation "F3" => ZMod 3

/-- Row factors with first two normalized indices 11 and 4. -/
lemma factor_check_11_4 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 11 4 k)
      (wnorm 11) (wnorm 4) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 11 and 5. -/
lemma factor_check_11_5 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 11 5 k)
      (wnorm 11) (wnorm 5) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 11 and 6. -/
lemma factor_check_11_6 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 11 6 k)
      (wnorm 11) (wnorm 6) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 11 and 7. -/
lemma factor_check_11_7 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 11 7 k)
      (wnorm 11) (wnorm 7) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023
