import Research.Zpd.V0F3Neg073SparseData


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

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

local notation "F3" => ZMod 3

/-- Row factors with first two normalized indices 12 and 11. -/
lemma factor_check_12_11 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 12 11 k)
      (wnorm 12) (wnorm 11) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 12 and 12. -/
lemma factor_check_12_12 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 12 12 k)
      (wnorm 12) (wnorm 12) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 12 and 13. -/
lemma factor_check_12_13 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 12 13 k)
      (wnorm 12) (wnorm 13) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
