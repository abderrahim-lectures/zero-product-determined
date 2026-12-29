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

/-- Row factors with first two normalized indices 5 and 8. -/
lemma factor_check_5_8 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 8 k)
      (wnorm 5) (wnorm 8) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 5 and 9. -/
lemma factor_check_5_9 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 9 k)
      (wnorm 5) (wnorm 9) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 5 and 10. -/
lemma factor_check_5_10 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 10 k)
      (wnorm 5) (wnorm 10) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
