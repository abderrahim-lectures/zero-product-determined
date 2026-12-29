import Research.Zpd.V0F3Neg000SparseData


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

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert000

local notation "F3" => ZMod 3

/-- Row factors with first two normalized indices 5 and 0. -/
lemma factor_check_5_0 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 0 k)
      (wnorm 5) (wnorm 0) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 5 and 1. -/
lemma factor_check_5_1 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 1 k)
      (wnorm 5) (wnorm 1) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 5 and 2. -/
lemma factor_check_5_2 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 2 k)
      (wnorm 5) (wnorm 2) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Row factors with first two normalized indices 5 and 3. -/
lemma factor_check_5_3 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 3 k)
      (wnorm 5) (wnorm 3) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert000
