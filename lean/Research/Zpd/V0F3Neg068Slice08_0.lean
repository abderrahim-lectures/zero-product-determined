import Research.Zpd.V0F3Neg068SparseData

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

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.Sparse

/-- Declaration `factor_check_8_0` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_8_0 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 8 0 k)
      (wnorm 8) (wnorm 0) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Declaration `factor_check_8_1` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_8_1 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 8 1 k)
      (wnorm 8) (wnorm 1) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Declaration `factor_check_8_2` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_8_2 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 8 2 k)
      (wnorm 8) (wnorm 2) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Declaration `factor_check_8_3` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_8_3 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 8 3 k)
      (wnorm 8) (wnorm 3) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.Sparse
