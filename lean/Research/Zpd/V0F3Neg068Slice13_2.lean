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

/-- Declaration `factor_check_13_8` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_13_8 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 13 8 k)
      (wnorm 13) (wnorm 8) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Declaration `factor_check_13_9` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_13_9 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 13 9 k)
      (wnorm 13) (wnorm 9) (wnorm k) = true :=
  of_decide_eq_true rfl

/-- Declaration `factor_check_13_10` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_13_10 : ∀ (k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 13 10 k)
      (wnorm 13) (wnorm 10) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.Sparse
