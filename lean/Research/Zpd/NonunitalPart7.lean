import Research.Zpd.NonunitalPart6

open scoped TensorProduct
open LinearMap BigOperators
open Zpd
open ZpdPapers

set_option linter.unusedSectionVars false

namespace ZpdPapers

/-- Proposition `prop:tensor` (both papers): the tensor-kernel characterization of zpd. -/
theorem prop_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) =
        Z2Algebra (K := K) (A := A) :=
  isZPD_iff_ker_eq _

/-- Lemma `lem:rank-recall` of the second paper (same as `lem:rank` of the first). -/
theorem lemma_rank_recall (K : Type*) [Field K] (r : ℕ)
    {T : Matrix (Fin r) (Fin r) K}
    (hT : T ∈ K0Submodule K r) (hr : T.rank ≤ r - 1) :
    T ∈ strictUpperSubmodule K r :=
  lemma_rank K r hT hr

end ZpdPapers
