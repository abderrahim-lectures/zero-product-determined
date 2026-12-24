import Research.Zpd.NonunitalPapers

/-!
# Paper wrapper: `zpd-minimal-nonunital.tex`

Paper-facing declarations for "Minimal Nonunital Matrix Counterexamples and
the `R_n`-Filtration in Zero Product Determined Algebras".
`NonunitalPapers` supplies the definitions `Rn`, `n0`, `gen` and the proofs of
`prop:tensor` and `lem:rank-recall`.  The remaining structure and minimal
dimension theorems are recorded as open in `results/formalization-status.md`.
-/

open scoped TensorProduct

namespace Zpd
namespace PaperMinimalNonunital

/-- Proposition `prop:tensor`: tensor-kernel criterion for zpd. -/
theorem paper_prop_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (mulMap (K := K) (A := A)) =
        Z2Algebra (K := K) (A := A) := by
  rw [← tensorMul_mulBilin_eq_mulMap]
  exact ZpdPapers.prop_tensor

/-- Lemma `lem:rank-recall`: an element of `K₀` of rank at most `r-1` is
strictly upper triangular. -/
theorem paper_lem_rank_recall (K : Type*) [Field K] (r : ℕ)
    {T : Matrix (Fin r) (Fin r) K}
    (hT : T ∈ ZpdPapers.K0Submodule K r) (hr : T.rank ≤ r - 1) :
    T ∈ ZpdPapers.strictUpperSubmodule K r :=
  ZpdPapers.lemma_rank_recall K r hT hr

end PaperMinimalNonunital
end Zpd
