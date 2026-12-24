import Research.Zpd.NonunitalPapers

/-!
# Paper wrapper: `zpd-nonunital-matrix.tex`

Paper-facing declarations for "Nonunital Matrix Algebras and Ideal Closure
in Zero Product Determined Algebras".
`NonunitalPapers` proves `prop:tensor`, `cor:217(a)`, `thm:gt38`,
`lem:rank`, `thm:counterexample` and `cor:balanced-not-zpd`.
`thm:rank-criterion`, `cor:failure-certificate`, `cor:dimension`,
`cor:tensor-rank` and `cor:ideal-closure` remain open in Lean; see
`results/formalization-status.md`.
-/

open scoped TensorProduct

namespace Zpd
namespace PaperNonunitalMatrix

/-- Proposition `prop:tensor`: tensor-kernel criterion for zpd. -/
theorem paper_prop_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (mulMap (K := K) (A := A)) =
        Z2Algebra (K := K) (A := A) := by
  rw [← tensorMul_mulBilin_eq_mulMap]
  exact ZpdPapers.prop_tensor

/-- Corollary `cor:217(a)`: `M_n(B)` is zpd for `n ≥ 2` and every unital
`K`-algebra `B`. -/
theorem paper_cor_217_a {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (n : ℕ) (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) B) :=
  ZpdPapers.cor_217_a (K := K) (B := B) n hn

/-- Theorem `thm:gt38` (Gardella--Thiel): every matrix algebra `M_n(A)` is
zero-product balanced. -/
theorem paper_thm_gt38 {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (n : ℕ) (hn : 2 ≤ n) :
    IsZeroProductBalanced (K := K)
      (A := Matrix (Fin n) (Fin n) A) :=
  ZpdPapers.thm_gt38 (K := K) (A := A) (n := n) hn

/-- Lemma `lem:rank`: an element of `K₀` of rank at most `d-1` is strictly
upper triangular (and has zero `(1,1)` entry). -/
theorem paper_lem_rank {K : Type*} [Field K] (d : ℕ)
    {T : Matrix (Fin d) (Fin d) K}
    (hT : T ∈ ZpdPapers.K0Submodule K d) (hr : T.rank ≤ d - 1) :
    T ∈ ZpdPapers.strictUpperSubmodule K d :=
  ZpdPapers.lemma_rank K d hT hr

/-- Theorem `thm:counterexample`: for every field `K` and `n ≥ 2`, the
explicit algebra `A` has `M_n(A)` not zpd. -/
theorem paper_thm_counterexample (K : Type*) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsZPDAlgebra (K := K)
      (A := Matrix (Fin n) (Fin n) (ZpdPapers.CounterAlgebra K (n + 1))) :=
  ZpdPapers.thm_counterexample K n hn

/-- Corollary `cor:balanced-not-zpd`: the matrix algebra of the counterexample
is zero-product balanced and not zpd. -/
theorem paper_cor_balanced_not_zpd (K : Type*) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    IsZeroProductBalanced (K := K)
        (A := Matrix (Fin n) (Fin n) (ZpdPapers.CounterAlgebra K (n + 1))) ∧
      ¬ IsZPDAlgebra (K := K)
        (A := Matrix (Fin n) (Fin n) (ZpdPapers.CounterAlgebra K (n + 1))) :=
  ZpdPapers.cor_balanced_not_zpd K n hn

end PaperNonunitalMatrix
end Zpd
