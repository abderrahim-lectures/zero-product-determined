import Research.Zpd.Dim7Kernels
import Research.Zpd.Dim7Opposite
import Research.Zpd.Dim7Invariants
import Research.Zpd.Dim7Paper

/-!
# Paper wrapper: `zpd-affine-rank-dim7.tex`

Partial formalization of "Affine Rank Avoidance in Seven-Dimensional
Algebras with `dim A^2 = 5`".  `Dim7Paper` supplies the affine-fibre
criterion, transpose duality and the 41-dimensional lower bound for `K_A`;
`Dim7Kernels` proves the kernel normal-form reductions for all 13 model
multiplication maps; `Dim7Invariants` constructs the 13 explicit models;
`Dim7Opposite` proves opposite/transpose duality for `m`.  The classification
theorems, upper bounds, exact `m(A)` values and independence statement remain
open in Lean and are recorded in `results/formalization-status.md`.
-/

namespace Zpd
namespace PaperAffineRankDim7

/-- Lemma `lem:affine-fibre` (general affine-fibre criterion). -/
theorem paper_lem_affine_fibre {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (X : Set V) (h0 : (0 : V) ∈ X) (π : V →ₗ[K] W) (b : W) :
    ({v : V | π v = b} ∩ X = ∅) ↔ b ≠ 0 ∧ b ∉ π '' X :=
  ZpdPaper.affine_fibre_criterion X h0 π b

/-- Transpose half of Lemma `lem:left-right`. -/
theorem paper_lem_left_right_transpose {K : Type*} [Field K]
    (𝒦 : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    ZpdPaper.m (ZpdPaper.transposeSub 𝒦) = ZpdPaper.m 𝒦 :=
  ZpdPaper.m_transpose 𝒦

/-- Lemma `lem:lower-A`: `V_{K_A}` has a 41-dimensional affine subspace
of matrices of rank at least three. -/
theorem paper_lem_lower_A {K : Type*} [Field K] :
    ∃ (v : Matrix (Fin 7) (Fin 7) K) (W : Submodule K (Matrix (Fin 7) (Fin 7) K)),
      W ≤ ZpdPaper.VK (ZpdPaper.KA (K := K)) ∧
        (∀ w ∈ W, ZpdPaper.RankAtLeast3 (v + w)) ∧
        Module.finrank K W = 41 :=
  ZpdPaper.lower_A

/-- Kernel normal-form reductions for the 13 explicit model multiplication
maps (the model-level part of Theorem `thm:kernels`). -/
theorem paper_thm_kernels_models {K : Type*} [Field K] :
    (LinearMap.ker (ZpdDim7.betaR2 (K := K)) = ZpdDim7.KA) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KB (LinearMap.ker ZpdDim7.betaR3a)) ∧
    (LinearMap.ker (ZpdDim7.betaR3b (K := K)) = ZpdDim7.KAp) ∧
    (LinearMap.ker (ZpdDim7.betaR3c (K := K)) = ZpdDim7.KApp) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC (LinearMap.ker ZpdDim7.betaR3d)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KB (LinearMap.ker ZpdDim7.betaR4)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KB (LinearMap.ker ZpdDim7.betaR4)) ∧
    (LinearMap.ker (ZpdDim7.betaR6 (K := K)) = ZpdDim7.KB) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC (LinearMap.ker ZpdDim7.betaN1)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC (LinearMap.ker ZpdDim7.betaN2)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC (LinearMap.ker ZpdDim7.betaN1)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC (LinearMap.ker ZpdDim7.betaN2)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC (LinearMap.ker ZpdDim7.betaN3)) :=
  ZpdDim7.thm_kernels_models

/-- The 13 explicit model algebra tables (from `Dim7Invariants`). -/
def modelClassCount : ℕ := 13

end PaperAffineRankDim7
end Zpd
