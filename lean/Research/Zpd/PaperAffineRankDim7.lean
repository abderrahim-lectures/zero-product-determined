import Research.Zpd.Dim7Kernels
import Research.Zpd.Dim7Opposite
import Research.Zpd.Dim7Invariants
import Research.Zpd.Dim7Paper
import Research.Zpd.Dim7TypeC

/-!
# Paper wrapper: `zpd-affine-rank-dim7.tex`

Formalization of *Affine Rank Avoidance in Seven-Dimensional Algebras with
`dim A^2 = 5`*.

Proved here:
* `lem:affine-fibre` (`paper_lem_affine_fibre`);
* the transpose half of `lem:left-right` (`paper_lem_left_right_transpose`);
* `lem:sparse` in coordinate form (`paper_lem_sparse`);
* `lem:reciprocal` (`paper_lem_reciprocal`);
* the four lower bounds `lem:lower-A`, `lem:lower-Ap`, `lem:lower-B`,
  `lem:lower-C` (`paper_lem_lower_A`, `paper_lem_lower_Ap`,
  `paper_lem_lower_B`, `paper_lem_lower_C`);
* the exact values `thm:typeA`, `thm:typeB`, `thm:typeC`
  (`paper_thm_typeA`, `paper_thm_typeB`, `paper_thm_typeC`);
* the model-level kernel reductions of `thm:kernels`
  (`paper_thm_kernels_models`).

The general classification theorems `thm:nonnilpotent` and `thm:nilpotent`,
the general (non-model) statement of `thm:kernels`, `thm:main` and
`prop:independence` remain open in Lean; see `results/formalization-status.md`.
-/

namespace Zpd
namespace PaperAffineRankDim7

/-- Lemma `lem:affine-fibre` (general affine-fibre criterion). -/
theorem paper_lem_affine_fibre {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (X : Set V) (h0 : (0 : V) ∈ X) (π : V →ₗ[K] W) (b : W) :
    ({v : V | π v = b} ∩ X = ∅) ↔ b ≠ 0 ∧ b ∉ π '' X :=
  ZpdPaper.affine_fibre_criterion X h0 π b

/-- Transpose half of Lemma `lem:left-right` for the corrected invariant
`ZpdDim7Exact.mA` (whose affine subspaces are required to lie in `V_𝒦`). -/
theorem paper_lem_left_right_transpose {K : Type*} [Field K]
    (𝒦 : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    ZpdDim7Exact.mA (ZpdPaper.transposeSub 𝒦) = ZpdDim7Exact.mA 𝒦 :=
  ZpdDim7Exact.mA_transpose 𝒦

/-- Lemma `lem:sparse` in the coordinate-subspace form: an affine subspace
of the `K`-space of `7 × 7` matrices vanishing on a finite position set `Z`,
of codimension `c`, contains a matrix with at most `c` nonzero entries. -/
theorem paper_lem_sparse {K : Type*} [Field K]
    (Z : Finset (Fin 7 × Fin 7)) (v : Matrix (Fin 7) (Fin 7) K)
    (W : Submodule K (Matrix (Fin 7) (Fin 7) K))
    (hW : W ≤ ZpdDim7Exact.coordZero7 (K := K) Z)
    (hv : v ∈ ZpdDim7Exact.coordZero7 (K := K) Z) :
    ∃ w ∈ W, ZpdDim7Exact.supportCard (v + w) ≤
      49 - Z.card - Module.finrank K W :=
  ZpdDim7Exact.sparse_point_position hW hv

/-- Lemma `lem:reciprocal` for the allowed positions of `K_B`. -/
theorem paper_lem_reciprocal {K : Type*} [Field K]
    (r c : Fin 3 → Fin 7) (hr : Function.Injective r) (hc : Function.Injective c)
    (hdiag : ∀ t, ZpdDim7Exact.AllowedB (r t) (c t)) :
    ∃ a b : Fin 3, a ≠ b ∧
      ZpdDim7Exact.AllowedB (r a) (c b) ∧
      ZpdDim7Exact.AllowedB (r b) (c a) :=
  ZpdDim7Exact.reciprocal_lemma r c hr hc hdiag

/-- Lemma `lem:lower-A`: a `41`-dimensional affine subspace of `V_{K_A}`
all of whose matrices have rank at least three. -/
theorem paper_lem_lower_A {K : Type*} [Field K] :
    ∃ (v : Matrix (Fin 7) (Fin 7) K) (W : Submodule K (Matrix (Fin 7) (Fin 7) K)),
      ZpdDim7Exact.AvoidsV (ZpdPaper.KA (K := K)) v W ∧
        Module.finrank K W = 41 :=
  ZpdDim7Exact.lower_Ax

/-- Lemma `lem:lower-Ap`: a `41`-dimensional affine subspace of `V_{K_{A'}}`. -/
theorem paper_lem_lower_Ap {K : Type*} [Field K] :
    ∃ (v : Matrix (Fin 7) (Fin 7) K) (W : Submodule K (Matrix (Fin 7) (Fin 7) K)),
      ZpdDim7Exact.AvoidsV (ZpdPaper.KAp (K := K)) v W ∧
        Module.finrank K W = 41 :=
  ZpdDim7Exact.lower_Ap

/-- Lemma `lem:lower-B`: a `40`-dimensional affine subspace of `V_{K_B}`. -/
theorem paper_lem_lower_B {K : Type*} [Field K] :
    ∃ (v : Matrix (Fin 7) (Fin 7) K) (W : Submodule K (Matrix (Fin 7) (Fin 7) K)),
      ZpdDim7Exact.AvoidsV (ZpdPaper.KB (K := K)) v W ∧
        Module.finrank K W = 40 :=
  ZpdDim7Exact.lower_B

/-- Lemma `lem:lower-C`: a `41`-dimensional affine subspace of `V_{K_C}`. -/
theorem paper_lem_lower_C {K : Type*} [Field K] :
    ∃ (v : Matrix (Fin 7) (Fin 7) K) (W : Submodule K (Matrix (Fin 7) (Fin 7) K)),
      ZpdDim7Exact.AvoidsV (ZpdPaper.KC (K := K)) v W ∧
        Module.finrank K W = 41 :=
  ZpdDim7Exact.lower_C

/-- Theorem `thm:typeA`: `m(K_A) = m(K_{A'}) = m(K_{A''}) = 41`. -/
theorem paper_thm_typeA {K : Type*} [Field K] :
    ZpdDim7Exact.mA (ZpdPaper.KA (K := K)) = 41 ∧
      ZpdDim7Exact.mA (ZpdPaper.KAp (K := K)) = 41 ∧
      ZpdDim7Exact.mA (ZpdPaper.KApp (K := K)) = 41 :=
  ZpdDim7Exact.thm_typeA

/-- Theorem `thm:typeB`: `m(K_B) = 40`. -/
theorem paper_thm_typeB {K : Type*} [Field K] :
    ZpdDim7Exact.mA (ZpdPaper.KB (K := K)) = 40 :=
  ZpdDim7Exact.thm_typeB

/-- Theorem `thm:typeC`: `m(K_C) = 41`. -/
theorem paper_thm_typeC {K : Type*} [Field K] :
    ZpdDim7Exact.mA (ZpdPaper.KC (K := K)) = 41 :=
  ZpdDim7Exact.thm_typeC

/-- Kernel normal-form reductions for the 13 explicit model multiplication
maps (the model-level part of Theorem `thm:kernels`). -/
theorem paper_thm_kernels_models {K : Type*} [Field K] :
    (LinearMap.ker (ZpdDim7.betaR2 (K := K)) = ZpdPaper.KA) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KB (LinearMap.ker ZpdDim7.betaR3a)) ∧
    (LinearMap.ker (ZpdDim7.betaR3b (K := K)) = ZpdPaper.KAp) ∧
    (LinearMap.ker (ZpdDim7.betaR3c (K := K)) = ZpdPaper.KApp) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KC (LinearMap.ker ZpdDim7.betaR3d)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KB (LinearMap.ker ZpdDim7.betaR4)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KB (LinearMap.ker ZpdDim7.betaR4)) ∧
    (LinearMap.ker (ZpdDim7.betaR6 (K := K)) = ZpdPaper.KB) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KC (LinearMap.ker ZpdDim7.betaN1)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KC (LinearMap.ker ZpdDim7.betaN2)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KC (LinearMap.ker ZpdDim7.betaN1)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KC (LinearMap.ker ZpdDim7.betaN2)) ∧
    (ZpdDim7.LeftRightEquiv (K := K) ZpdPaper.KC (LinearMap.ker ZpdDim7.betaN3)) := by
  simpa only [ZpdDim7Exact.KA_eq_paper, ZpdDim7Exact.KAp_eq_paper,
    ZpdDim7Exact.KApp_eq_paper, ZpdDim7Exact.KB_eq_paper,
    ZpdDim7Exact.KC_eq_paper] using ZpdDim7.thm_kernels_models (K := K)

/-- The 13 explicit model algebra tables (from `Dim7Invariants`). -/
def modelClassCount : ℕ := 13

end PaperAffineRankDim7
end Zpd
