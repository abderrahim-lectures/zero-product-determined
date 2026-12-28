import Research.Zpd.V0NegCore

/-! # Two-block positivity certificates for scalar-blind quartics -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- A lower-bound certificate for rank is also a proof of `f`-zpd, since
`E_f` is always contained in the dual annihilator of `U_f`. -/
lemma isFZPDGen_of_finrank_ge {m : ℕ} (f : Equiv.Perm (Fin m) → F3)
    (h : 4 ^ m - rf f ≤ finrank F3 (Ef f)) : IsFZPDGen f := by
  apply (isFZPDGen_iff_finrank_Ef f).mpr
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Uf f)
  have hdual : finrank F3 (WGen F3 m) = 4 ^ m := finrank_WGen m
  rw [hdual] at hsum
  have htarget : finrank F3 (Uf f).dualAnnihilator = 4 ^ m - rf f := by
    have hsum' := hsum
    rw [add_comm] at hsum'
    have heq := Nat.eq_sub_of_add_eq hsum'
    rw [← rf_eq_finrank_Uf f] at heq
    exact heq
  apply le_antisymm
  · rw [← htarget]
    exact Submodule.finrank_mono (Ef_le_dualAnnihilator_Uf f)
  · exact h

/-- Data for an independent family of restricted zero tuples. -/
structure RestrictedRankCert (N : ℕ) where
  Z : RestrictedZeros N
  pivot : Fin N → Fin 81
  L : Matrix (Fin N) (Fin N) F3
  pair : L * (fun i j => wCoordForm (pivot j) (Z.Z i))ᵀ = 1

/-- The monomial pairing matrix of a restricted rank certificate. -/
noncomputable def RestrictedRankCert.B {N : ℕ} (C : RestrictedRankCert N) :
    Matrix (Fin N) (Fin N) F3 :=
  fun i j => wCoordForm (C.pivot j) (C.Z.Z i)

/-- Linear combinations of restricted monomials supplied by the certificate. -/
noncomputable def RestrictedRankCert.test {N : ℕ} (C : RestrictedRankCert N) :
    Fin N → WGen F3 4 :=
  fun j => ∑ k, C.L j k • wCoordForm (C.pivot k)

/-- The transpose evaluation matrix is exactly `L · Bᵀ`. -/
lemma RestrictedRankCert.evalMat_transpose {N : ℕ} (C : RestrictedRankCert N) :
    (evalMat C.test C.Z.Z)ᵀ = C.L * C.Bᵀ := by
  ext i j
  simp only [evalMat, Matrix.transpose_apply, Matrix.mul_apply,
    RestrictedRankCert.test, RestrictedRankCert.B,
    MultilinearMap.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- The certified restricted zero evaluations are independent. -/
lemma RestrictedRankCert.independent {N : ℕ} (C : RestrictedRankCert N) :
    LinearIndependent F3 (fun i => evAt (C.Z.Z i)) := by
  apply linearIndependent_evAt_of_leftInverse C.Z.Z C.test 1
  rw [C.evalMat_transpose]
  have hp : C.L * C.Bᵀ = 1 := C.pair
  rw [hp, Matrix.mul_one]

/-- Restricted test forms vanish on every universal coordinate tuple. -/
lemma RestrictedRankCert.test_universalZ {N : ℕ} (C : RestrictedRankCert N)
    (j : Fin N) (q : UniversalIdx) : C.test j (universalZ q) = 0 := by
  simp only [RestrictedRankCert.test, MultilinearMap.sum_apply,
    _root_.smul_apply, wCoordForm_universalZ, smul_zero]
  exact Finset.sum_const_zero

/-- Evaluation pairing for an arbitrary finite index type. -/
def pairMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : ι → Fin 4 → M2 F3) (ψ : ι → WGen F3 4) : Matrix ι ι F3 :=
  fun i j => ψ i (Z j)

/-- A left inverse of `pairMat` proves linear independence over any finite
index type. -/
lemma linearIndependent_evAt_of_pairMat_leftInverse {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (Z : ι → Fin 4 → M2 F3) (ψ : ι → WGen F3 4)
    (L : Matrix ι ι F3) (hL : L * pairMat Z ψ = 1) :
    LinearIndependent F3 (fun i => evAt (Z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hBv : pairMat Z ψ *ᵥ g = 0 := by
    ext i
    have hi : (∑ j, g j • evAt (Z j)) (ψ i) = 0 := by
      simpa using congrArg (fun Φ : Module.Dual F3 (WGen F3 4) => Φ (ψ i)) hg
    simpa [evAt_apply, pairMat, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hleft := congrArg (fun v : ι → F3 => L *ᵥ v) hBv
  rw [Matrix.mulVec_zero] at hleft
  have hzero : (L * pairMat Z ψ) *ᵥ g = 0 :=
    (Matrix.mulVec_mulVec g L (pairMat Z ψ)).symm.trans hleft
  rw [hL, Matrix.one_mulVec] at hzero
  exact congrFun hzero

/-- The full zero family: 175 universal tuples followed by the restricted
certificate family. -/
def fullZ {N : ℕ} (C : RestrictedRankCert N) :
    UniversalIdx ⊕ Fin N → Fin 4 → M2 F3 :=
  Sum.elim universalZ C.Z.Z

/-- The matching two-block test family. -/
noncomputable def fullTest {N : ℕ} (C : RestrictedRankCert N) :
    UniversalIdx ⊕ Fin N → WGen F3 4 :=
  Sum.elim universalForm C.test

/-- The full evaluation matrix is the identity. -/
lemma fullTest_evalMat_transpose {N : ℕ} (C : RestrictedRankCert N) :
    pairMat (fullZ C) (fullTest C) = 1 := by
  apply Matrix.ext
  intro a b
  rcases a with q | j <;> rcases b with p | i
  · simp only [pairMat, fullTest, fullZ,
      Sum.elim_inl, universalForm_universalZ, Matrix.one_apply, Sum.inl.injEq]
    by_cases h : p = q
    · subst p
      simp only [if_pos rfl]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · simp only [pairMat, fullTest, fullZ,
      Sum.elim_inl, Sum.elim_inr, universalForm_restrictedZ,
      Matrix.one_apply, zero_apply]
    have hne : (Sum.inl q : UniversalIdx ⊕ Fin N) ≠ Sum.inr i := by
      intro h
      cases h
    rw [if_neg hne]
  · simp only [pairMat, fullTest, fullZ,
      Sum.elim_inl, Sum.elim_inr, RestrictedRankCert.test_universalZ,
      Matrix.one_apply, zero_apply]
    have hne : (Sum.inr j : UniversalIdx ⊕ Fin N) ≠ Sum.inl p := by
      intro h
      cases h
    rw [if_neg hne]
  · have hp : C.L * C.Bᵀ = 1 := C.pair
    have heq : (evalMat C.test C.Z.Z)ᵀ = 1 := C.evalMat_transpose.trans hp
    have h := congrFun (congrFun heq j) i
    simpa only [pairMat, evalMat, Matrix.transpose_apply, fullTest, fullZ,
      Sum.elim_inr, Matrix.one_apply, Sum.inr.injEq] using h

/-- The union of the universal and restricted zero evaluations is independent. -/
lemma fullZ_independent {N : ℕ} (C : RestrictedRankCert N) :
    LinearIndependent F3 (fun i => evAt (fullZ C i)) := by
  apply linearIndependent_evAt_of_pairMat_leftInverse (fullZ C) (fullTest C) 1
  rw [fullTest_evalMat_transpose C, Matrix.mul_one]

/-- A restricted rank-77 certificate and `r_f = 4` prove positivity of a
scalar-blind quartic. -/
theorem isFZPD4_of_restrictedRank77 {α : P4c F3} (hα : MemV0 F3 α)
    (C : RestrictedRankCert 77)
    (hzero : ∀ i, eval4 α (C.Z.Z i) = 0)
    (hrf : rf (coeffP4 α) = 4) : IsFZPD4 α := by
  have hfullzero : ∀ i, evalMap (coeffP4 α) (fullZ C i) = 0 := by
    intro i
    rw [evalMap_coeffP4_apply]
    rcases i with q | j
    · exact universalZ_zero hα q
    · exact hzero j
  have hlower := finrank_Ef_ge_of_independent' α (fullZ C) hfullzero (fullZ_independent C)
  have hcard : Fintype.card (UniversalIdx ⊕ Fin 77) = 252 := by
    rw [Fintype.card_sum, universalIdx_card, Fintype.card_fin]
  rw [hcard] at hlower
  apply (isFZPD4_iff_isFZPDGen_coeffP4 α).mpr
  apply isFZPDGen_of_finrank_ge
  have htarget : 4 ^ 4 - rf (coeffP4 α) = 252 := by
    rw [hrf]
    exact of_decide_eq_true rfl
  rw [htarget]
  exact hlower

end Zpd.FzpdM2.ExamplesF3.V0Negative
