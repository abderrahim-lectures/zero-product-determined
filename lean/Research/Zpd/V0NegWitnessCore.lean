import Research.Zpd.V0NegNatCheck

/-! # Restricted witnesses and coordinate expansions for negative `V₀` forms -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- A sparse family of restricted coordinate monomials. -/
abbrev WTerms := List (Fin 81 × Nat)

/-- The multilinear form attached to restricted monomials. -/
noncomputable def wForm : WTerms → WGen F3 4
  | [] => 0
  | (q, c) :: ts => c • wCoordForm q + wForm ts

/-- Packed evaluation of a restricted sparse form. -/
def evalWTerms : WTerms → (Fin 4 → Vec3) → Nat
  | [], _ => 0
  | (q, c) :: ts, x => add3 (mul3 c (wCoordCode q x)) (evalWTerms ts x)

/-- Sparse restricted evaluation agrees with its arithmetic implementation. -/
lemma wForm_bmat (ts : WTerms) (x : Fin 4 → Vec3) :
    wForm ts (fun s => bmat (x s)) = (evalWTerms ts x : F3) := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      simp only [wForm, evalWTerms, add_apply, _root_.smul_apply,
        wCoordForm_bmat, cast_add3, cast_mul3, ih, nsmul_eq_mul]

/-- The nonscalar part of a matrix, relative to `(I,E₀₁,E₁₀,E₁₁)`. -/
def nonscalar (X : M2 F3) : M2 F3 := X - coord4 X 0 • 1

/-- Replace every matrix by its nonscalar part. -/
def project (x : Fin 4 → M2 F3) : Fin 4 → M2 F3 := fun s => nonscalar (x s)

/-- Adding a scalar matrix in one slot does not change a scalar-blind form. -/
lemma eval4_update_add_scalar {α : P4c F3} (hα : MemV0 F3 α)
    (x : Fin 4 → M2 F3) (i : Fin 4) (c : F3) :
    eval4 α (Function.update x i (x i + c • (1 : M2 F3))) = eval4 α x := by
  have hz : eval4 α (Function.update x i (c • (1 : M2 F3))) = 0 := by
    have hm := (Zpd.FZPDM2.toML4 (F := F3) α).map_update_smul x i c (1 : M2 F3)
    have he : eval4 α (Function.update x i (1 : M2 F3)) = 0 := by
      apply (Zpd.FZPDM2.V0F3.memV0_iff_eval_with_one α).mp hα i
      simp only [Function.update_self]
    have he' : Zpd.FZPDM2.toML4 (F := F3) α (Function.update x i (1 : M2 F3)) = 0 := by
      rw [Zpd.FZPDM2.toML4_apply]
      exact he
    rw [he', smul_zero] at hm
    simpa only [Zpd.FZPDM2.toML4_apply, eval4_eq_evalP4] using hm
  have hm := (Zpd.FZPDM2.toML4 (F := F3) α).map_update_add x i (x i) (c • (1 : M2 F3))
  have hz' : Zpd.FZPDM2.toML4 (F := F3) α (Function.update x i (c • (1 : M2 F3))) = 0 := by
    rw [Zpd.FZPDM2.toML4_apply]
    exact hz
  rw [hz', add_zero] at hm
  simpa only [Function.update_eq_self, Zpd.FZPDM2.toML4_apply,
    eval4_eq_evalP4] using hm

/-- Subtracting a scalar matrix in one slot does not change a scalar-blind form. -/
lemma eval4_update_nonscalar {α : P4c F3} (hα : MemV0 F3 α)
    (x : Fin 4 → M2 F3) (i : Fin 4) :
    eval4 α (Function.update x i (nonscalar (x i))) = eval4 α x := by
  have h := eval4_update_add_scalar hα x i (-coord4 (x i) 0)
  simpa only [nonscalar, sub_eq_add_neg, neg_smul] using h

/-- Evaluation of a scalar-blind form depends only on the nonscalar parts. -/
lemma eval4_project {α : P4c F3} (hα : MemV0 F3 α) (x : Fin 4 → M2 F3) :
    eval4 α (project x) = eval4 α x := by
  let x1 := Function.update x 0 (nonscalar (x 0))
  let x2 := Function.update x1 1 (nonscalar (x1 1))
  let x3 := Function.update x2 2 (nonscalar (x2 2))
  let x4 := Function.update x3 3 (nonscalar (x3 3))
  have h0 : eval4 α x1 = eval4 α x := eval4_update_nonscalar hα x 0
  have h1 : eval4 α x2 = eval4 α x1 := eval4_update_nonscalar hα x1 1
  have h2 : eval4 α x3 = eval4 α x2 := eval4_update_nonscalar hα x2 2
  have h3 : eval4 α x4 = eval4 α x3 := eval4_update_nonscalar hα x3 3
  have hx : x4 = project x := by
    funext s
    fin_cases s <;> simp [x4, x3, x2, x1, project, Function.update]
  rw [← hx, h3, h2, h1, h0]

/-- Nonidentity coordinates do not see the scalar summand. -/
lemma bcoordLM_nonscalar (r : Fin 3) (X : M2 F3) :
    bcoordLM r.succ (nonscalar X) = bcoordLM r.succ X := by
  fin_cases r <;>
    simp [bcoordLM, nonscalar, coordForm.entryLM, coord4]

/-- Restricted coordinate monomials depend only on nonscalar parts. -/
lemma wCoordForm_project (q : Fin 81) (x : Fin 4 → M2 F3) :
    wCoordForm q (project x) = wCoordForm q x := by
  simp only [wCoordForm, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, project]
  apply Finset.prod_congr rfl
  intro s _
  exact bcoordLM_nonscalar (digit3 q s) (x s)

/-- Restricted sparse forms depend only on nonscalar parts. -/
lemma wForm_project (ts : WTerms) (x : Fin 4 → M2 F3) :
    wForm ts (project x) = wForm ts x := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      simp only [wForm, add_apply, _root_.smul_apply, wCoordForm_project, ih]

/-- Every matrix is the sum of its four coordinate matrices. -/
lemma bmat_decomp (X : M2 F3) :
    X = ∑ r : Fin 4, bcoordLM r X • bmat (basisVec r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bcoordLM, bmat, stdOfB, matOfVec, Fin.sum_univ_four,
      coordForm.entryLM, coord4, basisMat4, Zpd.E, cast_add3, basisVec]

/-- Full coordinate points, indexed by a choice of basis matrix in each slot. -/
def fullPoint (r : Fin 4 → Fin 4) : Fin 4 → M2 F3 :=
  fun s => bmat (basisVec (r s))

/-- Evaluation expands over all 256 full coordinate points. -/
lemma eval4_expand (α : P4c F3) (x : Fin 4 → M2 F3) :
    eval4 α x = ∑ r : Fin 4 → Fin 4,
      (∏ s, bcoordLM (r s) (x s)) • eval4 α (fullPoint r) := by
  have hx : x = fun s => ∑ r : Fin 4, bcoordLM r (x s) • bmat (basisVec r) := by
    funext s
    exact bmat_decomp (x s)
  calc
    eval4 α x = eval4 α (fun s => ∑ r : Fin 4,
        bcoordLM r (x s) • bmat (basisVec r)) := congrArg (eval4 α) hx
    _ = _ := by
      have hm := (Zpd.FZPDM2.toML4 (F := F3) α).map_sum
        (fun s r => bcoordLM r (x s) • bmat (basisVec r))
      simp only [Zpd.FZPDM2.toML4_apply, eval4_eq_evalP4] at hm
      refine hm.trans ?_
      apply Finset.sum_congr rfl
      intro r _
      have hs := (Zpd.FZPDM2.toML4 (F := F3) α).map_smul_univ
        (fun s => bcoordLM (r s) (x s)) (fullPoint r)
      simpa only [Zpd.FZPDM2.toML4_apply, eval4_eq_evalP4, fullPoint, RingHom.id_apply] using hs

/-- Output-coordinate forms are determined by their values at all 256
coordinate points. -/
lemma ufBasis_apply_expand {α : P4c F3} (j : Fin 4) (x : Fin 4 → M2 F3) :
    ufBasis α j x = ∑ r : Fin 4 → Fin 4,
      (∏ s, bcoordLM (r s) (x s)) * ufBasis α j (fullPoint r) := by
  calc
    ufBasis α j x = coord4 (eval4 α x) j := by
      rw [ufBasis, LinearMap.compMultilinearMap_apply, evalMap_coeffP4_apply]
      rfl
    _ = ∑ r : Fin 4 → Fin 4,
        (∏ s, bcoordLM (r s) (x s)) * ufBasis α j (fullPoint r) := by
      have hx := congrArg (fun X : M2 F3 => coord4 X j) (eval4_expand α x)
      simpa only [coord4, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        ufBasis, LinearMap.compMultilinearMap_apply, evalMap_coeffP4_apply,
        coordForm.entryLM, eval4_eq_evalP4, LinearMap.coe_mk, AddHom.coe_mk] using hx

/-- Three-dimensional vectors coding a matrix in the nonscalar complement. -/
abbrev WVecZ := Fin 3 → F3

/-- Decode a nonscalar coordinate vector. -/
def bmatW (a : WVecZ) : M2 F3 :=
  bmat ![0, (a 0).val, (a 1).val, (a 2).val]

/-- Read nonscalar coordinates from an arbitrary matrix. -/
def wVecOfMat (X : M2 F3) : WVecZ :=
  ![coord4 X 1, coord4 X 2, coord4 X 3 - coord4 X 0]

/-- Decoding nonscalar coordinates returns the nonscalar part. -/
lemma bmatW_wVecOfMat (X : M2 F3) : bmatW (wVecOfMat X) = nonscalar X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bmatW, wVecOfMat, bmat, stdOfB, matOfVec, nonscalar, coord4,
      ZMod.natCast_zmod_val, cast_add3, sub_eq_add_neg]

/-- The zero vector and the 13 normalized nonzero nonscalar vectors. -/
def wnorm : Fin 14 → WVecZ :=
  ![![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![0,1,2],
    ![1,0,0], ![1,0,1], ![1,0,2], ![1,1,0], ![1,1,1], ![1,1,2],
    ![1,2,0], ![1,2,1], ![1,2,2]]

/-- Every nonscalar vector is zero or a nonzero scalar multiple of one of the
13 normalized vectors. -/
lemma wnorm_spec : ∀ (a : WVecZ),
    a = 0 ∨ ∃ (i : Fin 14) (c : F3), c ≠ 0 ∧ a = c • wnorm i :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative
