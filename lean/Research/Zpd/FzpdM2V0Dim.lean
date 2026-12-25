/-!
# Dimension of the scalar-blind space `V_0`

This file proves `lem:v0-dim`: the explicit expansion `expand` from nine free
coordinates describes every scalar-blind quartic form, giving the linear
equivalence `v0LinearEquiv`, `finrank V0Space = 9` over every field, and
`s4Coeff ∈ V0Space`.
-/

import Research.Zpd.FzpdM2V0Semantic

open scoped BigOperators
open Matrix
open Module

namespace Zpd.FZPDM2.V0Dim

variable {F : Type*} [Field F]

/-- The fifteen pivot coordinates in the exact contraction certificate. -/
def piv : Fin 15 → Fin 24 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17]

/-- The nine free coordinates in the exact contraction certificate. -/
def free : Fin 9 → Fin 24 := ![7, 13, 15, 18, 19, 20, 21, 22, 23]

/-- Expand free coordinates by the exact integer kernel basis `B`.
Each of the 24 coordinate equations below is one row of `B`; zero terms are omitted.
The generator checks the full matrices `M*B=0` and `F*B=I` before emitting this file. -/
def expand (F : Type*) [Field F] (y : Fin 9 → F) : Zpd.FzpdM2.P4c F :=
  ![y 0 + (-y 3) + (-y 4) + (-y 7) + (-y 8), (-y 0) + y 3 + y 4 + y 5 + y 6 + y 7 + y 8, y 1 + (-y 3) + (-y 4) + (-y 5) + (-y 6), (-y 1) + y 3 + y 4 + y 5 + y 6 + y 7 + y 8, (-y 3) + (-y 5) + (-y 6), (-y 4) + (-y 7) + (-y 8), (-y 0) + y 3 + y 4, y 0, y 2 + (-y 3) + (-y 4) + (-y 5) + (-y 6), (-y 2) + y 3 + y 4 + y 5 + y 6 + y 7 + y 8, (-y 3) + (-y 4) + (-y 5), (-y 6) + (-y 7) + (-y 8), (-y 1) + y 3 + y 4, y 1, (-y 2) + y 5 + y 6, y 2, (-y 3) + (-y 4) + (-y 7), (-y 5) + (-y 6) + (-y 8), y 3, y 4, y 5, y 6, y 7, y 8]

/-- Read off the nine free coordinates of a quartic coefficient vector. -/
def freeCoords {F : Type*} [Field F] (α : Zpd.FzpdM2.P4c F) : Fin 9 → F :=
  fun j => α (free j)

/-- The free rows of `B` are the identity, so expansion preserves free coordinates. -/
lemma expand_free (F : Type*) [Field F] (y : Fin 9 → F) (j : Fin 9) :
    expand F y (free j) = y j := by
  fin_cases j <;> rfl

/-- Every expanded vector is scalar-blind.  These 24 sparse ring computations
are exactly the full integer identities `M * B = 0`. -/
lemma expand_memV0 (F : Type*) [Field F] (y : Fin 9 → F) :
    Zpd.FzpdM2.MemV0 F (expand F y) := by
  rw [memV0_iff_contractCoeff_eq_zero]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [contractCoeff, expand, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] <;> ring

/-- Any scalar-blind vector is the expansion of its nine free coordinates.
The fifteen selected four-term equations and the rows of `U` reconstruct the
pivot coordinates; the other nine coordinates follow from `expand_free`. -/
lemma eq_expand_freeCoords_of_memV0 {F : Type*} [Field F]
    (α : Zpd.FzpdM2.P4c F) (hα : Zpd.FzpdM2.MemV0 F α) :
    α = expand F (freeCoords α) := by
  -- Selected contraction row 0: slot 0, ternary word 0.
  have hsel0 : α 0 + α 6 + α 8 + α 9 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 0 0
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 1: slot 0, ternary word 1.
  have hsel1 : α 1 + α 7 + α 10 + α 11 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 0 1
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 2: slot 0, ternary word 2.
  have hsel2 : α 4 + α 18 + α 20 + α 21 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 0 2
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 3: slot 0, ternary word 3.
  have hsel3 : α 5 + α 19 + α 22 + α 23 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 0 3
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 4: slot 0, ternary word 4.
  have hsel4 : α 3 + α 13 + α 16 + α 17 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 0 4
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 5: slot 0, ternary word 5.
  have hsel5 : α 2 + α 12 + α 14 + α 15 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 0 5
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 6: slot 1, ternary word 0.
  have hsel6 : α 0 + α 2 + α 3 + α 6 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 1 0
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 7: slot 1, ternary word 1.
  have hsel7 : α 1 + α 4 + α 5 + α 7 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 1 1
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 8: slot 1, ternary word 2.
  have hsel8 : α 10 + α 18 + α 19 + α 20 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 1 2
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 9: slot 1, ternary word 4.
  have hsel9 : α 9 + α 15 + α 16 + α 17 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 1 4
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 10: slot 2, ternary word 0.
  have hsel10 : α 0 + α 1 + α 2 + α 12 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 2 0
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 11: slot 2, ternary word 1.
  have hsel11 : α 3 + α 4 + α 5 + α 13 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 2 1
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 12: slot 2, ternary word 2.
  have hsel12 : α 16 + α 18 + α 19 + α 22 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 2 2
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 13: slot 3, ternary word 0.
  have hsel13 : α 0 + α 1 + α 4 + α 18 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 3 0
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  -- Selected contraction row 14: slot 3, ternary word 1.
  have hsel14 : α 2 + α 3 + α 5 + α 19 = 0 := by
    have h := (memV0_iff_contractCoeff_eq_zero α).mp hα 3 1
    norm_num [contractCoeff, redIdx, redIdx0, redIdx1, redIdx2, redIdx3, Finset.sum_filter, Zpd.M2Deg4.sum_fin24] at h
    exact h
  funext k
  fin_cases k
  · -- Coordinate 0.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel3 + (-1 : F) * hsel7 + (1 : F) * hsel13
  · -- Coordinate 1.
    norm_num [expand, freeCoords, free]
    linear_combination (-1 : F) * hsel2 + (-1 : F) * hsel3 + (1 : F) * hsel7
  · -- Coordinate 2.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel2 + (-1 : F) * hsel11 + (1 : F) * hsel14
  · -- Coordinate 3.
    norm_num [expand, freeCoords, free]
    linear_combination (-1 : F) * hsel2 + (-1 : F) * hsel3 + (1 : F) * hsel11
  · -- Coordinate 4.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel2
  · -- Coordinate 5.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel3
  · -- Coordinate 6.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel6 + (1 : F) * hsel7 + (-1 : F) * hsel13 + (-1 : F) * hsel14
  · -- Coordinate 7.
    rfl
  · -- Coordinate 8.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel0 + (1 : F) * hsel2 + (1 : F) * hsel4 + (-1 : F) * hsel6 + (-1 : F) * hsel9 + (-1 : F) * hsel11 + (1 : F) * hsel14
  · -- Coordinate 9.
    norm_num [expand, freeCoords, free]
    linear_combination (-1 : F) * hsel2 + (-1 : F) * hsel3 + (-1 : F) * hsel4 + (1 : F) * hsel9 + (1 : F) * hsel11
  · -- Coordinate 10.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel8
  · -- Coordinate 11.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel1 + (1 : F) * hsel2 + (1 : F) * hsel3 + (-1 : F) * hsel7 + (-1 : F) * hsel8
  · -- Coordinate 12.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel10 + (1 : F) * hsel11 + (-1 : F) * hsel13 + (-1 : F) * hsel14
  · -- Coordinate 13.
    rfl
  · -- Coordinate 14.
    norm_num [expand, freeCoords, free]
    linear_combination (-1 : F) * hsel2 + (1 : F) * hsel5 + (-1 : F) * hsel10 + (1 : F) * hsel13
  · -- Coordinate 15.
    rfl
  · -- Coordinate 16.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel12
  · -- Coordinate 17.
    norm_num [expand, freeCoords, free]
    linear_combination (1 : F) * hsel2 + (1 : F) * hsel3 + (1 : F) * hsel4 + (-1 : F) * hsel11 + (-1 : F) * hsel12
  · -- Coordinate 18.
    rfl
  · -- Coordinate 19.
    rfl
  · -- Coordinate 20.
    rfl
  · -- Coordinate 21.
    rfl
  · -- Coordinate 22.
    rfl
  · -- Coordinate 23.
    rfl

/-- The explicit linear equivalence between `V0Space F` and nine-coordinate space. -/
def v0LinearEquiv (F : Type*) [Field F] : Zpd.FzpdM2.V0Space F ≃ₗ[F] (Fin 9 → F) where
  toFun α j := (α : Zpd.FzpdM2.P4c F) (free j)
  map_add' α β := by
    funext j
    rfl
  map_smul' c α := by
    funext j
    rfl
  invFun y := ⟨expand F y, expand_memV0 F y⟩
  left_inv α := by
    apply Subtype.ext
    exact (eq_expand_freeCoords_of_memV0 (α : Zpd.FzpdM2.P4c F) α.property).symm
  right_inv y := by
    funext j
    exact expand_free F y j

/-- The scalar-blind space has dimension nine over every field. -/
lemma finrank_V0Space (F : Type*) [Field F] :
    finrank F (Zpd.FzpdM2.V0Space F) = 9 := by
  rw [LinearEquiv.finrank_eq (v0LinearEquiv F), Module.finrank_fin_fun]

/-- The standard polynomial belongs to `V0Space`, since it vanishes on every tuple. -/
lemma s4Coeff_mem_V0Space (F : Type*) [Field F] :
    Zpd.FzpdM2.s4Coeff F ∈ Zpd.FzpdM2.V0Space F := by
  intro i x
  rw [Zpd.FzpdM2.singleContraction4]
  exact Zpd.M2Deg4.s4_eval_zero _

/-- `lem:v0-dim`, in the exact form recorded in `FzpdM2Statements.lean`. -/
theorem statement_v0_dim_proof : Zpd.FzpdM2.Statement_v0_dim := by
  intro F _field _card
  exact ⟨finrank_V0Space F, s4Coeff_mem_V0Space F⟩

end Zpd.FZPDM2.V0Dim
