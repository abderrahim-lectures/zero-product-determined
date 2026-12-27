import Research.Zpd.FzpdM2ExamplesF4Dimensions

/-!
# Upper bounds for the F4 examples

This module proves independence of five zero-preserving forms.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Module

namespace Zpd.FzpdM2.ExamplesF4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The four entry forms together with the zero-preserving witness. -/
noncomputable def fiveForms (F : Type*) [Field F] (α : P4c F) : Fin 5 → WGen F 4 :=
  ![entryForms F α 0, entryForms F α 1, entryForms F α 2, entryForms F α 3, phiSML F]

/-- Pointwise left-inverse condition for the `f_S` entry forms. -/
lemma fs_entry_leftInverse {F : Type*} [Field F] [CharP F 2] :
    ∀ i j, ∑ k, fsInvTable F i k * entryForms F (fScoeff F) j (imageXF F k) =
      if i = j then 1 else 0 := by
  intro i j
  change (∑ k, fsInvTable F i k * fsEvalMat F k j) = if i = j then 1 else 0
  rw [fsEvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [fsInvTable, Fin.sum_univ_four] <;>
    reduce_mod_char!

/-- Pointwise left-inverse condition for the `f_S'` entry forms. -/
lemma fp_entry_leftInverse {F : Type*} [Field F] [CharP F 2]
    (ω : F) (hωroot : ω ^ 2 + ω + 1 = 0) :
    ∀ i j, ∑ k, fpInvTable ω i k * entryForms F (fSprimecoeff F ω) j (imageXF F k) =
      if i = j then 1 else 0 := by
  have hω1 : ω ^ 2 + ω = 1 := (CharTwo.add_eq_zero (R := F)).mp hωroot
  have hω : ω * (ω + 1) = 1 := by
    calc
      ω * (ω + 1) = ω ^ 2 + ω := by ring
      _ = 1 := hω1
  have hω' : (ω + 1) * ω = 1 := by rw [mul_comm, hω]
  intro i j
  change (∑ k, fpInvTable ω i k * fpEvalMat F ω k j) = if i = j then 1 else 0
  rw [fpEvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [fpInvTable, hω, hω', Fin.sum_univ_four] <;>
    reduce_mod_char!
  all_goals exact CharTwo.add_self_eq_zero _

/-- The four entry forms and the witness are independent whenever the entry
forms have a left inverse on `imageXF`. -/
lemma linearIndependent_fiveForms_of_leftInverse {F : Type*} [Field F] (α : P4c F)
    (Cinv : Matrix (Fin 4) (Fin 4) F)
    (hinv : ∀ i j, ∑ k, Cinv i k * entryForms F α j (imageXF F k) =
      if i = j then 1 else 0) :
    LinearIndependent F (fiveForms F α) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let g' : Fin 4 → F := ![g 0, g 1, g 2, g 3]
  have hEval : ∀ k : Fin 4, ∑ r : Fin 4, entryForms F α r (imageXF F k) * g' r = 0 := by
    intro k
    have h := congrArg (fun ψ : WGen F 4 => ψ (imageXF F k)) hg
    simpa only [MultilinearMap.sum_apply, MultilinearMap.add_apply,
      _root_.smul_apply, zero_apply, g',
      Fin.sum_univ_five, Fin.sum_univ_four, fiveForms, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, phiSML_imageXF, smul_eq_mul,
      mul_zero, zero_mul, add_zero, mul_comm] using h
  have hz : ∀ r : Fin 4, g' r = 0 :=
    zero_of_eval_leftInverse _ _ Cinv hinv g' hEval
  have hz0 : g 0 = 0 := hz 0
  have hz1 : g 1 = 0 := hz 1
  have hz2 : g 2 = 0 := hz 2
  have hz3 : g 3 = 0 := hz 3
  have hlast : g 4 = 0 := by
    have h := congrArg (fun ψ : WGen F 4 => ψ (phiXF F)) hg
    simpa only [MultilinearMap.sum_apply, MultilinearMap.add_apply,
      _root_.smul_apply, zero_apply,
      Fin.sum_univ_five, Fin.sum_univ_four, fiveForms, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, hz0, hz1, hz2, hz3, zero_smul, zero_add,
      phiSML_phiXF, smul_eq_mul, mul_one] using h
  fin_cases j
  · exact hz0
  · exact hz1
  · exact hz2
  · exact hz3
  · exact hlast

/-- The five forms for `f_S` are linearly independent. -/
lemma linearIndependent_fiveForms_fs {F : Type*} [Field F] [CharP F 2] :
    LinearIndependent F (fiveForms F (fScoeff F)) :=
  linearIndependent_fiveForms_of_leftInverse _ _ fs_entry_leftInverse

/-- The five forms for `f_S'` are linearly independent. -/
lemma linearIndependent_fiveForms_fp {F : Type*} [Field F] [CharP F 2]
    (ω : F) (hωroot : ω ^ 2 + ω + 1 = 0) :
    LinearIndependent F (fiveForms F (fSprimecoeff F ω)) :=
  linearIndependent_fiveForms_of_leftInverse _ _ (fp_entry_leftInverse ω hωroot)

/-- Every entry form vanishes on a zero of its quartic. -/
lemma entryForms_apply_zero {F : Type*} [Field F] (α : P4c F) (x : Fin 4 → M2 F)
    (hx : evalMap (coeffP4 α) x = 0) (r : Fin 4) : entryForms F α r x = 0 := by
  simp only [entryForms, LinearMap.compMultilinearMap_apply, hx, map_zero]

/-- All five forms vanish on every zero of `f_S`. -/
lemma fiveForms_fs_zero {F : Type*} [Field F] [CharP F 2] (x : Fin 4 → M2 F)
    (hx : evalMap (coeffP4 (fScoeff F)) x = 0) (j : Fin 5) :
    fiveForms F (fScoeff F) j x = 0 := by
  fin_cases j
  · exact entryForms_apply_zero _ _ hx 0
  · exact entryForms_apply_zero _ _ hx 1
  · exact entryForms_apply_zero _ _ hx 2
  · exact entryForms_apply_zero _ _ hx 3
  · exact phiSML_fs_zero x hx

/-- All five forms vanish on every zero of `f_S'`. -/
lemma fiveForms_fp_zero {F : Type*} [Field F] [CharP F 2] (ω : F) (x : Fin 4 → M2 F)
    (hx : evalMap (coeffP4 (fSprimecoeff F ω)) x = 0) (j : Fin 5) :
    fiveForms F (fSprimecoeff F ω) j x = 0 := by
  fin_cases j
  · exact entryForms_apply_zero _ _ hx 0
  · exact entryForms_apply_zero _ _ hx 1
  · exact entryForms_apply_zero _ _ hx 2
  · exact entryForms_apply_zero _ _ hx 3
  · exact phiSML_fp_zero ω x hx

/-- Five independent zero-preserving forms give `dim E_f ≤ 251`. -/
lemma finrank_Ef_le_251_of_fiveForms {F : Type*} [Field F] (α : P4c F)
    (hli : LinearIndependent F (fiveForms F α))
    (hzero : ∀ x, evalMap (coeffP4 α) x = 0 → ∀ j, fiveForms F α j x = 0) :
    finrank F (Ef (coeffP4 α)) ≤ 251 := by
  have hle : Ef (coeffP4 α) ≤
      (Submodule.span F (Set.range (fiveForms F α))).dualAnnihilator := by
    rw [Ef, Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change evAt x ∈ (Submodule.span F (Set.range (fiveForms F α))).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    change w x = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      exact hzero x hx j
    · exact zero_apply _
    · intro a b _ _ ha hb
      simp only [add_apply, ha, hb, add_zero]
    · intro c a _ ha
      simp only [_root_.smul_apply, ha, smul_zero]
  have hspan_fin : finrank F (Submodule.span F (Set.range (fiveForms F α))) = 5 := by
    rw [finrank_span_eq_card hli]
    exact Fintype.card_fin 5
  have hann_fin : finrank F
      (Submodule.span F (Set.range (fiveForms F α))).dualAnnihilator = 251 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (K := F) (V := WGen F 4) (Submodule.span F (Set.range (fiveForms F α)))
    have hW : finrank F (WGen F 4) = 256 := by
      rw [finrank_WGen (F := F) (m := 4)]
      norm_num
    rw [hW, hspan_fin] at h
    linarith
  rw [← hann_fin]
  exact Submodule.finrank_mono hle

/-- The upper bound for `f_S`. -/
lemma finrank_Ef_fs_le_251 {F : Type*} [Field F] [CharP F 2] :
    finrank F (Ef (coeffP4 (fScoeff F))) ≤ 251 :=
  finrank_Ef_le_251_of_fiveForms _ linearIndependent_fiveForms_fs fiveForms_fs_zero

/-- The upper bound for `f_S'`. -/
lemma finrank_Ef_fp_le_251 {F : Type*} [Field F] [CharP F 2]
    (ω : F) (hωroot : ω ^ 2 + ω + 1 = 0) :
    finrank F (Ef (coeffP4 (fSprimecoeff F ω))) ≤ 251 :=
  finrank_Ef_le_251_of_fiveForms _ (linearIndependent_fiveForms_fp ω hωroot)
    (fiveForms_fp_zero ω)

/-- `f_S` is not f-ZPD in any characteristic-two field. -/
lemma not_isFZPD4_fs {F : Type*} [Field F] [CharP F 2] : ¬ IsFZPD4 (fScoeff F) := by
  intro hf
  have h := (isFZPDGen_iff_finrank_Ef (coeffP4 (fScoeff F))).mp
    ((isFZPD4_iff_isFZPDGen_coeffP4 _).mp hf)
  have hrf : rf (coeffP4 (fScoeff F)) = 4 := by rw [rf_eq_finrank_Uf, finrank_Uf_fs]
  rw [hrf] at h
  norm_num at h
  have hle := finrank_Ef_fs_le_251 (F := F)
  rw [h] at hle
  norm_num at hle

/-- `f_S'` is not f-ZPD when `ω²+ω+1=0`. -/
lemma not_isFZPD4_fp {F : Type*} [Field F] [CharP F 2]
    (ω : F) (hωroot : ω ^ 2 + ω + 1 = 0) : ¬ IsFZPD4 (fSprimecoeff F ω) := by
  intro hf
  have h := (isFZPDGen_iff_finrank_Ef (coeffP4 (fSprimecoeff F ω))).mp
    ((isFZPD4_iff_isFZPDGen_coeffP4 _).mp hf)
  have hrf : rf (coeffP4 (fSprimecoeff F ω)) = 4 := by
    rw [rf_eq_finrank_Uf, finrank_Uf_fp ω hωroot]
  rw [hrf] at h
  norm_num at h
  have hle := finrank_Ef_fp_le_251 ω hωroot
  rw [h] at hle
  norm_num at hle

end Zpd.FzpdM2.ExamplesF4
