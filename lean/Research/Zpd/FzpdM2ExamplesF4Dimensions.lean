import Research.Zpd.FzpdM2ExamplesF4Lower
import Research.Zpd.FzpdM2ExamplesF4Witness

/-!
# Dimensions for the F4 examples

This module combines the upper and lower bounds to compute both dimensions.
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

/-- The four matrix-entry forms in `U_f`. -/
noncomputable def entryForms (F : Type*) [Field F] (α : P4c F) : Fin 4 → WGen F 4 :=
  fun r => (eLM F r).compMultilinearMap (evalMap (coeffP4 α))

/-- Entry forms belong to `U_f` by definition. -/
lemma entryForms_mem_Uf {F : Type*} [Field F] (α : P4c F) (r : Fin 4) :
    entryForms F α r ∈ Uf (coeffP4 α) :=
  Submodule.subset_span ⟨eLM F r, rfl⟩

/-- A left inverse on evaluation points eliminates a coefficient vector. -/
lemma zero_of_eval_leftInverse {F : Type*} [Field F] {N : ℕ}
    (φ : Fin N → WGen F 4) (X : Fin N → Fin 4 → M2 F)
    (Cinv : Matrix (Fin N) (Fin N) F)
    (hinv : ∀ i j, ∑ k, Cinv i k * φ j (X k) = if i = j then 1 else 0)
    (g : Fin N → F) (hmul : ∀ k, ∑ r, φ r (X k) * g r = 0) (j : Fin N) :
    g j = 0 := by
  calc
    g j = ∑ r, (if j = r then 1 else 0) * g r := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ r, (∑ k, Cinv j k * φ r (X k)) * g r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hinv j r]
    _ = ∑ k, Cinv j k * (∑ r, φ r (X k) * g r) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hmul k, mul_zero]

/-- A left inverse on evaluation points proves linear independence. -/
lemma linearIndependent_of_eval_leftInverse {F : Type*} [Field F] {N : ℕ}
    (φ : Fin N → WGen F 4) (X : Fin N → Fin 4 → M2 F)
    (Cinv : Matrix (Fin N) (Fin N) F)
    (hinv : ∀ i j, ∑ k, Cinv i k * φ j (X k) = if i = j then 1 else 0) :
    LinearIndependent F φ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  apply zero_of_eval_leftInverse φ X Cinv hinv g _ j
  intro k
  have h := congrArg (fun ψ : WGen F 4 => ψ (X k)) hg
  simpa only [MultilinearMap.sum_apply, _root_.smul_apply, zero_apply,
    smul_eq_mul, mul_comm] using h

/-- Expansion of `f_S` as its ten supported matrix words. -/
lemma eval4_fs_words {F : Type*} [Field F] (a b c d : M2 F) :
    Zpd.M2Deg4.evalP4 (fScoeff F) ![a,b,c,d] =
      Zpd.M2Deg4.word4 3 ![a,b,c,d] + Zpd.M2Deg4.word4 4 ![a,b,c,d] +
      Zpd.M2Deg4.word4 6 ![a,b,c,d] + Zpd.M2Deg4.word4 7 ![a,b,c,d] +
      Zpd.M2Deg4.word4 11 ![a,b,c,d] + Zpd.M2Deg4.word4 15 ![a,b,c,d] +
      Zpd.M2Deg4.word4 16 ![a,b,c,d] + Zpd.M2Deg4.word4 19 ![a,b,c,d] +
      Zpd.M2Deg4.word4 20 ![a,b,c,d] + Zpd.M2Deg4.word4 21 ![a,b,c,d] := by
  rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [fScoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num

/-- Expansion of `f_S'` as the `f_S` words plus its two perturbation words. -/
lemma eval4_fp_words {F : Type*} [Field F] (ω : F) (a b c d : M2 F) :
    Zpd.M2Deg4.evalP4 (fSprimecoeff F ω) ![a,b,c,d] =
      Zpd.M2Deg4.evalP4 (fScoeff F) ![a,b,c,d] +
      ω • Zpd.M2Deg4.word4 0 ![a,b,c,d] + ω • Zpd.M2Deg4.word4 8 ![a,b,c,d] := by
  rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [fSprimecoeff, fScoeff, eval4, Zpd.M2Deg4.evalP4,
    Zpd.M2Deg4.sum_fin24, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply,
    zero_mul, add_zero, zero_add, Matrix.vecCons]
  norm_num
  simp only [add_assoc, add_comm, add_left_comm]

/-- The `f_S` entry-evaluation matrix on `imageXF`. -/
noncomputable def fsEvalMat (F : Type*) [Field F] : Matrix (Fin 4) (Fin 4) F :=
  fun k r => entryForms F (fScoeff F) r (imageXF F k)

/-- The `f_S'` entry-evaluation matrix on `imageXF`. -/
noncomputable def fpEvalMat (F : Type*) [Field F] (ω : F) : Matrix (Fin 4) (Fin 4) F :=
  fun k r => entryForms F (fSprimecoeff F ω) r (imageXF F k)

/-- The four `f_S` evaluations are the rows of an invertible matrix. -/
lemma fsEvalMat_entries {F : Type*} [Field F] [CharP F 2] :
    fsEvalMat F = !![0,1,0,0; 0,0,1,0; 1,0,0,1; 0,0,0,1] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [fsEvalMat, imageXF, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply,
      Zpd.M2Paper.entryCoord, LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [eval4_fs_words]
  all_goals norm_num [Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, mE00, mE01, mE10,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq]
  all_goals reduce_mod_char!
  all_goals rfl

/-- The `f_S'` evaluations differ only in the lower-left entry. -/
lemma fpEvalMat_entries {F : Type*} [Field F] [CharP F 2] (ω : F) :
    fpEvalMat F ω = !![0,1,0,0; 0,0,1,0; ω+1,0,0,1; 0,0,0,1] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [fpEvalMat, imageXF, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply,
      Zpd.M2Paper.entryCoord, LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [eval4_fp_words, eval4_fs_words]
  all_goals norm_num [Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, mE00, mE01, mE10,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq]
  all_goals reduce_mod_char!
  all_goals try rfl
  have hs : (1 : F) + ω + ω = 1 := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  all_goals first | exact hs | exact add_comm 1 ω | rfl

/-- Left inverse of the `f_S` entry-evaluation matrix. -/
def fsInvTable (F : Type*) [Field F] : Matrix (Fin 4) (Fin 4) F :=
  !![0,0,1,1; 1,0,0,0; 0,1,0,0; 0,0,0,1]

/-- Left inverse of the `f_S'` entry-evaluation matrix. -/
def fpInvTable {F : Type*} [Field F] (ω : F) : Matrix (Fin 4) (Fin 4) F :=
  !![0,0,ω,ω; 1,0,0,0; 0,1,0,0; 0,0,0,1]

/-- The four `f_S` entry forms are independent. -/
lemma linearIndependent_entry_fs {F : Type*} [Field F] [CharP F 2] :
    LinearIndependent F (entryForms F (fScoeff F)) := by
  apply linearIndependent_of_eval_leftInverse _ (imageXF F) (fsInvTable F)
  intro i j
  change (∑ k, fsInvTable F i k * fsEvalMat F k j) = if i = j then 1 else 0
  rw [fsEvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [fsInvTable, Fin.sum_univ_four] <;>
    reduce_mod_char!

/-- The four `f_S'` entry forms are independent when `ω²+ω+1=0`. -/
lemma linearIndependent_entry_fp {F : Type*} [Field F] [CharP F 2]
    (ω : F) (hωroot : ω ^ 2 + ω + 1 = 0) :
    LinearIndependent F (entryForms F (fSprimecoeff F ω)) := by
  have hω1 : ω ^ 2 + ω = 1 := (CharTwo.add_eq_zero (R := F)).mp hωroot
  have hω : ω * (ω + 1) = 1 := by
    calc
      ω * (ω + 1) = ω ^ 2 + ω := by ring
      _ = 1 := hω1
  have hω' : (ω + 1) * ω = 1 := by rw [mul_comm, hω]
  apply linearIndependent_of_eval_leftInverse _ (imageXF F) (fpInvTable ω)
  intro i j
  change (∑ k, fpInvTable ω i k * fpEvalMat F ω k j) = if i = j then 1 else 0
  rw [fpEvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [fpInvTable, hω, hω', Fin.sum_univ_four] <;>
    reduce_mod_char!
  all_goals exact CharTwo.add_self_eq_zero _

/-- Four independent entry forms force `dim U_f = 4`. -/
lemma finrank_Uf_eq_four {F : Type*} [Field F] (α : P4c F)
    (hli : LinearIndependent F (entryForms F α)) : finrank F (Uf (coeffP4 α)) = 4 := by
  apply le_antisymm
  · rw [Uf_eq_range]
    calc finrank F (LinearMap.range (ufMap (coeffP4 α)))
        ≤ finrank F (M2 F →ₗ[F] F) := LinearMap.finrank_range_le _
      _ = 4 := by rw [Subspace.dual_finrank_eq, finrank_M2]
  · have hspan : finrank F (Submodule.span F (Set.range (entryForms F α))) = 4 := by
      rw [finrank_span_eq_card hli]
      exact Fintype.card_fin 4
    have hle : Submodule.span F (Set.range (entryForms F α)) ≤ Uf (coeffP4 α) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact entryForms_mem_Uf α r
    calc
      4 = finrank F (Submodule.span F (Set.range (entryForms F α))) := hspan.symm
      _ ≤ finrank F (Uf (coeffP4 α)) := Submodule.finrank_mono hle

/-- `dim U_{f_S}=4` in characteristic two. -/
lemma finrank_Uf_fs {F : Type*} [Field F] [CharP F 2] :
    finrank F (Uf (coeffP4 (fScoeff F))) = 4 :=
  finrank_Uf_eq_four _ linearIndependent_entry_fs

/-- `dim U_{f_S'}=4` when `ω` is the specified nontrivial cube root. -/
lemma finrank_Uf_fp {F : Type*} [Field F] [CharP F 2]
    (ω : F) (hωroot : ω ^ 2 + ω + 1 = 0) :
    finrank F (Uf (coeffP4 (fSprimecoeff F ω))) = 4 :=
  finrank_Uf_eq_four _ (linearIndependent_entry_fp ω hωroot)

end Zpd.FzpdM2.ExamplesF4
