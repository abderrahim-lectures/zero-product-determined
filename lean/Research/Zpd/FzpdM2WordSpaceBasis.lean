import Research.Zpd.FzpdM2WordSpaceCert

/-!
# Bases for the word space and its traceless part

The selected word contractions and decomposition forms are shown to span the
relevant spaces.  Dimension comparisons then give the odd-characteristic
decomposition without a large coordinate calculation.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.WordSpace

open Zpd.FzpdM2
open Zpd.FzpdM2.WordSpaceData
open Zpd.FzpdM2.TheoremB

variable {F : Type*} [Field F]

/-- The twenty selected word contractions. -/
noncomputable def wordFamily (k : Fin 20) : WGen F 3 :=
  entryForm (fin6OfNat (listNatGet wordWiNat k.val))
    (fin4OfNat (listNatGet wordRNat k.val))

/-- The twenty forms in the odd-characteristic decomposition. -/
noncomputable def decFamily (j : Fin 20) : WGen F 3 := decForm j.val

/-- Index the last eighteen decomposition forms within `Fin 20`. -/
def decTailIndex (i : Fin 18) : Fin 20 :=
  ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩

/-- The eighteen traceless decomposition forms. -/
noncomputable def decTail (i : Fin 18) : WGen F 3 :=
  (traceMulLM (matZ (decSrows.getD (i.val + 2) []))).compMultilinearMap
    (wordMap (F := F) (Zpd.w (fin6OfNat (listNatGet decWiNat (i.val + 2)))))

/-- The flattened-index map is the inverse product equivalence on `Fin 4`. -/
lemma entryOfNat_fin4 (r : Fin 4) :
    entryOfNat r.val = finProdFinEquiv.symm r := by
  unfold entryOfNat
  have hfin : fin4OfNat r.val = r := by
    apply Fin.eq_of_val_eq
    exact Nat.mod_eq_of_lt r.isLt
  rw [hfin]

/-- Coordinates in the matrix standard basis are the matrix entries. -/
lemma stdBasis_repr (X : M2 F) (p : Fin 2 × Fin 2) :
    (Matrix.stdBasis F (Fin 2) (Fin 2)).repr X p = X p.1 p.2 := by
  norm_num [Matrix.stdBasis]

/-- Every matrix is the sum of its four coordinates in the standard basis. -/
lemma expand_matrix (X : M2 F) :
    X = ∑ r : Fin 4, X (entryOfNat r.val).1 (entryOfNat r.val).2 •
      Matrix.stdBasis F (Fin 2) (Fin 2) (entryOfNat r.val) := by
  conv_lhs => rw [← (Matrix.stdBasis F (Fin 2) (Fin 2)).sum_repr X]
  simpa only [entryOfNat_fin4, stdBasis_repr] using
    (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin 2 × Fin 2 =>
      ((Matrix.stdBasis F (Fin 2) (Fin 2)).repr X p) •
        (Matrix.stdBasis F (Fin 2) (Fin 2) p))).symm

/-- Expansion of an arbitrary matrix functional against one word. -/
lemma comp_wordMap_eq_sum (τ : M2 F →ₗ[F] F) (wi : Fin 6) :
    τ.compMultilinearMap (wordMap (F := F) (Zpd.w wi)) =
      ∑ r : Fin 4, (τ (Matrix.stdBasis F (Fin 2) (Fin 2) (entryOfNat r.val))) •
        entryForm wi r := by
  apply MultilinearMap.ext
  intro x
  have h := congrArg τ (expand_matrix (wordMap (F := F) (Zpd.w wi) x))
  simpa only [map_sum, map_smul, MultilinearMap.sum_apply,
    MultilinearMap.smul_apply, entryForm, LinearMap.compMultilinearMap_apply,
    Matrix.entryLinearMap_apply, smul_eq_mul, mul_comm] using h

/-- Trace equality for the cyclic words `w₂` and `w₀`. -/
lemma trace_w20 (x : Fin 3 → M2 F) :
    traceM (Zpd.wordEval F (Zpd.w 2) x) = traceM (Zpd.wordEval F (Zpd.w 0) x) := by
  simp only [Zpd.w_two, Zpd.w_zero, Zpd.wordEval, Zpd.pv3_0, Zpd.pv3_1,
    Zpd.pv3_2, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2]
  exact Zpd.FZPDM2.PaperDeg3.traceM_cyclic (x 2) (x 0) (x 1)

/-- Trace equality for the cyclic words `w₃` and `w₁`. -/
lemma trace_w31 (x : Fin 3 → M2 F) :
    traceM (Zpd.wordEval F (Zpd.w 3) x) = traceM (Zpd.wordEval F (Zpd.w 1) x) := by
  simp only [Zpd.w_three, Zpd.w_one, Zpd.wordEval, Zpd.pv4_0, Zpd.pv4_1,
    Zpd.pv4_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2]
  exact Zpd.FZPDM2.PaperDeg3.traceM_cyclic2 (x 2) (x 1) (x 0)

/-- Trace equality for the cyclic words `w₄` and `w₀`. -/
lemma trace_w40 (x : Fin 3 → M2 F) :
    traceM (Zpd.wordEval F (Zpd.w 4) x) = traceM (Zpd.wordEval F (Zpd.w 0) x) := by
  simp only [Zpd.w_four, Zpd.w_zero, Zpd.wordEval, Zpd.pv5_0, Zpd.pv5_1,
    Zpd.pv5_2, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2]
  exact Zpd.FZPDM2.PaperDeg3.traceM_cyclic2 (x 1) (x 2) (x 0)

/-- Trace equality for the cyclic words `w₅` and `w₁`. -/
lemma trace_w51 (x : Fin 3 → M2 F) :
    traceM (Zpd.wordEval F (Zpd.w 5) x) = traceM (Zpd.wordEval F (Zpd.w 1) x) := by
  simp only [Zpd.w_five, Zpd.w_one, Zpd.wordEval, Zpd.pv6_0, Zpd.pv6_1,
    Zpd.pv6_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2]
  exact Zpd.FZPDM2.PaperDeg3.traceM_cyclic (x 1) (x 0) (x 2)

/-- The omitted `(w₂, entry 3)` contraction is in the selected span. -/
lemma entryForm_missing_two : entryForm (F := F) 2 3 =
    entryForm 0 0 + entryForm 0 3 - entryForm 2 0 := by
  apply MultilinearMap.ext
  intro x
  simp only [entryForm_apply, MultilinearMap.add_apply, MultilinearMap.sub_apply]
  change Zpd.wordEval F (Zpd.w 2) x 1 1 =
    Zpd.wordEval F (Zpd.w 0) x 0 0 + Zpd.wordEval F (Zpd.w 0) x 1 1 -
      Zpd.wordEval F (Zpd.w 2) x 0 0
  have h := trace_w20 x
  simp only [traceM] at h ⊢
  linear_combination h

/-- The omitted `(w₃, entry 3)` contraction is in the selected span. -/
lemma entryForm_missing_three : entryForm (F := F) 3 3 =
    entryForm 1 0 + entryForm 1 3 - entryForm 3 0 := by
  apply MultilinearMap.ext
  intro x
  simp only [entryForm_apply, MultilinearMap.add_apply, MultilinearMap.sub_apply]
  change Zpd.wordEval F (Zpd.w 3) x 1 1 =
    Zpd.wordEval F (Zpd.w 1) x 0 0 + Zpd.wordEval F (Zpd.w 1) x 1 1 -
      Zpd.wordEval F (Zpd.w 3) x 0 0
  have h := trace_w31 x
  simp only [traceM] at h ⊢
  linear_combination h

/-- The omitted `(w₄, entry 3)` contraction is in the selected span. -/
lemma entryForm_missing_four : entryForm (F := F) 4 3 =
    entryForm 0 0 + entryForm 0 3 - entryForm 4 0 := by
  apply MultilinearMap.ext
  intro x
  simp only [entryForm_apply, MultilinearMap.add_apply, MultilinearMap.sub_apply]
  change Zpd.wordEval F (Zpd.w 4) x 1 1 =
    Zpd.wordEval F (Zpd.w 0) x 0 0 + Zpd.wordEval F (Zpd.w 0) x 1 1 -
      Zpd.wordEval F (Zpd.w 4) x 0 0
  have h := trace_w40 x
  simp only [traceM] at h ⊢
  linear_combination h

/-- The omitted `(w₅, entry 3)` contraction is in the selected span. -/
lemma entryForm_missing_five : entryForm (F := F) 5 3 =
    entryForm 1 0 + entryForm 1 3 - entryForm 5 0 := by
  apply MultilinearMap.ext
  intro x
  simp only [entryForm_apply, MultilinearMap.add_apply, MultilinearMap.sub_apply]
  change Zpd.wordEval F (Zpd.w 5) x 1 1 =
    Zpd.wordEval F (Zpd.w 1) x 0 0 + Zpd.wordEval F (Zpd.w 1) x 1 1 -
      Zpd.wordEval F (Zpd.w 5) x 0 0
  have h := trace_w51 x
  simp only [traceM] at h ⊢
  linear_combination h

/-- Every one of the twenty-four entry contractions belongs to the selected
twenty-element span. -/
lemma entryForm_mem_wordFamilySpan (wi : Fin 6) (r : Fin 4) :
    entryForm (F := F) wi r ∈ Submodule.span F (Set.range (wordFamily (F := F))) := by
  fin_cases wi <;> fin_cases r
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩
  · exact Submodule.subset_span ⟨3, rfl⟩
  · exact Submodule.subset_span ⟨4, rfl⟩
  · exact Submodule.subset_span ⟨5, rfl⟩
  · exact Submodule.subset_span ⟨6, rfl⟩
  · exact Submodule.subset_span ⟨7, rfl⟩
  · exact Submodule.subset_span ⟨8, rfl⟩
  · exact Submodule.subset_span ⟨9, rfl⟩
  · exact Submodule.subset_span ⟨10, rfl⟩
  · change entryForm (F := F) 2 3 ∈ _
    rw [entryForm_missing_two]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩))
      (Submodule.subset_span ⟨8, rfl⟩)
  · exact Submodule.subset_span ⟨11, rfl⟩
  · exact Submodule.subset_span ⟨12, rfl⟩
  · exact Submodule.subset_span ⟨13, rfl⟩
  · change entryForm (F := F) 3 3 ∈ _
    rw [entryForm_missing_three]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨4, rfl⟩) (Submodule.subset_span ⟨7, rfl⟩))
      (Submodule.subset_span ⟨11, rfl⟩)
  · exact Submodule.subset_span ⟨14, rfl⟩
  · exact Submodule.subset_span ⟨15, rfl⟩
  · exact Submodule.subset_span ⟨16, rfl⟩
  · change entryForm (F := F) 4 3 ∈ _
    rw [entryForm_missing_four]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩))
      (Submodule.subset_span ⟨14, rfl⟩)
  · exact Submodule.subset_span ⟨17, rfl⟩
  · exact Submodule.subset_span ⟨18, rfl⟩
  · exact Submodule.subset_span ⟨19, rfl⟩
  · change entryForm (F := F) 5 3 ∈ _
    rw [entryForm_missing_five]
    exact Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨4, rfl⟩) (Submodule.subset_span ⟨7, rfl⟩))
      (Submodule.subset_span ⟨17, rfl⟩)

/-- The selected twenty contractions span the whole word space. -/
lemma wordSpace_eq_span_wordFamily :
    WordSpace3 F = Submodule.span F (Set.range (wordFamily (F := F))) := by
  apply le_antisymm
  · rw [WordSpace3, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    change p.2.compMultilinearMap (wordMap (F := F) (Zpd.w p.1)) ∈
      Submodule.span F (Set.range (wordFamily (F := F)))
    rw [comp_wordMap_eq_sum]
    apply Submodule.sum_mem
    intro r _
    exact Submodule.smul_mem _ _ (entryForm_mem_wordFamilySpan p.1 r)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨fin6OfNat (listNatGet wordWiNat k.val),
      Matrix.entryLinearMap F F
        (entryOfNat (fin4OfNat (listNatGet wordRNat k.val)).val).1
        (entryOfNat (fin4OfNat (listNatGet wordRNat k.val)).val).2⟩, rfl⟩

/-- The selected family is independent in its packaged form. -/
lemma wordFamily_ind : LinearIndependent F (wordFamily (F := F)) :=
  wordFamily_independent

/-- The word space has dimension twenty over every field. -/
lemma finrank_wordSpace : finrank F (WordSpace3 F) = 20 := by
  rw [wordSpace_eq_span_wordFamily, finrank_span_eq_card wordFamily_ind]
  rfl

/-- The tail forms agree with the last eighteen decomposition forms. -/
lemma decTail_eq_decFamily (i : Fin 18) :
    decTail (F := F) i = decFamily (decTailIndex i) := by
  fin_cases i <;> rfl

/-- The tail forms agree directly with `decForm` at shifted indices. -/
lemma decTail_eq_decForm (i : Fin 18) :
    decTail (F := F) i = decForm (decTailIndex i).val := decTail_eq_decFamily i

/-- The eighteen traceless forms are independent when `2 ≠ 0`. -/
lemma decTail_ind (h2 : (2 : F) ≠ 0) :
    LinearIndependent F (decTail (F := F)) := by
  have h := (decFamily_independent (F := F) h2).comp decTailIndex (by
    intro a b hab
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val hab))
  simpa only [Function.comp_def, ← decTail_eq_decForm] using h

/-- The selected decomposition family has a twenty-dimensional span. -/
lemma finrank_decFamilySpan (h2 : (2 : F) ≠ 0) :
    finrank F (Submodule.span F (Set.range (decFamily (F := F)))) = 20 := by
  change finrank F (Submodule.span F (Set.range (fun j : Fin 20 => decForm j.val))) = 20
  simpa only [Fintype.card_fin] using
    (finrank_span_eq_card (decFamily_independent (F := F) h2))

/-- The traceless decomposition family has an eighteen-dimensional span. -/
lemma finrank_decTailSpan (h2 : (2 : F) ≠ 0) :
    finrank F (Submodule.span F (Set.range (decTail (F := F)))) = 18 := by
  simpa only [Fintype.card_fin] using (finrank_span_eq_card (decTail_ind h2))

end Zpd.FzpdM2.WordSpace

namespace Zpd.FzpdM2.WordSpace

open Zpd.FzpdM2
open Zpd.FzpdM2.WordSpaceData
open Zpd.FzpdM2.TheoremB

variable {F : Type*} [Field F]


/- Axiom audit for every declaration introduced by this module. -/
#print axioms Zpd.FzpdM2.WordSpace.wordFamily
#print axioms Zpd.FzpdM2.WordSpace.decFamily
#print axioms Zpd.FzpdM2.WordSpace.decTailIndex
#print axioms Zpd.FzpdM2.WordSpace.decTail
#print axioms Zpd.FzpdM2.WordSpace.entryOfNat_fin4
#print axioms Zpd.FzpdM2.WordSpace.stdBasis_repr
#print axioms Zpd.FzpdM2.WordSpace.expand_matrix
#print axioms Zpd.FzpdM2.WordSpace.comp_wordMap_eq_sum
#print axioms Zpd.FzpdM2.WordSpace.trace_w20
#print axioms Zpd.FzpdM2.WordSpace.trace_w31
#print axioms Zpd.FzpdM2.WordSpace.trace_w40
#print axioms Zpd.FzpdM2.WordSpace.trace_w51
#print axioms Zpd.FzpdM2.WordSpace.entryForm_missing_two
#print axioms Zpd.FzpdM2.WordSpace.entryForm_missing_three
#print axioms Zpd.FzpdM2.WordSpace.entryForm_missing_four
#print axioms Zpd.FzpdM2.WordSpace.entryForm_missing_five
#print axioms Zpd.FzpdM2.WordSpace.entryForm_mem_wordFamilySpan
#print axioms Zpd.FzpdM2.WordSpace.wordSpace_eq_span_wordFamily
#print axioms Zpd.FzpdM2.WordSpace.wordFamily_ind
#print axioms Zpd.FzpdM2.WordSpace.finrank_wordSpace
#print axioms Zpd.FzpdM2.WordSpace.decTail_eq_decFamily
#print axioms Zpd.FzpdM2.WordSpace.decTail_eq_decForm
#print axioms Zpd.FzpdM2.WordSpace.decTail_ind
#print axioms Zpd.FzpdM2.WordSpace.finrank_decFamilySpan
#print axioms Zpd.FzpdM2.WordSpace.finrank_decTailSpan
