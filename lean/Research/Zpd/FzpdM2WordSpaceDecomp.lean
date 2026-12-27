import Research.Zpd.FzpdM2WordSpaceBasis

/-!
# Decomposition of the degree-three word space

This module identifies the word space with the universal-zero coannihilator and proves `paper_word_space`.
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

/-- The six traceless matrix families, mapped to their word contractions. -/
noncomputable def w2Map (F : Type*) [Field F] :
    (Fin 6 → Sl2 F) →ₗ[F] WGen F 3 where
  toFun S := ∑ i : Fin 6, (traceMulLM (S i).1).compMultilinearMap
    (wordMap (F := F) (Zpd.w i))
  map_add' S T := by
    apply MultilinearMap.ext
    intro x
    change (∑ i : Fin 6, traceM (((S i).1 + (T i).1) * wordMap (F := F) (Zpd.w i) x)) =
      (∑ i : Fin 6, traceM ((S i).1 * wordMap (F := F) (Zpd.w i) x)) +
        ∑ i : Fin 6, traceM ((T i).1 * wordMap (F := F) (Zpd.w i) x)
    simp only [Matrix.add_mul, Zpd.FZPDM2.PaperDeg3.traceM_add, Finset.sum_add_distrib]
  map_smul' c S := by
    apply MultilinearMap.ext
    intro x
    change (∑ i : Fin 6, traceM ((c • (S i).1) * wordMap (F := F) (Zpd.w i) x)) =
      c • ∑ i : Fin 6, traceM ((S i).1 * wordMap (F := F) (Zpd.w i) x)
    simp only [Matrix.smul_mul, Zpd.FZPDM2.PaperDeg3.traceM_smul, smul_eq_mul,
      Finset.mul_sum]

/-- Evaluation of the six-family contraction map. -/
@[simp] lemma w2Map_apply (S : Fin 6 → Sl2 F) (x : Fin 3 → M2 F) :
    w2Map F S x = ∑ i : Fin 6, traceM ((S i).1 * wordMap (F := F) (Zpd.w i) x) := rfl

/-- `W₂` is exactly the range of the six-family contraction map. -/
lemma w2space_eq_range_w2Map : W2space F = LinearMap.range (w2Map F) := by
  apply le_antisymm
  · rw [W2space, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    let S : Fin 6 → Sl2 F := fun i => if i = p.1 then p.2 else 0
    refine ⟨S, ?_⟩
    apply MultilinearMap.ext
    intro x
    simp only [w2Map_apply, MultilinearMap.sum_apply, S]
    rw [Finset.sum_eq_single p.1]
    · norm_num [traceMulLM]
    · intro i _ hi
      norm_num [hi, traceMulLM, traceM]
    · intro hp
      exact False.elim (hp (Finset.mem_univ _))
  · rintro _ ⟨S, rfl⟩
    change (∑ i : Fin 6, (traceMulLM (S i).1).compMultilinearMap
      (wordMap (F := F) (Zpd.w i))) ∈ W2space F
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span ⟨⟨i, S i⟩, rfl⟩

/-- The domain of the six-family contraction map has dimension eighteen. -/
lemma finrank_w2Domain : finrank F (Fin 6 → Sl2 F) = 18 := by
  rw [Module.finrank_pi_fintype]
  simp only [Fin.sum_univ_six, Zpd.FZPDM2.PaperDeg3.finrank_traceKer]

/-- The traceless matrices in the tail certificate really have trace zero. -/
lemma decS_trace (i : Fin 18) :
    traceM (matZ (F := F) (decSrows.getD (i.val + 2) [])) = 0 := by
  rw [matZ_trace (F := F)]
  fin_cases i <;> norm_num [decSrows]

/-- Every tail form belongs to `W₂`. -/
lemma decTail_mem_W2 (i : Fin 18) : decTail (F := F) i ∈ W2space F := by
  exact Submodule.subset_span ⟨⟨fin6OfNat (listNatGet decWiNat (i.val + 2)),
    ⟨matZ (decSrows.getD (i.val + 2) []), decS_trace i⟩⟩, rfl⟩

/-- The tail span is contained in `W₂`. -/
lemma decTailSpan_le_W2 :
    Submodule.span F (Set.range (decTail (F := F))) ≤ W2space F := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact decTail_mem_W2 i

/-- `W₂` has dimension eighteen. -/
lemma finrank_W2space (h2 : (2 : F) ≠ 0) : finrank F (W2space F) = 18 := by
  have hle : finrank F (W2space F) ≤ 18 := by
    rw [w2space_eq_range_w2Map, ← finrank_w2Domain (F := F)]
    exact LinearMap.finrank_range_le (w2Map F)
  have hge : 18 ≤ finrank F (W2space F) := by
    rw [← finrank_decTailSpan h2]
    exact Submodule.finrank_mono decTailSpan_le_W2
  exact Nat.le_antisymm hle hge

/-- The tail forms span `W₂`. -/
lemma decTailSpan_eq_W2space (h2 : (2 : F) ≠ 0) :
    Submodule.span F (Set.range (decTail (F := F))) = W2space F := by
  apply Submodule.eq_of_le_of_finrank_eq decTailSpan_le_W2
  rw [finrank_decTailSpan h2, finrank_W2space h2]

/-- The zeroth decomposition form is `T₊`. -/
lemma decForm_zero : decForm (F := F) 0 = TplusForm := by
  norm_num [decForm, listNatGet, decType, decWiNat, fin6OfNat,
    TplusForm, wordForm3, Zpd.w_zero, Zpd.pv1]

/-- The first decomposition form is `T₋`. -/
lemma decForm_one : decForm (F := F) 1 = TminusForm := by
  norm_num [decForm, listNatGet, decType, decWiNat, fin6OfNat,
    TminusForm, wordForm3, Zpd.w_one, Zpd.pv2]

/-- Every decomposition form belongs to the word space. -/
lemma decFamily_mem_wordSpace (j : Fin 20) : decFamily (F := F) j ∈ WordSpace3 F := by
  by_cases h : listNatGet decType j.val = 0
  · simp only [decFamily, decForm, h, if_pos]
    exact Submodule.subset_span ⟨⟨fin6OfNat (listNatGet decWiNat j.val),
      traceLM F⟩, rfl⟩
  · simp only [decFamily, decForm, h, if_neg]
    exact Submodule.subset_span ⟨⟨fin6OfNat (listNatGet decWiNat j.val),
      traceMulLM (matZ (decSrows.getD j.val []))⟩, rfl⟩

/-- The decomposition family spans the word space. -/
lemma decFamilySpan_eq_wordSpace (h2 : (2 : F) ≠ 0) :
    Submodule.span F (Set.range (decFamily (F := F))) = WordSpace3 F := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact decFamily_mem_wordSpace j
  · rw [finrank_decFamilySpan h2, finrank_wordSpace]

/-- The decomposition span splits into the two trace forms and the eighteen
traceless forms. -/
lemma decFamilySpan_eq_sup :
    Submodule.span F (Set.range (decFamily (F := F))) =
      Submodule.span F {TplusForm, TminusForm} ⊔
        Submodule.span F (Set.range (decTail (F := F))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change decForm (F := F) 0 ∈ _
      rw [decForm_zero]
      exact Submodule.mem_sup_left (Submodule.subset_span (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or]))
    · change decForm (F := F) 1 ∈ _
      rw [decForm_one]
      exact Submodule.mem_sup_left (Submodule.subset_span (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true]))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨0, decTail_eq_decForm 0⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, decTail_eq_decForm 1⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨2, decTail_eq_decForm 2⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨3, decTail_eq_decForm 3⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨4, decTail_eq_decForm 4⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨5, decTail_eq_decForm 5⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨6, decTail_eq_decForm 6⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨7, decTail_eq_decForm 7⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨8, decTail_eq_decForm 8⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨9, decTail_eq_decForm 9⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨10, decTail_eq_decForm 10⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨11, decTail_eq_decForm 11⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨12, decTail_eq_decForm 12⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨13, decTail_eq_decForm 13⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨14, decTail_eq_decForm 14⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨15, decTail_eq_decForm 15⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨16, decTail_eq_decForm 16⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨17, decTail_eq_decForm 17⟩)
  · apply sup_le
    · rw [Submodule.span_le]
      intro φ hφ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
      rcases hφ with rfl | rfl
      · rw [← decForm_zero]
        exact Submodule.subset_span ⟨0, rfl⟩
      · rw [← decForm_one]
        exact Submodule.subset_span ⟨1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [decTail_eq_decForm]
      exact Submodule.subset_span ⟨decTailIndex i, rfl⟩

/-- The word space has the stated odd-characteristic decomposition. -/
lemma wordSpace_decomposition (h2 : (2 : F) ≠ 0) :
    WordSpace3 F = Submodule.span F {TplusForm, TminusForm} ⊔ W2space F := by
  rw [← decFamilySpan_eq_wordSpace h2, decFamilySpan_eq_sup, decTailSpan_eq_W2space h2]

end Zpd.FzpdM2.WordSpace

namespace Zpd.FzpdM2.WordSpace

open Zpd.FzpdM2
open Zpd.FzpdM2.WordSpaceData
open Zpd.FzpdM2.TheoremB

variable {F : Type*} [Field F]

/-- A sparse column with a proof that its index is below 44. -/
lemma uzMrow_cast_of_lt (i : Fin 44) (j : Nat) (hj : j < 44) :
    (rowGet uzMrows i.val j : F) = pureCoord (listNatGet uzCols j) (uzTriple i.val) := by
  let jf : Fin 44 := ⟨j, hj⟩
  exact uzMrow_cast i jf

/-- Every sparse certificate column index is in range. -/
def uzSuppValid : Bool := allFin 44 (fun k =>
  (uzSupp.getD k.val []).all (fun p => decide (p.1 < 44)))

/-- The sparse-index validity check reduces to true. -/
theorem uzSuppValid_true : uzSuppValid = true := by rfl

/-- Soundness of the sparse-index validity check. -/
lemma uzSupp_col_lt (k : Fin 44) (p : Nat × Int)
    (hp : p ∈ uzSupp.getD k.val []) : p.1 < 44 := by
  have h := (allFin_true_iff 44 (fun k =>
    (uzSupp.getD k.val []).all (fun p => decide (p.1 < 44)))).mp uzSuppValid_true k
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

/-- The multilinear form which separates one universal-zero evaluation from
all the others. -/
noncomputable def sepForm (k : Fin 44) : WGen F 3 :=
  (uzSupp.getD k.val []).foldr
    (fun p acc => (p.2 : F) • pureCoord (listNatGet uzCols p.1) + acc) 0

/-- Evaluation of a sparse coefficient list on a universal-zero triple. -/
lemma sepForm_eval_list (l : List (Nat × Int)) (hl : ∀ p ∈ l, p.1 < 44)
    (i : Fin 44) :
    (l.foldr (fun p acc => (p.2 : F) • pureCoord (listNatGet uzCols p.1) + acc) 0)
        (uzTriple i.val) =
      l.foldr (fun p acc => (p.2 : F) * (rowGet uzMrows i.val p.1 : F) + acc) 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      have hp : p.1 < 44 := hl p List.mem_cons_self
      have hl' : ∀ q ∈ l, q.1 < 44 := by
        intro q hq
        exact hl q (List.mem_cons_of_mem p hq)
      simp only [List.foldr_cons, MultilinearMap.add_apply,
        MultilinearMap.smul_apply, ← uzMrow_cast_of_lt i p.1 hp,
        smul_eq_mul, ih hl']

/-- Evaluation of a separating form is its sparse integer pairing. -/
lemma sepForm_eval_rowDot (k i : Fin 44) :
    sepForm (F := F) k (uzTriple i.val) = (uzSupp.getD k.val []).foldr
      (fun p acc => (p.2 : F) * (rowGet uzMrows i.val p.1 : F) + acc) 0 := by
  exact sepForm_eval_list (uzSupp.getD k.val []) (fun p hp => uzSupp_col_lt k p hp) i

/-- The separating form has the prescribed diagonal evaluation. -/
lemma sepForm_uz (k i : Fin 44) :
    sepForm (F := F) k (uzTriple i.val) =
      if i = k then (uzDs.getD k.val 0 : F) else 0 :=
  (sepForm_eval_rowDot k i).trans (uz_separation k i)

/-- Every diagonal separator value is nonzero outside characteristics two
and three. -/
lemma uzD_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (k : Fin 44) :
    (uzDs.getD k.val 0 : F) ≠ 0 := by
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = (2 : F) ^ 4 by norm_num]
    exact pow_ne_zero 4 h2
  have h8 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = (2 : F) ^ 3 by norm_num]
    exact pow_ne_zero 3 h2
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = (2 : F) ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have h48 : (48 : F) ≠ 0 := by
    rw [show (48 : F) = (2 : F) ^ 4 * (3 : F) by norm_num]
    exact mul_ne_zero (pow_ne_zero 4 h2) h3
  have h24 : (24 : F) ≠ 0 := by
    rw [show (24 : F) = (2 : F) ^ 3 * (3 : F) by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h2) h3
  have h12 : (12 : F) ≠ 0 := by
    rw [show (12 : F) = (2 : F) ^ 2 * (3 : F) by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) h3
  fin_cases k <;> norm_num [uzDs, h16, h8, h4, h48, h24, h12, h2, h3]

/-- The 44 evaluation functionals at universal-zero triples are independent. -/
lemma uzEval_independent (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    LinearIndependent F (fun i : Fin 44 => evAt (uzTriple (F := F) i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hk := congrArg (fun ψ : Module.Dual F (WGen F 3) => ψ (sepForm k)) hg
  have hk0 : g k * (uzDs.getD k.val 0 : F) = 0 := by
    calc
      g k * (uzDs.getD k.val 0 : F) =
          ∑ i : Fin 44, g i * (if i = k then (uzDs.getD k.val 0 : F) else 0) := by
        symm
        rw [Finset.sum_eq_single k]
        · simp only [ite_true]
        · intro j _ hj
          simp only [if_neg hj, mul_zero]
        · intro hk'
          exact False.elim (hk' (Finset.mem_univ k))
      _ = ∑ i : Fin 44, g i * sepForm k (uzTriple i.val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sepForm_uz]
      _ = 0 := by
        simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          evAt_apply, smul_eq_mul] using hk
  exact (mul_eq_zero.mp hk0).resolve_right (uzD_ne_zero h2 h3 k)

/-- The span of the 44 universal-zero evaluation functionals. -/
noncomputable def uzSpan : Submodule F (Module.Dual F (WGen F 3)) :=
  Submodule.span F (Set.range (fun i : Fin 44 => evAt (uzTriple (F := F) i.val)))

/-- The universal-zero evaluation span has dimension 44. -/
lemma finrank_uzSpan (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    finrank F (uzSpan (F := F)) = 44 := by
  rw [uzSpan, finrank_span_eq_card (uzEval_independent h2 h3)]
  rfl

/-- `V₂` is contained in the coannihilator of the 44 evaluations. -/
lemma V2sub_le_dualCoann_uzSpan :
    V2sub F ≤ (uzSpan (F := F)).dualCoannihilator := by
  intro φ hφ
  rw [mem_V2sub] at hφ
  rw [Submodule.mem_dualCoannihilator]
  intro ψ hψ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨i, rfl⟩
    apply hφ (uzTriple i.val)
    intro wi
    exact uz_word_zero i wi
  · simp only [LinearMap.zero_apply]
  · intro a b _ _ ha hb
    simp only [LinearMap.add_apply, ha, hb, add_zero]
  · intro c a _ ha
    simp only [LinearMap.smul_apply, ha, smul_zero]

/-- The coannihilator of the 44 evaluations has dimension twenty. -/
lemma finrank_dualCoann_uzSpan (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    finrank F (uzSpan (F := F)).dualCoannihilator = 20 := by
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq (uzSpan (F := F))
  rw [finrank_uzSpan h2 h3, finrank_WGen] at hdim
  apply Nat.add_left_cancel (n := 44)
  calc
    44 + finrank F (uzSpan (F := F)).dualCoannihilator = 64 := hdim
    _ = 44 + 20 := by norm_num

/-- `V₂` has dimension at most twenty. -/
lemma finrank_V2sub_le (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    finrank F (V2sub F) ≤ 20 := by
  rw [← finrank_dualCoann_uzSpan h2 h3]
  exact Submodule.finrank_mono V2sub_le_dualCoann_uzSpan

/-- Every word contraction annihilates every universal-zero triple. -/
lemma wordSpace_le_V2sub : WordSpace3 F ≤ V2sub F := by
  rw [WordSpace3, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  change p.2.compMultilinearMap (wordMap (F := F) (Zpd.w p.1)) ∈ V2sub F
  rw [mem_V2sub]
  intro x hx
  simp only [LinearMap.compMultilinearMap_apply, wordMap_apply_wordEval, hx p.1, map_zero]

/-- The annihilator of all universal-zero triples is exactly the word space. -/
lemma V2sub_eq_wordSpace (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    V2sub F = WordSpace3 F := by
  symm
  apply Submodule.eq_of_le_of_finrank_le wordSpace_le_V2sub
  rw [finrank_wordSpace]
  exact finrank_V2sub_le h2 h3

/-- The complete word-space lemma from the paper. -/
theorem paper_word_space : Statement_word_space := by
  intro F _
  refine ⟨finrank_wordSpace, ?_, ?_⟩
  · intro hchar2
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_charP2 hchar2
    exact ⟨wordSpace_decomposition h2, finrank_W2space h2⟩
  · rintro ⟨hchar2, hchar3⟩
    exact V2sub_eq_wordSpace (two_ne_zero_of_not_charP2 hchar2)
      (three_ne_zero_of_not_charP3 hchar3)

end Zpd.FzpdM2.WordSpace

/- Axiom audit for every declaration introduced by this module. -/
#print axioms Zpd.FzpdM2.WordSpace.w2Map
#print axioms Zpd.FzpdM2.WordSpace.w2Map_apply
#print axioms Zpd.FzpdM2.WordSpace.w2space_eq_range_w2Map
#print axioms Zpd.FzpdM2.WordSpace.finrank_w2Domain
#print axioms Zpd.FzpdM2.WordSpace.decS_trace
#print axioms Zpd.FzpdM2.WordSpace.decTail_mem_W2
#print axioms Zpd.FzpdM2.WordSpace.decTailSpan_le_W2
#print axioms Zpd.FzpdM2.WordSpace.finrank_W2space
#print axioms Zpd.FzpdM2.WordSpace.decTailSpan_eq_W2space
#print axioms Zpd.FzpdM2.WordSpace.decForm_zero
#print axioms Zpd.FzpdM2.WordSpace.decForm_one
#print axioms Zpd.FzpdM2.WordSpace.decFamily_mem_wordSpace
#print axioms Zpd.FzpdM2.WordSpace.decFamilySpan_eq_wordSpace
#print axioms Zpd.FzpdM2.WordSpace.decFamilySpan_eq_sup
#print axioms Zpd.FzpdM2.WordSpace.wordSpace_decomposition
#print axioms Zpd.FzpdM2.WordSpace.uzMrow_cast_of_lt
#print axioms Zpd.FzpdM2.WordSpace.uzSuppValid
#print axioms Zpd.FzpdM2.WordSpace.uzSuppValid_true
#print axioms Zpd.FzpdM2.WordSpace.uzSupp_col_lt
#print axioms Zpd.FzpdM2.WordSpace.sepForm
#print axioms Zpd.FzpdM2.WordSpace.sepForm_eval_list
#print axioms Zpd.FzpdM2.WordSpace.sepForm_eval_rowDot
#print axioms Zpd.FzpdM2.WordSpace.sepForm_uz
#print axioms Zpd.FzpdM2.WordSpace.uzD_ne_zero
#print axioms Zpd.FzpdM2.WordSpace.uzEval_independent
#print axioms Zpd.FzpdM2.WordSpace.uzSpan
#print axioms Zpd.FzpdM2.WordSpace.finrank_uzSpan
#print axioms Zpd.FzpdM2.WordSpace.V2sub_le_dualCoann_uzSpan
#print axioms Zpd.FzpdM2.WordSpace.finrank_dualCoann_uzSpan
#print axioms Zpd.FzpdM2.WordSpace.finrank_V2sub_le
#print axioms Zpd.FzpdM2.WordSpace.wordSpace_le_V2sub
#print axioms Zpd.FzpdM2.WordSpace.V2sub_eq_wordSpace
#print axioms Zpd.FzpdM2.WordSpace.paper_word_space
