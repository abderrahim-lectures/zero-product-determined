import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2SwarmBridge
import Research.Zpd.FzpdM2DiagSlices
import Research.Zpd.FzpdM2Intersection
import Research.Zpd.ZeroTrace

/-!
# Characteristic-two degree-three assembly

This file isolates the field-independent final step of `prop:char2-all`.
If every functional vanishing on the zeros of `f_α` is the sum of a
contraction of `f_α` and a linear combination of the two trace forms, then a
zero with nonzero trace pair proves positivity, provided `(C₊, C₋) ≠ 0`.
The argument is the two-by-two determinant calculation in the paper.
-/

open scoped BigOperators
open Matrix
open Module
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 100000

namespace Zpd.FzpdM2.Char2All

universe u

variable {F : Type u} [Field F]

/-- Evaluation in the permutation model agrees with paper-order evaluation. -/
lemma evalMap_coeffP3_apply (α : P3c F) (x : Fin 3 → M2 F) :
    evalMap (coeffP3 α) x = eval3 α x := by
  rw [Zpd.FZPDM2.M7.evalMap_eq_toML3]
  exact Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3 α x

/-- The cyclic trace form evaluates as `tr(abc)`. -/
lemma TplusForm_eval (x : Fin 3 → M2 F) :
    TplusForm (F := F) x = traceM (x 0 * x 1 * x 2) := by
  simp only [TplusForm, wordForm3, LinearMap.compMultilinearMap_apply,
    traceLM_apply, wordMap_apply, Equiv.Perm.one_apply]
  rw [Zpd.FZPDM2.M7.list_prod_ofFn_fin3]

/-- The other cyclic trace form evaluates as `tr(acb)`. -/
lemma TminusForm_eval (x : Fin 3 → M2 F) :
    TminusForm (F := F) x = traceM (x 0 * x 2 * x 1) := by
  simp only [TminusForm, wordForm3, LinearMap.compMultilinearMap_apply,
    traceLM_apply, wordMap_apply]
  have hswap : (fun i : Fin 3 => x (Equiv.swap 1 2 i)) = ![x 0, x 2, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hswap]
  exact congrArg traceM (Zpd.FZPDM2.M7.list_prod_ofFn_fin3 ![x 0, x 2, x 1])

/-- Two linear functionals vanishing at a nonzero vector in `F²` are
proportional when one of the first functional's coefficients is nonzero. -/
lemma exists_scalar_of_two_eq_zero
    {cp cm lam mu p q : F} (hc : cp ≠ 0 ∨ cm ≠ 0)
    (hpq : (p, q) ≠ (0, 0))
    (htrace : cp * p + cm * q = 0)
    (hθ : lam * p + mu * q = 0) :
    ∃ k : F, lam = k * cp ∧ mu = k * cm := by
  -- A nonzero pair cannot have both coordinates zero.
  have hq_of_hp : p = 0 → q ≠ 0 := by
    intro hp hq
    apply hpq
    apply Prod.ext
    · exact hp
    · exact hq
  have hp_of_hq : q = 0 → p ≠ 0 := by
    intro hq hp
    apply hpq
    apply Prod.ext
    · exact hp
    · exact hq
  by_cases hcp : cp = 0
  · -- If `cp = 0`, the trace equation forces `q = 0`; the other
    -- equation then forces `lam = 0`.
    have hcm : cm ≠ 0 := by
      intro hcm
      rcases hc with hcp' | hcm'
      · exact hcp' hcp
      · exact hcm' hcm
    have hq : q = 0 := by
      have hz : cm * q = 0 := by
        rw [hcp, zero_mul, zero_add] at htrace
        exact htrace
      exact (mul_eq_zero.mp hz).resolve_left hcm
    have hp : p ≠ 0 := hp_of_hq hq
    have hlam : lam = 0 := by
      have hz : lam * p = 0 := by
        rw [hq, mul_zero, add_zero] at hθ
        exact hθ
      exact (mul_eq_zero.mp hz).resolve_right hp
    refine ⟨mu / cm, ?_, ?_⟩
    · rw [hlam, hcp, mul_zero]
    · exact (div_mul_cancel₀ mu hcm).symm
  · -- If `cp ≠ 0`, the trace equation and nonzero pair force `q ≠ 0`.
    have hq : q ≠ 0 := by
      intro hq
      have hp : p = 0 := by
        have hz : cp * p = 0 := by
          rw [hq, mul_zero, add_zero] at htrace
          exact htrace
        exact (mul_eq_zero.mp hz).resolve_left hcp
      exact hpq (Prod.ext hp hq)
    -- Eliminate `p`; since `q ≠ 0`, the two coefficient rows are dependent.
    have hrel : cp * mu = lam * cm := by
      have hz : (cp * mu - lam * cm) * q = 0 := by
        linear_combination cp * hθ - lam * htrace
      have hz' : cp * mu - lam * cm = 0 :=
        (mul_eq_zero.mp hz).resolve_right hq
      linear_combination hz'
    refine ⟨lam / cp, ?_, ?_⟩
    · exact (div_mul_cancel₀ lam hcp).symm
    · field_simp
      linear_combination hrel

/-- Final positivity step.  The hypothesis `hred` is exactly the slice
reduction `E_f^⊥ ⊆ U_f + span{T₊,T₋}`; the explicit zero kills the trace
quotient and upgrades this inclusion to f-zpd. -/
theorem isFZPD3_of_dual_le_sup_trace
    (α : P3c F) (hc : Cplus α ≠ 0 ∨ Cminus α ≠ 0)
    (hred : (Ef (coeffP3 α)).dualCoannihilator ≤
      Uf (coeffP3 α) ⊔
        Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (hz : ∃ a b c : M2 F, eval3At α a b c = 0 ∧ tracePair a b c ≠ (0, 0)) :
    IsFZPD3 α := by
  -- Unfold f-zpd and apply the assumed reduction to an arbitrary functional
  -- vanishing on all zeros.
  intro φ hφ
  have hmem : φ ∈ (Ef (coeffP3 α)).dualCoannihilator :=
    (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mpr hφ
  obtain ⟨u, hu, tr, htr, hut⟩ := Submodule.mem_sup.mp (hred hmem)
  obtain ⟨lam, mu, hlamu⟩ := Submodule.mem_span_pair.mp htr
  rw [Uf_eq_range] at hu
  obtain ⟨τ, rfl⟩ := hu
  have hdecomp : φ = ufMap (coeffP3 α) τ +
      (lam • TplusForm (F := F) + mu • TminusForm (F := F)) := by
    rw [hlamu]
    exact hut.symm
  -- Evaluate the decomposition at the supplied zero.
  obtain ⟨a, b, c, hz, hpq⟩ := hz
  let z : Fin 3 → M2 F := ![a, b, c]
  have hzeval : evalMap (coeffP3 α) z = 0 := by
    rw [evalMap_coeffP3_apply]
    exact hz
  have hzeval3 : eval3 α z = 0 := hz
  have hφz : φ z = 0 := hφ z hzeval
  have huz : ufMap (coeffP3 α) τ z = 0 := by
    rw [ufMap_apply, hzeval]
    exact τ.map_zero
  have hθ : lam * traceM (a * b * c) + mu * traceM (a * c * b) = 0 := by
    have heval := congrArg (fun ψ : WGen F 3 => ψ z) hdecomp
    simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply,
      smul_eq_mul, TplusForm_eval, TminusForm_eval, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at heval
    rw [hφz, huz] at heval
    simp only [zero_add] at heval
    exact heval.symm
  -- The trace of `f_α` gives the second orthogonality equation.
  have htrace : Cplus α * traceM (a * b * c) +
      Cminus α * traceM (a * c * b) = 0 := by
    have h := Zpd.FZPDM2.PaperDeg3.trace_eval3 α z
    rw [hzeval3] at h
    simp only [traceM, Matrix.zero_apply, add_zero, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    exact h.symm
  -- The two trace coefficients are therefore a scalar multiple of `(C₊,C₋)`.
  obtain ⟨k, hlam, hmu⟩ := exists_scalar_of_two_eq_zero hc hpq htrace hθ
  refine ⟨τ + k • traceLM F, ?_⟩
  intro x
  have heval := congrArg (fun ψ : WGen F 3 => ψ x) hdecomp
  simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply,
    smul_eq_mul, ufMap_apply, TplusForm_eval, TminusForm_eval] at heval
  rw [heval]
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    traceLM_apply]
  simp only [evalMap_coeffP3_apply, Zpd.FZPDM2.PaperDeg3.trace_eval3]
  rw [hlam, hmu]
  ring

/-- The zero coefficient vector has image rank zero. -/
lemma rf3_zero : rf3 (0 : P3c F) = 0 := by
  have heval : evalMap (0 : Equiv.Perm (Fin 3) → F) = 0 := by
    apply MultilinearMap.ext
    intro x
    simp only [evalMap_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      MultilinearMap.zero_apply]
  have hrange : Set.range (evalMap (0 : Equiv.Perm (Fin 3) → F)) = {0} := by
    rw [heval]
    exact Set.range_const
  rw [rf3, show coeffP3 (0 : P3c F) = 0 from rfl, rf, hrange,
    Submodule.span_zero_singleton, finrank_bot]

/-- Rank four excludes the zero coefficient vector. -/
lemma ne_zero_of_rf3_eq_four {α : P3c F} (hrf : rf3 α = 4) : α ≠ 0 := by
  intro hα
  subst α
  rw [rf3_zero] at hrf
  norm_num at hrf

/-- Every word at `(I,E₁₁,E₁₁)` equals `E₁₁`, so evaluation is the
coefficient sum times `E₁₁`. -/
lemma eval3_one_E00_E00 (α : P3c F) :
    eval3At α (1 : M2 F) (Zpd.E 0 0) (Zpd.E 0 0) =
      sum3 α • (Zpd.E 0 0 : M2 F) := by
  rw [Zpd.FzpdM2.ZeroTrace.eval3_paper]
  simp only [one_mul, mul_one, Zpd.FZPDM2.PaperDeg3.E_mul_E,
    Fin.reduceEq, ite_true]
  rw [sum3, Fin.sum_univ_six]
  module

/-- The trace pair of `(I,E₁₁,E₁₁)` is `(1,1)`. -/
lemma tracePair_one_E00_E00 :
    tracePair (1 : M2 F) (Zpd.E 0 0) (Zpd.E 0 0) = (1, 1) := by
  apply Prod.ext <;>
    norm_num [tracePair, traceM, Zpd.E, Matrix.mul_apply, Fin.sum_univ_two]

/-- In characteristic two every nonzero coefficient vector has a zero with
nonzero trace pair.  The nonzero-sum case is the proved zero-trace-pair
theorem; the zero-sum case uses the explicit triple above. -/
lemma exists_good_zero_char2 [CharP F 2] (α : P3c F) (hα : α ≠ 0) :
    ∃ a b c : M2 F, eval3At α a b c = 0 ∧ tracePair a b c ≠ (0, 0) := by
  by_cases hS : sum3 α = 0
  · refine ⟨1, Zpd.E 0 0, Zpd.E 0 0, ?_, ?_⟩
    · rw [eval3_one_E00_E00, hS, zero_smul]
    · rw [tracePair_one_E00_E00]
      intro h
      have h1 : (1 : F) = 0 := congrArg Prod.fst h
      exact one_ne_zero h1
  · exact (Zpd.FzpdM2.ZeroTrace.paper_thm_zero_trace_pair F α hα).2 hS

/-- Characteristic-two `prop:char2-all`, reduced precisely to the slice
inclusion.  All other steps in the paper proof are discharged here. -/
theorem isFZPD3_of_dual_le_sup_trace_of_rf [CharP F 2]
    (α : P3c F) (hrf : rf3 α = 4)
    (hred : (Ef (coeffP3 α)).dualCoannihilator ≤
      Uf (coeffP3 α) ⊔
        Submodule.span F {TplusForm (F := F), TminusForm (F := F)}) :
    IsFZPD3 α := by
  have hα : α ≠ 0 := ne_zero_of_rf3_eq_four hrf
  -- The image-rank lemma says that rank four is equivalent to nonvanishing
  -- of the pair `(C₊,C₋)` for a nonzero form.
  have hnot : ¬ (Cplus α = 0 ∧ Cminus α = 0) := by
    intro hT
    have hthree := (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).1 hT
    have hfourthree : (4 : ℕ) = 3 := hrf.symm.trans hthree
    norm_num at hfourthree
  have hc : Cplus α ≠ 0 ∨ Cminus α ≠ 0 := by
    by_cases hcp : Cplus α = 0
    · exact Or.inr (fun hcm => hnot ⟨hcp, hcm⟩)
    · exact Or.inl hcp
  exact isFZPD3_of_dual_le_sup_trace α hc hred (exists_good_zero_char2 α hα)

/-! ## Coordinate forms spanning the word space -/

/-- Entry extraction as a linear functional on `M₂(F)`. -/
def entryLM (i j : Fin 2) : M2 F →ₗ[F] F where
  toFun X := X i j
  map_add' X Y := by simp only [Matrix.add_apply]
  map_smul' c X := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

@[simp] lemma entryLM_apply (i j : Fin 2) (X : M2 F) : entryLM i j X = X i j := rfl

/-- The `(r,s)` entry of the `i`-th word in paper order. -/
noncomputable def entryForm (r s : Fin 2) (i : Fin 6) : WGen F 3 :=
  (entryLM r s).compMultilinearMap (wordMap (F := F) (Zpd.w (lexInv3 i)))

/-- `D_i`, `X_i`, and `Y_i` in the paper's characteristic-two spanning set. -/
noncomputable abbrev Dform (i : Fin 6) : WGen F 3 := entryForm 0 0 i
noncomputable abbrev Xform (i : Fin 6) : WGen F 3 := entryForm 0 1 i
noncomputable abbrev Yform (i : Fin 6) : WGen F 3 := entryForm 1 0 i

/-- The trace of the `i`-th word is `T₋` for `132,213,321`, and `T₊`
for the other three words. -/
noncomputable def cyclicForm (i : Fin 6) : WGen F 3 :=
  if i = 1 ∨ i = 2 ∨ i = 5 then TminusForm (F := F) else TplusForm (F := F)

/-- A coordinate expansion with an arbitrary trace component. -/
noncomputable def coordPhi (a b c : Fin 6 → F) (tr : WGen F 3) : WGen F 3 :=
  (∑ i : Fin 6, (a i • Dform i + b i • Xform i + c i • Yform i)) + tr

/-- The permutation word map agrees with the older explicit word evaluator. -/
lemma wordMap_eq_wordEval (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → M2 F) :
    wordMap (F := F) σ x = Zpd.wordEval F σ x := by
  rw [wordMap_apply, Zpd.wordEval]
  exact Zpd.FZPDM2.M7.list_prod_ofFn_fin3 _

/-- Every matrix functional is a combination of the three displayed entries
and the trace. -/
lemma linearMap_eq_entries_trace (τ : M2 F →ₗ[F] F) :
    τ = (τ (Zpd.E 0 0) - τ (Zpd.E 1 1)) • entryLM 0 0 +
      τ (Zpd.E 0 1) • entryLM 0 1 + τ (Zpd.E 1 0) • entryLM 1 0 +
        τ (Zpd.E 1 1) • traceLM F := by
  apply LinearMap.ext
  intro X
  conv_lhs => rw [Zpd.FZPDM2.PaperDeg3.M2_eq_sum_units X]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    entryLM_apply, traceLM_apply, traceM, smul_eq_mul]
  ring

/-- Trace cyclicity identifies every paper word trace with one of the two
cyclic trace forms. -/
lemma traceWordForm_eq_cyclic (i : Fin 6) :
    (traceLM F).compMultilinearMap (wordMap (F := F) (Zpd.w (lexInv3 i))) =
      cyclicForm i := by
  fin_cases i
  · apply MultilinearMap.ext
    intro x
    simp only [cyclicForm, Fin.reduceFinMk, Fin.reduceEq, or_true, true_or,
      false_or, or_false, ite_true, ite_false, LinearMap.compMultilinearMap_apply,
      traceLM_apply, wordMap_eq_wordEval, TplusForm_eval]
    rw [DiagSlices.paperWord0_eq]
  · apply MultilinearMap.ext
    intro x
    simp only [cyclicForm, Fin.reduceFinMk, Fin.reduceEq, or_true, true_or,
      false_or, or_false, ite_true, ite_false, LinearMap.compMultilinearMap_apply,
      traceLM_apply, wordMap_eq_wordEval, TminusForm_eval]
    rw [DiagSlices.paperWord1_eq]
  · apply MultilinearMap.ext
    intro x
    simp only [cyclicForm, Fin.reduceFinMk, Fin.reduceEq, or_true, true_or,
      false_or, or_false, ite_true, ite_false, LinearMap.compMultilinearMap_apply,
      traceLM_apply, wordMap_eq_wordEval, TminusForm_eval,
      DiagSlices.lexInv3_two, Zpd.w_five, Zpd.wordEval,
      Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2]
    exact Zpd.FZPDM2.PaperDeg3.traceM_cyclic (x 1) (x 0) (x 2)
  · apply MultilinearMap.ext
    intro x
    simp only [cyclicForm, Fin.reduceFinMk, Fin.reduceEq, or_true, true_or,
      false_or, or_false, ite_true, ite_false, LinearMap.compMultilinearMap_apply,
      traceLM_apply, wordMap_eq_wordEval, TplusForm_eval,
      DiagSlices.lexInv3_three, Zpd.w_four, Zpd.wordEval,
      Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2]
    exact (Zpd.FZPDM2.PaperDeg3.traceM_cyclic (x 1) (x 2) (x 0)).trans
      (Zpd.FZPDM2.PaperDeg3.traceM_cyclic2 (x 0) (x 1) (x 2)).symm
  · apply MultilinearMap.ext
    intro x
    simp only [cyclicForm, Fin.reduceFinMk, Fin.reduceEq, or_true, true_or,
      false_or, or_false, ite_true, ite_false, LinearMap.compMultilinearMap_apply,
      traceLM_apply, wordMap_eq_wordEval, TplusForm_eval,
      DiagSlices.lexInv3_four, Zpd.w_two, Zpd.wordEval,
      Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2]
    exact (Zpd.FZPDM2.PaperDeg3.traceM_cyclic2 (x 0) (x 1) (x 2)).symm
  · apply MultilinearMap.ext
    intro x
    simp only [cyclicForm, Fin.reduceFinMk, Fin.reduceEq, or_true, true_or,
      false_or, or_false, ite_true, ite_false, LinearMap.compMultilinearMap_apply,
      traceLM_apply, wordMap_eq_wordEval, TminusForm_eval,
      DiagSlices.lexInv3_five, Zpd.w_three, Zpd.wordEval,
      Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2]
    exact (Zpd.FZPDM2.PaperDeg3.traceM_cyclic (x 2) (x 1) (x 0)).trans
      (Zpd.FZPDM2.PaperDeg3.traceM_cyclic (x 1) (x 0) (x 2))

/-- Every cyclic form lies in the span of `T₊` and `T₋`. -/
lemma cyclicForm_mem_span (i : Fin 6) :
    cyclicForm (F := F) i ∈
      Submodule.span F {TplusForm (F := F), TminusForm (F := F)} := by
  by_cases hi : i = 1 ∨ i = 2 ∨ i = 5
  · rw [cyclicForm, if_pos hi]
    exact Submodule.subset_span (Or.inr rfl)
  · rw [cyclicForm, if_neg hi]
    exact Submodule.subset_span (Or.inl rfl)

/-- A coordinate expansion supported at one word reduces to one summand. -/
lemma coordPhi_single (i : Fin 6) (A B C : F) (tr : WGen F 3) :
    coordPhi (Pi.single i A) (Pi.single i B) (Pi.single i C) tr =
      A • Dform i + B • Xform i + C • Yform i + tr := by
  unfold coordPhi
  apply congrArg (fun z : WGen F 3 => z + tr)
  have hs : (∑ j : Fin 6,
      ((Pi.single (M := fun _ : Fin 6 => F) i A) j • Dform (F := F) j +
        (Pi.single (M := fun _ : Fin 6 => F) i B) j • Xform (F := F) j +
        (Pi.single (M := fun _ : Fin 6 => F) i C) j • Yform (F := F) j)) =
      ((Pi.single (M := fun _ : Fin 6 => F) i A) i • Dform (F := F) i +
        (Pi.single (M := fun _ : Fin 6 => F) i B) i • Xform (F := F) i +
        (Pi.single (M := fun _ : Fin 6 => F) i C) i • Yform (F := F) i) := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp only [Pi.single_apply, if_neg hji, zero_smul, add_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simpa only [Pi.single_eq_same] using hs

/-- Scalar multiplication distributes through a coordinate expansion. -/
lemma coordPhi_smul (d : F) (a b c : Fin 6 → F) (tr : WGen F 3) :
    coordPhi (d • a) (d • b) (d • c) (d • tr) = d • coordPhi a b c tr := by
  simp only [coordPhi, Pi.smul_apply, smul_smul, Finset.smul_sum, smul_add,
    smul_eq_mul]

/-- Every functional in the word space has a coordinate expansion.  No
linear-independence or dimension assertion is needed for the slice proof. -/
theorem exists_coordPhi_of_mem_wordSpace {φ : WGen F 3}
    (hφ : φ ∈ WordSpace3 F) :
    ∃ (a b c : Fin 6 → F) (tr : WGen F 3),
      tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)} ∧
        coordPhi a b c tr = φ := by
  rw [WordSpace3] at hφ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
  · -- Expand a word generator by applying the matrix-entry decomposition to
    -- its functional.  Only word `i` has nonzero coordinate coefficients.
    rintro _ ⟨⟨i, τ⟩, rfl⟩
    let a : Fin 6 → F := Pi.single (lexPos3 i) (τ (Zpd.E 0 0) - τ (Zpd.E 1 1))
    let b : Fin 6 → F := Pi.single (lexPos3 i) (τ (Zpd.E 0 1))
    let c : Fin 6 → F := Pi.single (lexPos3 i) (τ (Zpd.E 1 0))
    refine ⟨a, b, c, τ (Zpd.E 1 1) • cyclicForm (lexPos3 i),
      Submodule.smul_mem _ _ (cyclicForm_mem_span (lexPos3 i)), ?_⟩
    dsimp only [a, b, c]
    rw [coordPhi_single]
    apply MultilinearMap.ext
    intro x
    simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, smul_eq_mul,
      entryForm, LinearMap.compMultilinearMap_apply, entryLM_apply]
    rw [← traceWordForm_eq_cyclic]
    simp only [LinearMap.compMultilinearMap_apply, traceLM_apply, lexInv3_lexPos3]
    have hτ := congrArg (fun L : M2 F →ₗ[F] F =>
      L (wordMap (F := F) (Zpd.w (lexInv3 (lexPos3 i))) x))
      (linearMap_eq_entries_trace τ)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, entryLM_apply,
      traceLM_apply, smul_eq_mul, lexInv3_lexPos3] at hτ
    exact hτ.symm
  · -- The zero expansion has zero coefficients and zero trace part.
    refine ⟨0, 0, 0, 0, Submodule.zero_mem _, ?_⟩
    apply MultilinearMap.ext
    intro x
    simp only [coordPhi, Pi.zero_apply, zero_smul, add_zero, Finset.sum_const_zero,
      MultilinearMap.zero_apply]
  · -- Add coordinate vectors and trace parts separately.
    intro φ ψ _ _ ihφ ihψ
    obtain ⟨a, b, c, tr, htr, rfl⟩ := ihφ
    obtain ⟨a', b', c', tr', htr', rfl⟩ := ihψ
    refine ⟨a + a', b + b', c + c', tr + tr', Submodule.add_mem _ htr htr', ?_⟩
    apply MultilinearMap.ext
    intro x
    simp only [coordPhi, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      MultilinearMap.add_apply, MultilinearMap.sum_apply]
    module
  · -- Scalar multiplication acts on every coordinate and on the trace part.
    intro d φ _ ih
    obtain ⟨a, b, c, tr, htr, rfl⟩ := ih
    exact ⟨d • a, d • b, d • c, d • tr, Submodule.smul_mem _ _ htr,
      coordPhi_smul d a b c tr⟩

/-! ## Diagonal slices of coordinate expansions -/

/-- The matrix unit `E₂₁`. -/
noncomputable abbrev e10 : M2 F := Zpd.E 1 0

/-- Conjugate an `E₁₂` diagonal slice by the swap matrix to obtain an
`E₂₁` slice. -/
def slice10 (s : Fin 3) (p q r t : F) : Fin 3 → M2 F :=
  fun k => DiagSlices.swapMat F * DiagSlices.slice s p q r t k * DiagSlices.swapMat F

/-- Entry evaluation on an `E₁₂` slice. -/
lemma entryForm_slice (r u : Fin 2) (i : Fin 6) (s : Fin 3) (p q v t : F) :
    entryForm r u i (DiagSlices.slice s p q v t) =
      DiagSlices.mono4 (DiagSlices.scalarIdx s i) p q v t *
        (DiagSlices.e01 : M2 F) r u := by
  change (wordMap (F := F) (Zpd.w (lexInv3 i)) (DiagSlices.slice s p q v t)) r u = _
  rw [wordMap_eq_wordEval, DiagSlices.wordEval_slice]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- Every word on a swapped slice is the same scalar multiple of `E₂₁`. -/
lemma wordEval_slice10 (s : Fin 3) (i : Fin 6) (p q r t : F) :
    Zpd.wordEval F (Zpd.w (lexInv3 i)) (slice10 s p q r t) =
      DiagSlices.mono4 (DiagSlices.scalarIdx s i) p q r t • e10 := by
  unfold slice10
  rw [DiagSlices.wordEval_conj_swap, DiagSlices.wordEval_slice]
  simp only [Matrix.mul_smul, Matrix.smul_mul, DiagSlices.swapMat_mul_e01_mul_swapMat]

/-- Entry evaluation on an `E₂₁` slice. -/
lemma entryForm_slice10 (r u : Fin 2) (i : Fin 6) (s : Fin 3) (p q v t : F) :
    entryForm r u i (slice10 s p q v t) =
      DiagSlices.mono4 (DiagSlices.scalarIdx s i) p q v t * (e10 : M2 F) r u := by
  change (wordMap (F := F) (Zpd.w (lexInv3 i)) (slice10 s p q v t)) r u = _
  rw [wordMap_eq_wordEval, wordEval_slice10]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- The trace of `E₂₁` is zero. -/
lemma traceM_e10 : traceM (e10 : M2 F) = 0 := by
  norm_num [traceM, e10, Zpd.E]

/-- `T₊` vanishes on an `E₁₂` diagonal slice. -/
lemma TplusForm_slice (s : Fin 3) (p q r t : F) :
    TplusForm (F := F) (DiagSlices.slice s p q r t) = 0 := by
  rw [TplusForm_eval, ← DiagSlices.paperWord0_eq, DiagSlices.wordEval_slice,
    DiagSlices.traceM_smul, DiagSlices.traceM_e01, mul_zero]

/-- `T₋` vanishes on an `E₁₂` diagonal slice. -/
lemma TminusForm_slice (s : Fin 3) (p q r t : F) :
    TminusForm (F := F) (DiagSlices.slice s p q r t) = 0 := by
  rw [TminusForm_eval, ← DiagSlices.paperWord1_eq, DiagSlices.wordEval_slice,
    DiagSlices.traceM_smul, DiagSlices.traceM_e01, mul_zero]

/-- `T₊` vanishes on an `E₂₁` diagonal slice. -/
lemma TplusForm_slice10 (s : Fin 3) (p q r t : F) :
    TplusForm (F := F) (slice10 s p q r t) = 0 := by
  rw [TplusForm_eval, ← DiagSlices.paperWord0_eq, wordEval_slice10,
    DiagSlices.traceM_smul, traceM_e10, mul_zero]

/-- `T₋` vanishes on an `E₂₁` diagonal slice. -/
lemma TminusForm_slice10 (s : Fin 3) (p q r t : F) :
    TminusForm (F := F) (slice10 s p q r t) = 0 := by
  rw [TminusForm_eval, ← DiagSlices.paperWord1_eq, wordEval_slice10,
    DiagSlices.traceM_smul, traceM_e10, mul_zero]

/-- A trace component vanishes on every `E₁₂` slice. -/
lemma trace_span_slice (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (s : Fin 3) (p q r t : F) : tr (DiagSlices.slice s p q r t) = 0 := by
  obtain ⟨lam, mu, hlamu⟩ := Submodule.mem_span_pair.mp htr
  rw [← hlamu]
  simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, smul_eq_mul,
    TplusForm_slice, TminusForm_slice, mul_zero, add_zero]

/-- A trace component vanishes on every `E₂₁` slice. -/
lemma trace_span_slice10 (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (s : Fin 3) (p q r t : F) : tr (slice10 s p q r t) = 0 := by
  obtain ⟨lam, mu, hlamu⟩ := Submodule.mem_span_pair.mp htr
  rw [← hlamu]
  simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, smul_eq_mul,
    TplusForm_slice10, TminusForm_slice10, mul_zero, add_zero]

/-- On an `E₁₂` slice only the `X_i` coordinates survive. -/
lemma coordPhi_slice (a b c : Fin 6 → F) (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (s : Fin 3) (p q r t : F) :
    coordPhi a b c tr (DiagSlices.slice s p q r t) =
      DiagSlices.bilin (DiagSlices.Ltuple s b) p q r t := by
  simp only [coordPhi, MultilinearMap.add_apply, MultilinearMap.sum_apply,
    trace_span_slice tr htr, add_zero]
  calc
    (∑ i : Fin 6, (a i • Dform i + b i • Xform i + c i • Yform i : WGen F 3)
        (DiagSlices.slice s p q r t)) =
        ∑ i : Fin 6, b i * DiagSlices.mono4 (DiagSlices.scalarIdx s i) p q r t := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, smul_eq_mul,
        entryForm_slice, DiagSlices.e01, Zpd.E, Fin.reduceEq, false_and, and_false,
        and_true, true_and, ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero]
    _ = DiagSlices.bilin (DiagSlices.Ltuple s b) p q r t :=
      DiagSlices.sum_mono4_eq_bilin s b p q r t

/-- Evaluation of `f_α` on a swapped slice. -/
lemma eval3_slice10 (s : Fin 3) (α : P3c F) (p q r t : F) :
    eval3 α (slice10 s p q r t) = DiagSlices.bilin (DiagSlices.Ltuple s α) p q r t • e10 := by
  unfold slice10
  rw [DiagSlices.eval3_conj_swap, DiagSlices.eval3_slice]
  simp only [Matrix.mul_smul, Matrix.smul_mul, DiagSlices.swapMat_mul_e01_mul_swapMat]

/-- On an `E₂₁` slice only the `Y_i` coordinates survive. -/
lemma coordPhi_slice10 (a b c : Fin 6 → F) (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (s : Fin 3) (p q r t : F) :
    coordPhi a b c tr (slice10 s p q r t) =
      DiagSlices.bilin (DiagSlices.Ltuple s c) p q r t := by
  simp only [coordPhi, MultilinearMap.add_apply, MultilinearMap.sum_apply,
    trace_span_slice10 tr htr, add_zero]
  calc
    (∑ i : Fin 6, (a i • Dform i + b i • Xform i + c i • Yform i : WGen F 3)
        (slice10 s p q r t)) =
        ∑ i : Fin 6, c i * DiagSlices.mono4 (DiagSlices.scalarIdx s i) p q r t := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, smul_eq_mul,
        entryForm_slice10, e10, Zpd.E, Fin.reduceEq, false_and, and_false,
        and_true, true_and, ite_true, ite_false, mul_zero, mul_one, zero_add, add_zero]
    _ = DiagSlices.bilin (DiagSlices.Ltuple s c) p q r t :=
      DiagSlices.sum_mono4_eq_bilin s c p q r t

/-- The common bilinear-kernel step: a form vanishing on the zeros of the
nonzero slice form of `α` differs from `α` by an element of `K_s`. -/
lemma exists_affine_of_slice_vanishing (s : Fin 3) (α β : P3c F)
    (h : ∀ p q r t : F, DiagSlices.bilin (DiagSlices.Ltuple s α) p q r t = 0 →
      DiagSlices.bilin (DiagSlices.Ltuple s β) p q r t = 0) :
    ∃ k : F, β - k • α ∈ Kspace F s := by
  by_cases hA : DiagSlices.Ltuple s α = (0, 0, 0, 0)
  · refine ⟨0, ?_⟩
    have hB : DiagSlices.Ltuple s β = (0, 0, 0, 0) := by
      apply DiagSlices.bilin_zero_of_all_zero
      intro p q r t
      apply h
      rw [hA]
      simp only [DiagSlices.bilin, zero_mul, zero_add]
    have hmem : β ∈ Kspace F s :=
      (DiagSlices.mem_Kspace_iff_Ltuple_eq_zero s β).mpr hB
    simpa only [zero_smul, sub_zero] using hmem
  · obtain ⟨k, hk⟩ := DiagSlices.bil_proportional_tuple
      (DiagSlices.Ltuple s α) (DiagSlices.Ltuple s β) hA h
    refine ⟨k, ?_⟩
    apply (DiagSlices.mem_Kspace_iff_Ltuple_eq_zero s (β - k • α)).mpr
    rw [DiagSlices.Ltuple_sub_smul, hk, sub_self]
    rfl

/-- The `X_i` coefficients lie in every affine slice space. -/
lemma coordinate_affine_X (α : P3c F) (a b c : Fin 6 → F) (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (hzero : ∀ x : Fin 3 → M2 F, eval3 α x = 0 → coordPhi a b c tr x = 0)
    (s : Fin 3) : ∃ k : F, b - k • α ∈ Kspace F s := by
  apply exists_affine_of_slice_vanishing
  intro p q r t hL
  have h1 : eval3 α (DiagSlices.slice s p q r t) = 0 := by
    rw [DiagSlices.eval3_slice, hL, zero_smul]
  have h0 := hzero (DiagSlices.slice s p q r t) h1
  rw [coordPhi_slice a b c tr htr] at h0
  exact h0

/-- The `Y_i` coefficients lie in every affine slice space. -/
lemma coordinate_affine_Y (α : P3c F) (a b c : Fin 6 → F) (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (hzero : ∀ x : Fin 3 → M2 F, eval3 α x = 0 → coordPhi a b c tr x = 0)
    (s : Fin 3) : ∃ k : F, c - k • α ∈ Kspace F s := by
  apply exists_affine_of_slice_vanishing
  intro p q r t hL
  have h1 : eval3 α (slice10 s p q r t) = 0 := by
    rw [eval3_slice10, hL, zero_smul]
  have h0 := hzero (slice10 s p q r t) h1
  rw [coordPhi_slice10 a b c tr htr] at h0
  exact h0

/-! ## Unipotent conjugation and coordinate transformation -/

/-- Membership in one affine summand from the slice-wise description. -/
lemma mem_span_sup_Kspace (α β : P3c F) (s : Fin 3)
    (h : ∃ k : F, β - k • α ∈ Kspace F s) :
    β ∈ Submodule.span F {α} ⊔ Kspace F s := by
  obtain ⟨k, hk⟩ := h
  refine Submodule.mem_sup.mpr ⟨k • α, ?_, β - k • α, hk, ?_⟩
  · exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_singleton α))
  · abel

/-- The three affine descriptions together are membership in `I(α)`. -/
lemma mem_Ialpha_of_affine (α β : P3c F)
    (h : ∀ s : Fin 3, ∃ k : F, β - k • α ∈ Kspace F s) :
    β ∈ Ialpha F α := by
  rw [Ialpha]
  exact ⟨mem_span_sup_Kspace α β 0 (h 0),
    mem_span_sup_Kspace α β 1 (h 1), mem_span_sup_Kspace α β 2 (h 2)⟩

/-- In characteristic two `g_t` is its own inverse. -/
lemma gMat_mul_self [CharP F 2] (t : F) : gMat t * gMat t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, one_mul,
      zero_mul, mul_one, mul_zero, add_zero, zero_add, Fin.reduceEq,
      ite_true, ite_false] <;>
    reduce_mod_char <;> exact CharTwo.add_self_eq_zero t

/-- Three simultaneous conjugations conjugate the product when `g²=1`. -/
lemma conj_g_mul_three [CharP F 2] (t : F) (A B C : M2 F) :
    (gMat t * A * gMat t) * (gMat t * B * gMat t) * (gMat t * C * gMat t) =
      gMat t * (A * B * C) * gMat t := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gMat t) (gMat t)
      (B * (gMat t * (gMat t * (C * gMat t)))), gMat_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc (gMat t) (gMat t) (C * gMat t), gMat_mul_self,
    Matrix.one_mul]

/-- Word evaluation commutes with simultaneous `g_t`-conjugation. -/
lemma wordEval_conj_g [CharP F 2] (t : F) (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → M2 F) :
    Zpd.wordEval F σ (fun k => gMat t * x k * gMat t) =
      gMat t * Zpd.wordEval F σ x * gMat t := by
  exact conj_g_mul_three t (x (σ 0)) (x (σ 1)) (x (σ 2))

/-- Evaluation of `f_α` commutes with simultaneous `g_t`-conjugation. -/
lemma eval3_conj_g [CharP F 2] (t : F) (α : P3c F) (x : Fin 3 → M2 F) :
    eval3 α (fun k => gMat t * x k * gMat t) = gMat t * eval3 α x * gMat t := by
  rw [DiagSlices.eval3_eq_sum_paper, DiagSlices.eval3_eq_sum_paper]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [wordEval_conj_g]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Trace is invariant under `g_t`-conjugation in characteristic two. -/
lemma traceM_conj_g [CharP F 2] (t : F) (X : M2 F) :
    traceM (gMat t * X * gMat t) = traceM X := by
  calc
    traceM (gMat t * X * gMat t) = traceM (gMat t * (X * gMat t)) := by
      rw [Matrix.mul_assoc]
    _ = traceM ((X * gMat t) * gMat t) := DiagSlices.traceM_mul_comm _ _
    _ = traceM (X * (gMat t * gMat t)) := by rw [Matrix.mul_assoc]
    _ = traceM X := by rw [gMat_mul_self, Matrix.mul_one]

/-- Simultaneous conjugation as a linear map on trilinear functionals. -/
noncomputable def conjFormLM (P Q : M2 F) : WGen F 3 →ₗ[F] WGen F 3 where
  toFun := conjForm3 P Q
  map_add' φ ψ := by
    apply MultilinearMap.ext
    intro x
    rfl
  map_smul' d φ := by
    apply MultilinearMap.ext
    intro x
    rfl

@[simp] lemma conjFormLM_apply (P Q : M2 F) (φ : WGen F 3) :
    conjFormLM P Q φ = conjForm3 P Q φ := rfl

/-- `T₊` is invariant under unipotent conjugation. -/
lemma conj_Tplus [CharP F 2] (t : F) :
    conjForm3 (gMat t) (gMat t) (TplusForm (F := F)) = TplusForm := by
  apply MultilinearMap.ext
  intro x
  simp only [conjForm3_apply, TplusForm_eval]
  rw [conj_g_mul_three, traceM_conj_g]

/-- `T₋` is invariant under unipotent conjugation. -/
lemma conj_Tminus [CharP F 2] (t : F) :
    conjForm3 (gMat t) (gMat t) (TminusForm (F := F)) = TminusForm := by
  apply MultilinearMap.ext
  intro x
  simp only [conjForm3_apply, TminusForm_eval]
  rw [conj_g_mul_three, traceM_conj_g]

/-- Every functional in the trace span is fixed by unipotent conjugation. -/
lemma conj_trace_of_mem_span [CharP F 2] (t : F) (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)}) :
    conjForm3 (gMat t) (gMat t) tr = tr := by
  obtain ⟨lam, mu, hlamu⟩ := Submodule.mem_span_pair.mp htr
  rw [← hlamu]
  change conjFormLM (gMat t) (gMat t)
    (lam • TplusForm + mu • TminusForm) = lam • TplusForm + mu • TminusForm
  simp only [map_add, map_smul, conjFormLM_apply, conj_Tplus, conj_Tminus]

/-- The `(0,0)` entry of `g₁Xg₁`. -/
lemma conj_g1_00 (X : M2 F) :
    (gMat (F := F) (1 : F) * X * gMat (F := F) 1) 0 0 = X 0 0 + X 1 0 := by
  norm_num [gMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring

/-- The `(0,1)` entry of `g₁Xg₁` is `X₁₂+X₂₁+tr(X)`. -/
lemma conj_g1_01 (X : M2 F) :
    (gMat (F := F) (1 : F) * X * gMat (F := F) 1) 0 1 = X 0 1 + X 1 0 + traceM X := by
  norm_num [gMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, traceM] <;> ring

/-- The `(1,0)` entry of `g₁Xg₁`. -/
lemma conj_g1_10 (X : M2 F) :
    (gMat (F := F) (1 : F) * X * gMat (F := F) 1) 1 0 = X 1 0 := by
  norm_num [gMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring

/-- Conjugation of `D_i` adds `Y_i`. -/
lemma conj_D [CharP F 2] (i : Fin 6) :
    conjForm3 (gMat (F := F) (1 : F)) (gMat (F := F) 1) (Dform i) = Dform i + Yform i := by
  apply MultilinearMap.ext
  intro x
  simp only [conjForm3_apply, MultilinearMap.add_apply, entryForm,
    LinearMap.compMultilinearMap_apply, entryLM_apply, wordMap_eq_wordEval]
  rw [wordEval_conj_g, conj_g1_00]

/-- Conjugation of `X_i` adds `Y_i` and the word trace. -/
lemma conj_X [CharP F 2] (i : Fin 6) :
    conjForm3 (gMat (F := F) (1 : F)) (gMat (F := F) 1) (Xform i) =
      Xform i + Yform i + cyclicForm i := by
  rw [← traceWordForm_eq_cyclic]
  apply MultilinearMap.ext
  intro x
  simp only [conjForm3_apply, MultilinearMap.add_apply, entryForm,
    LinearMap.compMultilinearMap_apply, entryLM_apply, traceLM_apply,
    wordMap_eq_wordEval]
  rw [wordEval_conj_g, conj_g1_01]

/-- Conjugation fixes `Y_i`. -/
lemma conj_Y [CharP F 2] (i : Fin 6) :
    conjForm3 (gMat (F := F) (1 : F)) (gMat (F := F) 1) (Yform i) = Yform i := by
  apply MultilinearMap.ext
  intro x
  simp only [conjForm3_apply, entryForm, LinearMap.compMultilinearMap_apply,
    entryLM_apply, wordMap_eq_wordEval]
  rw [wordEval_conj_g, conj_g1_10]

/-- The characteristic-two `g₁` coordinate transformation.  The additional
word traces are collected in the new trace component. -/
lemma conj_coordPhi [CharP F 2] (a b c : Fin 6 → F) (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)}) :
    ∃ tr' : WGen F 3,
      tr' ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)} ∧
      conjForm3 (gMat (F := F) (1 : F)) (gMat (F := F) 1) (coordPhi a b c tr) =
        coordPhi a b (c + a + b) tr' := by
  let tr' : WGen F 3 := tr + ∑ i : Fin 6, b i • cyclicForm i
  refine ⟨tr', ?_, ?_⟩
  · exact Submodule.add_mem _ htr (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (cyclicForm_mem_span i))
  · change conjFormLM (gMat (F := F) (1 : F)) (gMat (F := F) 1) (coordPhi a b c tr) =
      coordPhi a b (c + a + b) tr'
    simp only [coordPhi, map_add, map_sum, map_smul, conjFormLM_apply,
      conj_D, conj_X, conj_Y, conj_trace_of_mem_span 1 tr htr, tr',
      Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
    module

/-! ## Word-space invariance and the final slice inclusion -/

/-- Conjugating a word contraction replaces its matrix functional by the
composite with conjugation. -/
lemma conjForm_wordContraction [CharP F 2] (t : F) (i : Fin 6)
    (τ : M2 F →ₗ[F] F) :
    conjForm3 (gMat t) (gMat t)
        (τ.compMultilinearMap (wordMap (F := F) (Zpd.w i))) =
      (τ.comp (conjLM (gMat t) (gMat t))).compMultilinearMap
        (wordMap (F := F) (Zpd.w i)) := by
  apply MultilinearMap.ext
  intro x
  change τ (wordMap (F := F) (Zpd.w i) (fun k => gMat t * x k * gMat t)) =
    τ (gMat t * wordMap (F := F) (Zpd.w i) x * gMat t)
  rw [wordMap_eq_wordEval, wordMap_eq_wordEval, wordEval_conj_g]

/-- The word space is stable under `g_t`-conjugation. -/
theorem conjForm_mem_wordSpace [CharP F 2] (t : F) {v : WGen F 3}
    (hv : v ∈ WordSpace3 F) : conjForm3 (gMat t) (gMat t) v ∈ WordSpace3 F := by
  have hmap : Submodule.map (conjFormLM (gMat t) (gMat t)) (WordSpace3 F) ≤
      WordSpace3 F := by
    rw [WordSpace3, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨i, τ⟩, rfl⟩, rfl⟩
    change conjForm3 (gMat t) (gMat t)
      (τ.compMultilinearMap (wordMap (F := F) (Zpd.w i))) ∈ WordSpace3 F
    rw [conjForm_wordContraction]
    exact Submodule.subset_span ⟨(i, τ.comp (conjLM (gMat t) (gMat t))), rfl⟩
  exact hmap ⟨v, hv, rfl⟩

/-- Every universal-zero triple is a zero of every ternary form. -/
lemma eval3_of_universalZero (α : P3c F) (x : Fin 3 → M2 F)
    (hx : UniversalZero3 x) : eval3 α x = 0 := by
  rw [DiagSlices.eval3_eq_sum_paper]
  apply Finset.sum_eq_zero
  intro i _
  rw [hx (lexInv3 i), smul_zero]

/-- A functional in `E_f^⊥` belongs to the binary universal-zero
annihilator. -/
lemma mem_V2base_of_dual (α : P3c F) {φ : WGen F 3}
    (hφ : φ ∈ (Ef (coeffP3 α)).dualCoannihilator) : φ ∈ V2base F := by
  rw [mem_V2base]
  intro x _ hx
  apply (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
  rw [evalMap_coeffP3_apply, eval3_of_universalZero α x hx]

/-- Conjugation preserves the binary universal-zero annihilator for
functionals in `E_f^⊥`. -/
lemma conj_mem_V2base_of_dual [CharP F 2] (α : P3c F) (t : F) {φ : WGen F 3}
    (hφ : φ ∈ (Ef (coeffP3 α)).dualCoannihilator) :
    conjForm3 (gMat t) (gMat t) φ ∈ V2base F := by
  rw [mem_V2base]
  intro x _ hx
  change φ (fun k => gMat t * x k * gMat t) = 0
  apply (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
  rw [evalMap_coeffP3_apply, eval3_conj_g, eval3_of_universalZero α x hx,
    Matrix.mul_zero, Matrix.zero_mul]

/-- Restate the dual vanishing condition using paper-order evaluation. -/
lemma zero_of_eval3_zero_of_dual (α : P3c F) {φ : WGen F 3}
    (hφ : φ ∈ (Ef (coeffP3 α)).dualCoannihilator) :
    ∀ x : Fin 3 → M2 F, eval3 α x = 0 → φ x = 0 := by
  intro x hx
  apply (mem_dualCoannihilator_Ef_iff (coeffP3 α) φ).mp hφ
  rw [evalMap_coeffP3_apply, hx]

/-- Conjugation preserves the paper-order zero-vanishing condition. -/
lemma conj_zero_of_eval3_zero [CharP F 2] (α : P3c F) (t : F) {φ : WGen F 3}
    (hzero : ∀ x : Fin 3 → M2 F, eval3 α x = 0 → φ x = 0) :
    ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      conjForm3 (gMat t) (gMat t) φ x = 0 := by
  intro x hx
  change φ (fun k => gMat t * x k * gMat t) = 0
  apply hzero
  rw [eval3_conj_g, hx, Matrix.mul_zero, Matrix.zero_mul]

/-- The matrix functional used to contract the scalar coordinate vectors. -/
def abcLM (A B C : F) : M2 F →ₗ[F] F :=
  A • entryLM 0 0 + B • entryLM 0 1 + C • entryLM 1 0

/-- Scalar coordinate vectors assemble into a contraction of `f_α`. -/
lemma coordPhi_smul_alpha (α : P3c F) (A B C : F) :
    coordPhi (A • α) (B • α) (C • α) 0 =
      ufMap (coeffP3 α) (abcLM A B C) := by
  apply MultilinearMap.ext
  intro x
  rw [ufMap_apply, evalMap_coeffP3_apply, DiagSlices.eval3_eq_sum_paper]
  simp only [coordPhi, Pi.smul_apply, smul_eq_mul, MultilinearMap.sum_apply,
    MultilinearMap.add_apply, MultilinearMap.smul_apply, MultilinearMap.zero_apply,
    add_zero, entryForm, LinearMap.compMultilinearMap_apply, entryLM_apply,
    abcLM, map_sum, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    wordMap_eq_wordEval]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Separate the trace component from the coordinate part. -/
lemma coordPhi_add_tr (a b c : Fin 6 → F) (tr : WGen F 3) :
    coordPhi a b c tr = coordPhi a b c 0 + tr := by
  simp only [coordPhi, add_zero]

/-- Once all coordinate vectors are scalar multiples of `α`, the coordinate
functional lies in `U_f` plus the trace span. -/
lemma coordPhi_mem_sup_of_scalar (α : P3c F) (a b c : Fin 6 → F)
    (tr : WGen F 3)
    (htr : tr ∈ Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (A B C : F) (ha : a = A • α) (hb : b = B • α) (hc : c = C • α) :
    coordPhi a b c tr ∈ Uf (coeffP3 α) ⊔
      Submodule.span F {TplusForm (F := F), TminusForm (F := F)} := by
  rw [ha, hb, hc, coordPhi_add_tr, coordPhi_smul_alpha]
  refine Submodule.mem_sup.mpr ⟨ufMap (coeffP3 α) (abcLM A B C), ?_, tr, htr, rfl⟩
  rw [Uf_eq_range]
  exact ⟨abcLM A B C, rfl⟩

/-- The full characteristic-two slice inclusion, conditional only on the
separately formalized `cor:char2-invariant` statement. -/
theorem dual_le_sup_trace_of_invariant [CharP F 2]
    (hinv : Statement_char2_invariant.{u}) (α : P3c F)
    (hI : Ialpha F α = Submodule.span F {α}) (ht : MoreThanTwo (F := F)) :
    (Ef (coeffP3 α)).dualCoannihilator ≤
      Uf (coeffP3 α) ⊔
        Submodule.span F {TplusForm (F := F), TminusForm (F := F)} := by
  intro φ hφ
  obtain ⟨t, ht0, ht1⟩ := ht
  -- Invariance supplies the word-space membership used by the coordinate
  -- spanning theorem.
  have hW : φ ∈ WordSpace3 F := (hinv F t ht0 ht1 φ).mp
    ⟨mem_V2base_of_dual α hφ, conj_mem_V2base_of_dual α t hφ⟩
  obtain ⟨a, b, c, tr, htr, hrep⟩ := exists_coordPhi_of_mem_wordSpace hW
  have hzero := zero_of_eval3_zero_of_dual α hφ
  have hzero_coord : ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      coordPhi a b c tr x = 0 := by
    intro x hx
    rw [hrep]
    exact hzero x hx
  -- Transform the representation by `g₁`; the trace part remains in the
  -- same two-dimensional span.
  obtain ⟨tr', htr', hrep'⟩ := conj_coordPhi a b c tr htr
  rw [hrep] at hrep'
  have hzero_conj := conj_zero_of_eval3_zero α 1 hzero
  have hzero_coord' : ∀ x : Fin 3 → M2 F, eval3 α x = 0 →
      coordPhi a b (c + a + b) tr' x = 0 := by
    intro x hx
    rw [← hrep']
    exact hzero_conj x hx
  -- Apply the two diagonal-slice arguments to the original and transformed
  -- coordinates, and convert their affine descriptions to `I(α)`.
  have hbI : b ∈ Ialpha F α := mem_Ialpha_of_affine α b (fun s =>
    coordinate_affine_X α a b c tr htr hzero_coord s)
  have hcI : c ∈ Ialpha F α := mem_Ialpha_of_affine α c (fun s =>
    coordinate_affine_Y α a b c tr htr hzero_coord s)
  have hc'I : c + a + b ∈ Ialpha F α := mem_Ialpha_of_affine α (c + a + b)
    (fun s => coordinate_affine_Y α a b (c + a + b) tr' htr' hzero_coord' s)
  have haI : a ∈ Ialpha F α := by
    have hmem := Submodule.sub_mem (Ialpha F α)
      (Submodule.sub_mem (Ialpha F α) hc'I hcI) hbI
    have heq : (c + a + b) - c - b = a := by abel
    rw [heq] at hmem
    exact hmem
  -- The intersection hypothesis makes all three vectors scalar multiples.
  rw [hI] at haI hbI hcI
  obtain ⟨A, ha⟩ := (mem_span_singleton_iff_vec α a).mp haI
  obtain ⟨B, hb⟩ := (mem_span_singleton_iff_vec α b).mp hbI
  obtain ⟨C, hc⟩ := (mem_span_singleton_iff_vec α c).mp hcI
  have hmem := coordPhi_mem_sup_of_scalar α a b c tr htr A B C ha hb hc
  rw [hrep] at hmem
  exact hmem

/-- Rank four forces `I(α)=Fα` by the proved intersection lemma. -/
lemma Ialpha_eq_span_of_rf3_eq_four {α : P3c F} (hα : α ≠ 0)
    (hrf : rf3 α = 4) : Ialpha F α = Submodule.span F {α} := by
  have hnot : ¬ (Cplus α = 0 ∧ Cminus α = 0) := by
    intro hT
    have hthree := (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).1 hT
    have hfourthree : (4 : ℕ) = 3 := hrf.symm.trans hthree
    norm_num at hfourthree
  by_cases hS : sum3 α = 0
  · have hCp : Cplus α ≠ 0 := by
      intro hCp
      apply hnot
      refine ⟨hCp, ?_⟩
      have hsum := sum3_eq_Cplus_add_Cminus α
      rw [hS, hCp, zero_add] at hsum
      exact hsum.symm
    exact (paper_lem_intersection F α hα).2.1 hS hCp
  · exact (paper_lem_intersection F α hα).1 hS

/-- `prop:char2-all`, with the invariance corollary as its sole remaining
hypothesis. -/
theorem paper_prop_char2_all_of_invariant
    (hinv : Statement_char2_invariant.{u}) : Statement_char2_all.{u} := by
  intro F _ _ ht α hrf
  have hα : α ≠ 0 := ne_zero_of_rf3_eq_four hrf
  apply isFZPD3_of_dual_le_sup_trace_of_rf α hrf
  exact dual_le_sup_trace_of_invariant hinv α (Ialpha_eq_span_of_rf3_eq_four hα hrf) ht

end Zpd.FzpdM2.Char2All

