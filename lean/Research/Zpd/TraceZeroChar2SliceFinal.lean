import Research.Zpd.TraceZeroChar2Assembly
import Research.Zpd.FzpdM2Char2AllFinal

/-!
# Characteristic-two trace-zero classification from the slice invariant

The old Cartan-factor reduction is not used here. The proved characteristic-two
conjugation invariant and intersection lemma put every zero-preserving
functional in `U_f + span{T₊,T₋}` off the exceptional Lie line. Two explicit
zeros then eliminate the trace coefficients. `(E₁₁,E₁₁,E₁₁)` is a universal
zero on the trace-zero plane with trace pair `(1,1)`. The second zero has
nonzero sum of its two cyclic traces.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace Zpd.FzpdM2.TraceZeroChar2

open Zpd.FzpdM2 Zpd.FZPDM2

universe u
variable {F : Type u} [Field F]

/-- The sum of the two cyclic traces of a matrix triple. -/
def cyclicTraceSum (z : Fin 3 → M2 F) : F :=
  traceM (z 0 * z 1 * z 2) + traceM (z 0 * z 2 * z 1)

#print axioms Zpd.FzpdM2.TraceZeroChar2.cyclicTraceSum

/-- The diagonal idempotent triple, a universal zero on the trace-zero plane. -/
def e11Triple (F : Type u) [Field F] : Fin 3 → M2 F :=
  Zpd.FZPDM2.PaperDeg3.trip3 (mat4 0 0 0 1) (mat4 0 0 0 1) (mat4 0 0 0 1)

#print axioms Zpd.FzpdM2.TraceZeroChar2.e11Triple

/-- Every word at `e11Triple` is `E₁₁`, so the six coefficients cancel. -/
lemma eval3_e11Triple (A B C D : F) :
    eval3 (traceZeroAlpha A B C D) (e11Triple F) = 0 := by
  rw [eval3_traceZeroAlpha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [e11Triple, mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero,
      Zpd.FZPDM2.PaperDeg3.trip3_one, Zpd.FZPDM2.PaperDeg3.trip3_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    ring

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_e11Triple

/-- Both cyclic traces at `e11Triple` are one. -/
lemma cyclicTraceSum_e11Triple : cyclicTraceSum (e11Triple F) = 1 + 1 := by
  simp only [cyclicTraceSum, e11Triple, mat4,
    Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
    Zpd.FZPDM2.PaperDeg3.trip3_two, traceM, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue]
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul]

#print axioms Zpd.FzpdM2.TraceZeroChar2.cyclicTraceSum_e11Triple

/-- The trace pair of the diagonal idempotent triple is `(1,1)`. -/
lemma tracePair_e11Triple :
    tracePair ((e11Triple F) 0) ((e11Triple F) 1) ((e11Triple F) 2) = (1, 1) := by
  apply Prod.ext <;>
    norm_num [tracePair, traceM, e11Triple, mat4,
      Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
      Zpd.FZPDM2.PaperDeg3.trip3_two, Matrix.mul_apply, Fin.sum_univ_two]

#print axioms Zpd.FzpdM2.TraceZeroChar2.tracePair_e11Triple

/-- Rotating a triple does not change the sum of its two cyclic traces. -/
lemma cyclicTraceSum_rotate (a b c : M2 F) :
    cyclicTraceSum (Zpd.FZPDM2.PaperDeg3.trip3 c a b) =
      cyclicTraceSum (Zpd.FZPDM2.PaperDeg3.trip3 a b c) := by
  simp only [cyclicTraceSum, Zpd.FZPDM2.PaperDeg3.trip3_zero,
    Zpd.FZPDM2.PaperDeg3.trip3_one, Zpd.FZPDM2.PaperDeg3.trip3_two]
  rw [Zpd.FZPDM2.PaperDeg3.traceM_cyclic c a b,
    Zpd.FZPDM2.PaperDeg3.traceM_cyclic2 c b a]

#print axioms Zpd.FzpdM2.TraceZeroChar2.cyclicTraceSum_rotate

/-- Positivity from the slice inclusion and a zero with nonzero cyclic-trace
sum. The idempotent triple gives `λ+μ=0`; the second zero kills both. -/
theorem isFZPD3_of_dual_le_sup_trace_of_good_zero
    (α : P3c F) [CharP F 2]
    (hred : (Ef (coeffP3 α)).dualCoannihilator ≤
      Uf (coeffP3 α) ⊔
        Submodule.span F {TplusForm (F := F), TminusForm (F := F)})
    (A B C D : F) (hα : α = traceZeroAlpha A B C D)
    (hz : ∃ z : Fin 3 → M2 F, eval3 α z = 0 ∧ cyclicTraceSum z ≠ 0) :
    IsFZPD3 α := by
  -- Expand an arbitrary zero-preserving functional using the slice inclusion.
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
  -- Evaluate that decomposition at any zero of the original form.
  have heq_of_zero : ∀ z : Fin 3 → M2 F, eval3 α z = 0 →
      lam * traceM (z 0 * z 1 * z 2) +
        mu * traceM (z 0 * z 2 * z 1) = 0 := by
    intro z hz0
    have hzeval : evalMap (coeffP3 α) z = 0 := by
      rw [Zpd.FzpdM2.Char2All.evalMap_coeffP3_apply]
      exact hz0
    have hφz : φ z = 0 := hφ z hzeval
    have huz : ufMap (coeffP3 α) τ z = 0 := by
      rw [ufMap_apply, hzeval]
      exact τ.map_zero
    have heval := congrArg (fun ψ : WGen F 3 => ψ z) hdecomp
    simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply,
      smul_eq_mul, Zpd.FzpdM2.Char2All.TplusForm_eval,
      Zpd.FzpdM2.Char2All.TminusForm_eval] at heval
    rw [hφz, huz] at heval
    simp only [zero_add] at heval
    exact heval.symm
  -- The idempotent zero identifies the two coefficients.
  have hzE : eval3 α (e11Triple F) = 0 := by
    rw [hα]
    exact eval3_e11Triple A B C D
  have hunit := heq_of_zero (e11Triple F) hzE
  have hsum : lam + mu = 0 := by
    have ht := tracePair_e11Triple (F := F)
    have hp : traceM ((e11Triple F) 0 * (e11Triple F) 1 * (e11Triple F) 2) = 1 :=
      congrArg Prod.fst ht
    have hq : traceM ((e11Triple F) 0 * (e11Triple F) 2 * (e11Triple F) 1) = 1 :=
      congrArg Prod.snd ht
    rw [hp, hq, mul_one, mul_one] at hunit
    exact hunit
  have hlm : lam = mu := by
    exact (eq_neg_of_add_eq_zero_left hsum).trans
      (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 mu)
  -- The second zero is independent of the idempotent trace direction.
  obtain ⟨z, hz0, hne⟩ := hz
  have hsecond := heq_of_zero z hz0
  rw [hlm] at hsecond
  have hfactor : mu * cyclicTraceSum z = 0 := by
    simp only [cyclicTraceSum]
    linear_combination hsecond
  have hmu : mu = 0 := (mul_eq_zero.mp hfactor).resolve_right hne
  have hlam : lam = 0 := hlm.trans hmu
  -- Both trace terms disappear, so the original functional is a contraction.
  refine ⟨τ, ?_⟩
  have hφeq : φ = ufMap (coeffP3 α) τ := by
    rw [hdecomp, hlam, hmu]
    simp only [zero_smul, add_zero]
  intro x
  rw [hφeq, ufMap_apply, Zpd.FzpdM2.Char2All.evalMap_coeffP3_apply]

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_of_dual_le_sup_trace_of_good_zero

/-- The generic cofactor zero has the product of the three hyperplane factors
as its cyclic-trace sum. -/
lemma cyclicTraceSum_genericTriple [CharP F 2] (A B C D : F) :
    cyclicTraceSum (genericTriple A B C D) =
      (A + B + C) * (B + D) * (A + C + D) := by
  simp only [cyclicTraceSum, genericTriple, genericV0, genericV2, mat4,
    Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
    Zpd.FZPDM2.PaperDeg3.trip3_two, traceM, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
    Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue]
  ring_nf
  reduce_mod_char!

#print axioms Zpd.FzpdM2.TraceZeroChar2.cyclicTraceSum_genericTriple

/-- A good zero on the first hyperplane, including its boundary strata. -/
theorem exists_good_zero_h1 [CharP F 2] (A B C D : F)
    (hC : C = A + B) (hBD : B + D ≠ 0) :
    ∃ z : Fin 3 → M2 F, eval3 (traceZeroAlpha A B C D) z = 0 ∧
      cyclicTraceSum z ≠ 0 := by
  subst C
  by_cases hAB : A + B = 0
  · have hA : A = B := (eq_neg_of_add_eq_zero_left hAB).trans
      (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 B)
    subst A
    by_cases hB : B = 0
    · subst B
      let z : Fin 3 → M2 F := Zpd.FZPDM2.PaperDeg3.trip3 (mat4 1 0 1 0)
        (mat4 0 0 1 0) (mat4 1 1 0 0)
      refine ⟨z, by simpa only [add_zero] using eval3_h1Origin D, ?_⟩
      have htrace : cyclicTraceSum z = 1 := by
        simp only [cyclicTraceSum, z, mat4,
          Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
          Zpd.FZPDM2.PaperDeg3.trip3_two, traceM, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_zero',
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
          Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue]
        simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul]
      rw [htrace]
      exact one_ne_zero
    · let z : Fin 3 → M2 F := Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((B + D) / B) 0 1 0)
        (mat4 0 0 1 0) (mat4 0 1 0 1)
      refine ⟨z, by simpa only [hAB] using eval3_h1Diagonal B D hB, ?_⟩
      have htrace : cyclicTraceSum z = (B + D) / B := by
        simp only [cyclicTraceSum, z, mat4,
          Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
          Zpd.FZPDM2.PaperDeg3.trip3_two, traceM, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_zero',
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
          Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue]
        field_simp [hB]
        ring_nf
      rw [htrace]
      exact div_ne_zero hBD hB
  · let z : Fin 3 → M2 F := Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((A + D) / (A + B)) 0 0 1)
      (mat4 0 0 1 0) (mat4 0 1 0 0)
    refine ⟨z, eval3_h1General A B D hAB, ?_⟩
    have htrace : cyclicTraceSum z = (B + D) / (A + B) := by
      simp only [cyclicTraceSum, z, mat4,
        Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
        Zpd.FZPDM2.PaperDeg3.trip3_two, traceM, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_zero',
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      field_simp [hAB]
      ring_nf
      reduce_mod_char!
    rw [htrace]
    exact div_ne_zero hBD hAB

#print axioms Zpd.FzpdM2.TraceZeroChar2.exists_good_zero_h1

/-- A good zero for the cycled coefficient vector pulls back by rotation. -/
theorem exists_good_zero_of_cycle [CharP F 2] (A B C D : F)
    (h : ∃ z : Fin 3 → M2 F, eval3 (cycleAlpha A B C D) z = 0 ∧
      cyclicTraceSum z ≠ 0) :
    ∃ z : Fin 3 → M2 F, eval3 (traceZeroAlpha A B C D) z = 0 ∧
      cyclicTraceSum z ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := h
  let a := z 0
  let b := z 1
  let c := z 2
  have hz' : z = Zpd.FZPDM2.PaperDeg3.trip3 a b c := by
    funext i
    fin_cases i <;> rfl
  rw [hz'] at hz hne
  refine ⟨Zpd.FZPDM2.PaperDeg3.trip3 c a b, ?_, ?_⟩
  · rw [← eval3_cycleAlpha A B C D a b c]
    exact hz
  · rw [cyclicTraceSum_rotate]
    exact hne

#print axioms Zpd.FzpdM2.TraceZeroChar2.exists_good_zero_of_cycle

/-- Off the exceptional line, the intersection lemma and characteristic-two
invariant give the trace-slice inclusion. -/
theorem dual_le_sup_trace_of_not_exceptional [CharP F 2]
    (α : P3c F) (hne : α ≠ 0) (ht : MoreThanTwo (F := F))
    (hno : ¬ ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ α = b • excVec q) :
    (Ef (coeffP3 α)).dualCoannihilator ≤
      Uf (coeffP3 α) ⊔
        Submodule.span F {TplusForm (F := F), TminusForm (F := F)} := by
  have hI : Ialpha F α = Submodule.span F {α} :=
    Ialpha_eq_span_of_not_exceptional hne hno
  exact Zpd.FzpdM2.Char2All.dual_le_sup_trace_of_invariant
    Zpd.FzpdM2.Char2Invariant.paper_char2_invariant α hI ht

#print axioms Zpd.FzpdM2.TraceZeroChar2.dual_le_sup_trace_of_not_exceptional

/-- A characteristic-two exceptional-line vector lies in the Lie plane. -/
lemma memLiePlane_of_exceptional [CharP F 2] {α : P3c F}
    (h : ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ α = b • excVec q) :
    MemLiePlane α := by
  obtain ⟨b, q, hb, hq0, hq1, rfl⟩ := h
  refine ⟨b * q, b, Or.inr hb, ?_⟩
  rw [excVec_eq_bang]
  funext i
  fin_cases i <;>
    simp only [lieAlpha, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, sub_eq_add_neg,
      Zpd.FZPDM2.LiePlane.neg_eq_self_char2] <;>
    ring

#print axioms Zpd.FzpdM2.TraceZeroChar2.memLiePlane_of_exceptional

/-- Off-Lie positivity for a field with more than two elements. -/
theorem isFZPD3_offLie_of_moreThanTwo [CharP F 2]
    (A B C D : F) (hne : traceZeroAlpha A B C D ≠ 0)
    (hlie : ¬ MemLiePlane (traceZeroAlpha A B C D))
    (ht : MoreThanTwo (F := F)) :
    IsFZPD3 (traceZeroAlpha A B C D) := by
  have hno : ¬ ∃ b q : F, b ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      traceZeroAlpha A B C D = b • excVec q := by
    intro h
    exact hlie (memLiePlane_of_exceptional h)
  have hred := dual_le_sup_trace_of_not_exceptional
    (traceZeroAlpha A B C D) hne ht hno
  apply isFZPD3_of_dual_le_sup_trace_of_good_zero
    (traceZeroAlpha A B C D) hred A B C D rfl
  by_cases h1 : A + B + C = 0
  · have hC : C = A + B := by
      have h := eq_neg_of_add_eq_zero_right h1
      rw [Zpd.FZPDM2.LiePlane.neg_eq_self_char2] at h
      exact h
    have h2 : B + D ≠ 0 := by
      intro h2
      exact hlie (memLiePlane_traceZero_of_h1_h2 A B C D hne hC h2)
    exact exists_good_zero_h1 A B C D hC h2
  · by_cases h3 : A + C + D = 0
    · apply exists_good_zero_of_cycle A B C D
      rw [cycleAlpha_eq_traceZero]
      apply exists_good_zero_of_cycle D C (B + C) (A + D)
      rw [cycleAlpha_eq_traceZero]
      have hAD : A + D = C := by
        have h3' : A + D + C = 0 := by
          rw [show A + D + C = A + C + D by ring]
          exact h3
        exact (eq_neg_of_add_eq_zero_left h3').trans
          (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 C)
      apply exists_good_zero_h1
      · rw [hAD]
      · have heq : B + C + (D + (A + D)) = A + B + C := by
          ring_nf
          reduce_mod_char!
        rw [heq]
        exact h1
    · by_cases h2 : B + D = 0
      · apply exists_good_zero_of_cycle A B C D
        rw [cycleAlpha_eq_traceZero]
        have hB : B = D := (eq_neg_of_add_eq_zero_left h2).trans
          (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 D)
        apply exists_good_zero_h1
        · rw [hB]
        · rw [show C + (A + D) = A + C + D by ring]
          exact h3
      · refine ⟨genericTriple A B C D, eval3_genericTriple A B C D, ?_⟩
        rw [cyclicTraceSum_genericTriple]
        exact mul_ne_zero (mul_ne_zero h1 h2) h3

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_offLie_of_moreThanTwo

/-- **`prop:trace-zero-char2`**, unconditionally and in the exact statement. -/
theorem paper_prop_trace_zero_char2 : Statement_trace_zero_char2.{u} := by
  apply statement_trace_zero_char2_of_offLie
  intro K _field _char α hT hne hlie
  by_cases hcard : Nat.card K = 2
  · exact isFZPD3_of_memT_of_card_two hcard α hT hne
  · have ht : MoreThanTwo (F := K) :=
      Zpd.FzpdM2.UniformAssembly.moreThanTwo_of_card_ne_two hcard
    rcases hT with ⟨A, B, C, D, rfl⟩
    exact isFZPD3_offLie_of_moreThanTwo A B C D hne hlie ht

#print axioms Zpd.FzpdM2.TraceZeroChar2.paper_prop_trace_zero_char2

end Zpd.FzpdM2.TraceZeroChar2
