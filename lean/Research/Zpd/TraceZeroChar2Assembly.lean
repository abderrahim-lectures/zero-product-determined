import Research.Zpd.TraceZeroChar2Certificates
import Research.Zpd.TraceZeroChar2Reduction

/-!
# Cyclic assembly of the characteristic-two trace-zero certificates

The three cyclic hyperplanes are permuted by an explicit `G₃` relabelling.
Consequently the H1 certificates suffice on all three hyperplanes; the
vanishing of the displayed `phi0` on H3 does not need a separate certificate.
The final section isolates the only remaining analytic input as an explicit
Cartan factor bound.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

namespace Zpd.FzpdM2.TraceZeroChar2

open Zpd.FzpdM2 Zpd.FZPDM2

universe u
variable {F : Type u} [Field F]

/-- The coefficient vector obtained by cycling the three matrix arguments. -/
def cycleAlpha (A B C D : F) : P3c F :=
  ![D, C, B + C, A + D, A, B]

#print axioms Zpd.FzpdM2.TraceZeroChar2.cycleAlpha

/-- The explicit permutation `Zpd.w 2` realizes `cycleAlpha` in characteristic
 two.  The computational index table makes the six coefficient checks
 kernel-reducible. -/
lemma paperRelabel_w2_traceZero [CharP F 2] (A B C D : F) :
    paperRelabel3 (Zpd.w 2) (traceZeroAlpha A B C D) = cycleAlpha A B C D := by
  rw [Zpd.FZPDM2.OrbitDeg3.paperRelabel3_eq_actG3]
  change Zpd.FZPDM2.OrbitDeg3.actG3 (Zpd.FZPDM2.F2CensusM10.groupOf 2 false)
    (traceZeroAlpha A B C D) = cycleAlpha A B C D
  funext i
  simp only [Zpd.FZPDM2.OrbitDeg3.actG3]
  rw [Zpd.FZPDM2.F2CensusM10.customIdx_correct]
  fin_cases i <;>
    simp only [Zpd.FZPDM2.F2CensusM10.customIdx, Zpd.FZPDM2.F2CensusM10.idxNoRev,
      traceZeroAlpha, cycleAlpha, Matrix.cons_val_zero, Matrix.cons_val_zero',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true,
      ite_false, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, sub_eq_add_neg,
      Zpd.FZPDM2.LiePlane.neg_eq_self_char2]

#print axioms Zpd.FzpdM2.TraceZeroChar2.paperRelabel_w2_traceZero

/-- A cyclic relabelling is in the corrected projective `G₃` orbit. -/
lemma sameOrbit_cycleAlpha [CharP F 2] (A B C D : F) :
    SameG3OrbitPaper (cycleAlpha A B C D) (traceZeroAlpha A B C D) := by
  rw [← paperRelabel_w2_traceZero]
  exact Zpd.FZPDM2.OrbitDeg3.eqvGen_paperRelabel (Zpd.w 2) _

#print axioms Zpd.FzpdM2.TraceZeroChar2.sameOrbit_cycleAlpha

/-- In characteristic two, `cycleAlpha` is another trace-zero vector. -/
lemma cycleAlpha_eq_traceZero [CharP F 2] (A B C D : F) :
    cycleAlpha A B C D = traceZeroAlpha D C (B + C) (A + D) := by
  funext i
  fin_cases i <;>
    simp only [cycleAlpha, traceZeroAlpha, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
      sub_eq_add_neg, Zpd.FZPDM2.LiePlane.neg_eq_self_char2] <;>
    ring_nf <;> reduce_mod_char!

#print axioms Zpd.FzpdM2.TraceZeroChar2.cycleAlpha_eq_traceZero

/-- Evaluation of the cycled coefficients is evaluation after rotating the
 three matrix arguments. -/
lemma eval3_cycleAlpha [CharP F 2] (A B C D : F) (a b c : M2 F) :
    eval3 (cycleAlpha A B C D) (Zpd.FZPDM2.PaperDeg3.trip3 a b c) =
      eval3 (traceZeroAlpha A B C D) (Zpd.FZPDM2.PaperDeg3.trip3 c a b) := by
  rw [cycleAlpha_eq_traceZero, eval3_traceZeroAlpha, eval3_traceZeroAlpha]
  simp only [Zpd.FZPDM2.PaperDeg3.trip3_zero, Zpd.FZPDM2.PaperDeg3.trip3_one,
    Zpd.FZPDM2.PaperDeg3.trip3_two, sub_eq_add_neg,
    Zpd.FZPDM2.LiePlane.neg_eq_self_char2]
  ring_nf
  reduce_mod_char!
  module

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_cycleAlpha

/-- The generic H1 zero: its first matrix is obtained by clearing the unique
 off-diagonal coefficient in the fixed-pair slice. -/
lemma eval3_h1General [CharP F 2] (A B D : F) (hAB : A + B ≠ 0) :
    eval3 (traceZeroAlpha A B (A + B) D)
      (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((A + D) / (A + B)) 0 0 1)
        (mat4 0 0 1 0) (mat4 0 1 0 0)) = 0 := by
  rw [eval3_traceZeroAlpha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero,
      Zpd.FZPDM2.PaperDeg3.trip3_one, Zpd.FZPDM2.PaperDeg3.trip3_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_zero',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.zero_apply] <;>
    field_simp [hAB] <;> ring_nf <;> reduce_mod_char! <;> rfl

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_h1General

/-- The H1 diagonal boundary zero. -/
lemma eval3_h1Diagonal [CharP F 2] (B D : F) (hB : B ≠ 0) :
    eval3 (traceZeroAlpha B B 0 D)
      (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 ((B + D) / B) 0 1 0)
        (mat4 0 0 1 0) (mat4 0 1 0 1)) = 0 := by
  rw [eval3_traceZeroAlpha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero,
      Zpd.FZPDM2.PaperDeg3.trip3_one, Zpd.FZPDM2.PaperDeg3.trip3_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_zero',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.zero_apply] <;>
    field_simp [hB] <;> ring_nf <;> reduce_mod_char! <;> rfl

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_h1Diagonal

/-- The H1 origin boundary zero. -/
lemma eval3_h1Origin [CharP F 2] (D : F) :
    eval3 (traceZeroAlpha 0 0 0 D)
      (Zpd.FZPDM2.PaperDeg3.trip3 (mat4 1 0 1 0)
        (mat4 0 0 1 0) (mat4 1 1 0 0)) = 0 := by
  rw [eval3_traceZeroAlpha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mat4, Zpd.FZPDM2.PaperDeg3.trip3_zero,
      Zpd.FZPDM2.PaperDeg3.trip3_one, Zpd.FZPDM2.PaperDeg3.trip3_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_zero',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.zero_apply] <;>
    ring_nf <;> reduce_mod_char! <;> rfl

#print axioms Zpd.FzpdM2.TraceZeroChar2.eval3_h1Origin


/-- The only remaining functional-classification input.  It says that every
 zero-preserving functional lies in the four-dimensional space spanned by the
 contractions and `phi0`; no positivity is assumed in this definition. -/
def CartanFactorBound (K : Type u) [Field K] : Prop :=
  ∀ [CharP K 2] (A B C D : K) (φ : WGen K 3),
    (∀ x : Fin 3 → M2 K, eval3 (traceZeroAlpha A B C D) x = 0 → φ x = 0) →
    ∃ (τ : M2 K →ₗ[K] K) (k : K), ∀ x : Fin 3 → M2 K,
      φ x = τ (eval3 (traceZeroAlpha A B C D) x) + k * phi0 A B C D x

#print axioms Zpd.FzpdM2.TraceZeroChar2.CartanFactorBound

/-- A separating zero kills the `phi0` coefficient in the Cartan factor
 bound, leaving exactly the required contraction representation. -/
theorem isFZPD3_of_cartanFactorBound [CharP F 2]
    (hbound : CartanFactorBound F) (A B C D : F)
    (hsep : ∃ z : Fin 3 → M2 F, eval3 (traceZeroAlpha A B C D) z = 0 ∧
      phi0 A B C D z ≠ 0) : IsFZPD3 (traceZeroAlpha A B C D) := by
  rw [Zpd.FZPDM2.M7.isFZPD3_iff_toML3]
  intro φ hφ
  have hφ' : ∀ x : Fin 3 → M2 F, eval3 (traceZeroAlpha A B C D) x = 0 → φ x = 0 := by
    intro x hx
    apply hφ
    rw [Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
    exact hx
  obtain ⟨τ, k, hrepr⟩ := hbound A B C D φ hφ'
  obtain ⟨z, hz, hp⟩ := hsep
  have hk : k = 0 := by
    have hzval := hrepr z
    rw [hz, hφ' z hz] at hzval
    simp only [map_zero, zero_add] at hzval
    exact (mul_eq_zero.mp hzval.symm).resolve_right hp
  refine ⟨τ, fun x => ?_⟩
  have hx := hrepr x
  rw [hk, zero_mul, add_zero] at hx
  rw [Zpd.FZPDM2.PaperDeg3.eval3_eq_toML3]
  exact hx

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_of_cartanFactorBound

/-- Positivity on H1 from the general, diagonal and origin certificates. -/
theorem isFZPD3_of_h1 [CharP F 2]
    (hbound : CartanFactorBound F) (A B C D : F)
    (hC : C = A + B) (hBD : B + D ≠ 0) :
    IsFZPD3 (traceZeroAlpha A B C D) := by
  subst C
  by_cases hAB : A + B = 0
  · have hA : A = B := (eq_neg_of_add_eq_zero_left hAB).trans
      (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 B)
    subst A
    by_cases hB : B = 0
    · subst B
      have hD : D ≠ 0 := by simpa only [zero_add] using hBD
      apply isFZPD3_of_cartanFactorBound hbound
      refine ⟨_, (by simpa only [add_zero] using eval3_h1Origin D), ?_⟩
      simp only [add_zero]
      rw [phi0_h1Origin 0 0 0 D]
      exact pow_ne_zero 2 hD
    · apply isFZPD3_of_cartanFactorBound hbound
      refine ⟨_, (by simpa only [hAB] using eval3_h1Diagonal B D hB), ?_⟩
      rw [hAB, phi0_h1Diagonal B B 0 D hB]
      exact div_ne_zero (pow_ne_zero 3 hBD) hB
  · apply isFZPD3_of_cartanFactorBound hbound
    refine ⟨_, eval3_h1General A B D hAB, ?_⟩
    rw [phi0_h1General A B (A + B) D hAB]
    exact div_ne_zero (pow_ne_zero 3 hBD) hAB

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_of_h1

/-- Positivity when all three hyperplane factors are nonzero. -/
theorem isFZPD3_of_all_factors_ne [CharP F 2]
    (hbound : CartanFactorBound F) (A B C D : F)
    (h1 : A + B + C ≠ 0) (h2 : B + D ≠ 0) (h3 : A + C + D ≠ 0) :
    IsFZPD3 (traceZeroAlpha A B C D) := by
  apply isFZPD3_of_cartanFactorBound hbound
  refine ⟨genericTriple A B C D, eval3_genericTriple A B C D, ?_⟩
  rw [phi0_genericTriple]
  exact mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero 3 h3)

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_of_all_factors_ne

/-- On H1, the off-Lie hypothesis is exactly the remaining factor `B+D ≠ 0`. -/
theorem memLiePlane_traceZero_of_h1_h2 [CharP F 2] (A B C D : F)
    (hne : traceZeroAlpha A B C D ≠ 0)
    (hC : C = A + B) (hBD : B + D = 0) :
    MemLiePlane (traceZeroAlpha A B C D) := by
  have hDB : D = B := by
    rw [← Zpd.FZPDM2.LiePlane.add_self_char2 B] at hBD
    exact add_left_cancel hBD
  have hab : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hA : A = 0
    · by_cases hB : B = 0
      · exfalso
        apply hne
        have hC0 : C = 0 := by rw [hC, hA, hB]; ring
        have hD0 : D = 0 := hDB.trans hB
        funext i
        fin_cases i <;>
          simp only [traceZeroAlpha, hA, hB, hC0, hD0, Matrix.cons_val_zero,
            Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
            Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons,
            Matrix.tail_cons, Pi.zero_apply, neg_zero, sub_zero]
      · exact Or.inr hB
    · exact Or.inl hA
  refine ⟨A, B, hab, ?_⟩
  rw [hDB, hC]
  funext i
  fin_cases i <;>
    simp only [traceZeroAlpha, lieAlpha, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
      sub_eq_add_neg, Zpd.FZPDM2.LiePlane.neg_eq_self_char2] <;>
    ring_nf <;> reduce_mod_char!

#print axioms Zpd.FzpdM2.TraceZeroChar2.memLiePlane_traceZero_of_h1_h2

/-- A cycled trace-zero vector is nonzero exactly when the original is. -/
lemma cycleAlpha_ne_zero [CharP F 2] {A B C D : F}
    (hne : traceZeroAlpha A B C D ≠ 0) : cycleAlpha A B C D ≠ 0 := by
  rw [← paperRelabel_w2_traceZero]
  change Zpd.FZPDM2.OrbitDeg3.actG3 (Zpd.w 2, 1) (traceZeroAlpha A B C D) ≠ 0
  rw [ne_eq, Zpd.FZPDM2.OrbitDeg3.actG3_eq_zero_iff]
  exact hne

#print axioms Zpd.FzpdM2.TraceZeroChar2.cycleAlpha_ne_zero

/-- The complete off-Lie case split.  H1 is direct, H2 uses one cycle and H3
 uses two; no separating value of the original `phi0` on H3 is claimed. -/
theorem isFZPD3_offLie_of_cartanFactorBound [CharP F 2]
    (hbound : CartanFactorBound F) (A B C D : F)
    (hne : traceZeroAlpha A B C D ≠ 0)
    (hlie : ¬ MemLiePlane (traceZeroAlpha A B C D)) :
    IsFZPD3 (traceZeroAlpha A B C D) := by
  by_cases h1 : A + B + C = 0
  · have hC : C = A + B := by
      have h := eq_neg_of_add_eq_zero_right h1
      rw [Zpd.FZPDM2.LiePlane.neg_eq_self_char2] at h
      exact h
    have h2 : B + D ≠ 0 := by
      intro h2
      exact hlie (memLiePlane_traceZero_of_h1_h2 A B C D hne hC h2)
    exact isFZPD3_of_h1 hbound A B C D hC h2
  · by_cases h3 : A + C + D = 0
    · -- H3: the twice-cycled parameters are `(A+D,B+C,B,A)`.
      have hAD : A + D = C := by
        have h3' : A + D + C = 0 := by
          rw [show A + D + C = A + C + D by ring]
          exact h3
        exact (eq_neg_of_add_eq_zero_left h3').trans
          (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 C)
      have hc := isFZPD3_of_h1 hbound (A + D) (B + C) B A (by
        rw [hAD]
        ring_nf
        reduce_mod_char!) (by
          rw [show B + C + A = A + B + C by ring]
          exact h1)
      have hCB : C + (B + C) = B := by
        ring_nf
        reduce_mod_char!
      have hDA : D + (A + D) = A := by
        ring_nf
        reduce_mod_char!
      have hc' : IsFZPD3 (traceZeroAlpha (A + D) (B + C)
          (C + (B + C)) (D + (A + D))) := by
        rwa [hCB, hDA]
      rw [← cycleAlpha_eq_traceZero D C (B + C) (A + D)] at hc'
      have hβ := (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit
        (sameOrbit_cycleAlpha D C (B + C) (A + D))).mp hc'
      rw [← cycleAlpha_eq_traceZero A B C D] at hβ
      exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit
        (sameOrbit_cycleAlpha A B C D)).mp hβ
    · by_cases h2 : B + D = 0
      · -- H2: one cycle puts the form on H1 and H3 in the second factor.
        have hB : B = D := (eq_neg_of_add_eq_zero_left h2).trans
          (Zpd.FZPDM2.LiePlane.neg_eq_self_char2 D)
        have hc := isFZPD3_of_h1 hbound D C (B + C) (A + D) (by
          rw [hB]) (by
            rw [show C + (A + D) = A + C + D by ring]
            exact h3)
        rw [← cycleAlpha_eq_traceZero] at hc
        exact (Zpd.FzpdM2.G3Invariance.isFZPD3_of_sameG3Orbit
          (sameOrbit_cycleAlpha A B C D)).mp hc
      · exact isFZPD3_of_all_factors_ne hbound A B C D h1 h2 h3

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_offLie_of_cartanFactorBound

/-- The exact ledger proposition follows from the single Cartan factor bound. -/
theorem statement_trace_zero_char2_of_cartanFactorBound
    (hbound : ∀ (K : Type u) [Field K], CartanFactorBound K) :
    Statement_trace_zero_char2.{u} := by
  apply statement_trace_zero_char2_of_offLie
  intro K _field _char α hT hne hlie
  rcases hT with ⟨A, B, C, D, rfl⟩
  exact isFZPD3_offLie_of_cartanFactorBound (hbound K) A B C D hne hlie

#print axioms Zpd.FzpdM2.TraceZeroChar2.statement_trace_zero_char2_of_cartanFactorBound

end Zpd.FzpdM2.TraceZeroChar2
