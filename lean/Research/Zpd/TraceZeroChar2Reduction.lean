import Research.Zpd.FzpdM2LiePlane
import Research.Zpd.FzpdM2F2CensusMainM10
import Research.Zpd.UniformDeg3Assembly

/-!
# Reduction of the characteristic-two trace-zero classification

This file isolates the precise remaining positivity input for
`prop:trace-zero-char2`.  The Lie-plane case is discharged by the already
proved `thm:lie-plane`, and the negative direction is the already proved
`thm:char2-family` together with scaling invariance.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.TraceZeroChar2

open Zpd.FzpdM2 Zpd.FZPDM2

universe u

variable {F : Type u} [Field F]

/-- Every Lie-plane vector belongs to the trace-zero plane in characteristic
 two.  The two apparent sign changes disappear since `-x = x`. -/
lemma memT_lieAlpha [CharP F 2] (a b : F) :
    MemT (lieAlpha (F := F) a b) := by
  -- Use the displayed parameters `(a,b,a+b,b)`.
  refine ⟨a, b, a + b, b, ?_⟩
  -- Compare all six coefficients and normalize the characteristic-two signs.
  funext i
  fin_cases i <;>
    simp only [lieAlpha, traceZeroAlpha, LiePlane.neg_eq_self_char2,
      sub_eq_add_neg, Matrix.cons_val_zero, Matrix.cons_val_zero',
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.cons_val] <;>
    ring_nf <;> reduce_mod_char!

#print axioms Zpd.FzpdM2.TraceZeroChar2.memT_lieAlpha

/-- On the Lie plane, failure of `f`-zpd is exactly the stated scalar-family
 condition.  This is an unconditional theorem, not an extra hypothesis. -/
theorem not_isFZPD3_iff_exists_smul_char2Alpha_of_memLiePlane
    [CharP F 2] {α : P3c F} (hα : MemLiePlane α) :
    (¬ IsFZPD3 α ↔ ∃ (t : F) (c : F), t ≠ 0 ∧ t ≠ 1 ∧ c ≠ 0 ∧
      α = c • char2Alpha t) := by
  -- Extract the Lie coordinates and their nonzeroness hypothesis.
  rcases hα with ⟨a, b, hab, rfl⟩
  constructor
  · -- The proved Lie-plane theorem forces all three coordinates to be nonzero.
    intro hneg
    have hall := (LiePlane.paper_thm_lie_plane F a b hab).mp hneg
    refine ⟨a⁻¹ * b, a, mul_ne_zero (inv_ne_zero hall.1) hall.2.1, ?_, hall.1,
      Zpd.FZPDM2.Witness.lieAlpha_eq_smul_char2Alpha hall.1⟩
    -- If `b/a = 1`, then `b = a`, contradicting `a + b ≠ 0` in char two.
    intro ht
    apply hall.2.2
    have hba : b = a := by
      have hmul := congrArg (fun x : F => a * x) ht
      rw [← mul_assoc, mul_inv_cancel₀ hall.1, one_mul, mul_one] at hmul
      exact hmul
    rw [hba]
    exact LiePlane.add_self_char2 a
  · -- The reverse implication is the previously proved negative direction.
    rintro ⟨t, c, ht0, ht1, hc, hform⟩
    exact Zpd.FZPDM2.Witness.not_isFZPD3_of_eq_smul_char2Alpha
      ht0 ht1 hc hform

#print axioms Zpd.FzpdM2.TraceZeroChar2.not_isFZPD3_iff_exists_smul_char2Alpha_of_memLiePlane

/-- The full characteristic-two trace-zero proposition follows from the single
 remaining assertion that every nonzero trace-zero form outside the Lie plane
 is `f`-zpd.  No part of that positivity assertion is assumed by the previous
 theorems in this file. -/
theorem statement_trace_zero_char2_of_offLie
    (hoff : ∀ (K : Type u) [Field K] [CharP K 2] (α : P3c K),
      MemT α → α ≠ 0 → ¬ MemLiePlane α → IsFZPD3 α) :
    Statement_trace_zero_char2.{u} := by
  intro K _field _char α hT hne
  constructor
  · -- A negative form outside the Lie plane contradicts the positivity input.
    intro hneg
    by_cases hlie : MemLiePlane α
    · exact (not_isFZPD3_iff_exists_smul_char2Alpha_of_memLiePlane hlie).mp hneg
    · exact absurd (hoff K α hT hne hlie) hneg
  · -- The family-to-negative implication needs no positivity input.
    rintro ⟨t, c, ht0, ht1, hc, hform⟩
    exact Zpd.FZPDM2.Witness.not_isFZPD3_of_eq_smul_char2Alpha
      ht0 ht1 hc hform

#print axioms Zpd.FzpdM2.TraceZeroChar2.statement_trace_zero_char2_of_offLie

/-- A convenient equivalent formulation of the only missing forward step. -/
theorem not_isFZPD3_memLiePlane_of_offLie
    (hoff : ∀ (K : Type u) [Field K] [CharP K 2] (α : P3c K),
      MemT α → α ≠ 0 → ¬ MemLiePlane α → IsFZPD3 α)
    [CharP F 2] {α : P3c F} (hT : MemT α) (hne : α ≠ 0)
    (hneg : ¬ IsFZPD3 α) : MemLiePlane α := by
  -- Otherwise the off-Lie positivity hypothesis applies directly.
  by_contra hlie
  exact hneg (hoff F α hT hne hlie)

#print axioms Zpd.FzpdM2.TraceZeroChar2.not_isFZPD3_memLiePlane_of_offLie


/-! ## The two-element case

The canonical binary census sends every trace-zero vector to one of three
positive representatives.  We first expose the canonical representative as a
theorem rather than an existential witness, then check the sixteen parameter
tuples by kernel reduction.
-/

open Zpd.FZPDM2.F2CensusM10 Zpd.FZPDM2.PaperBits Zpd.FZPDM2.OrbitDeg3

/-- Explicit canonical-orbit form of the binary census. -/
lemma classify_zmod_explicit (α : P3c (ZMod 2)) :
    SameG3OrbitPaper α (coeffOfBits (F := ZMod 2)
      (censusBits (repOfCode (codeBits (bitsOfZMod2 α))))) := by
  -- Transport the input to its Boolean coefficient vector only on the left.
  conv_lhs => rw [← coeffOfBits_bitsOfZMod2 α]
  let p := permOfCode (codeBits (bitsOfZMod2 α))
  let r := revOfCode (codeBits (bitsOfZMod2 α))
  let k := repOfCode (codeBits (bitsOfZMod2 α))
  -- The stored table supplies a group element sending the canonical rep to α.
  have hcustom : customAct p r (censusBits k) = bitsOfZMod2 α := by
    exact customAct_table (bitsOfZMod2 α)
  have hfield : actG3 (groupOf p r) (coeffOfBits (F := ZMod 2) (censusBits k)) =
      coeffOfBits (F := ZMod 2) (bitsOfZMod2 α) := by
    rw [← coeffOfBits_customAct, hcustom]
  change SameG3OrbitPaper (coeffOfBits (F := ZMod 2) (bitsOfZMod2 α))
    (coeffOfBits (F := ZMod 2) (censusBits k))
  rw [← hfield]
  exact eqvGen_actG3 (groupOf p r) (coeffOfBits (F := ZMod 2) (censusBits k))

#print axioms Zpd.FzpdM2.TraceZeroChar2.classify_zmod_explicit

/-- Every nonzero trace-zero form over `ZMod 2` is `f`-zpd. -/
theorem isFZPD3_of_memT_zmod2 (α : P3c (ZMod 2))
    (hT : MemT α) (hne : α ≠ 0) : IsFZPD3 α := by
  -- Keep `α` in context so the canonical census can be applied before each
  -- concrete parameter substitution.
  rcases hT with ⟨A, B, C, D, hα⟩
  fin_cases A <;> fin_cases B <;> fin_cases C <;> fin_cases D
  all_goals
    have hk := classify_zmod_explicit α
    rw [hα] at hk
    rw [hα] at hne
    -- The all-zero tuple contradicts `hne`; the other fifteen tuples reduce to
    -- exactly the positive census classes `cr1`, `cr5`, or `cr7`.
    first
    | (exfalso; apply hne; funext i; fin_cases i <;> rfl)
    | (rw [hα]
       first
       | (change SameG3OrbitPaper _ (coeffOfBits (F := ZMod 2) coeff1) at hk
          exact isFZPD3_of_orbit hk (positive_1 (F := ZMod 2)))
       | (change SameG3OrbitPaper _ (coeffOfBits (F := ZMod 2) coeff5) at hk
          exact isFZPD3_of_orbit hk (positive_5 (F := ZMod 2)))
       | (change SameG3OrbitPaper _ (coeffOfBits (F := ZMod 2) coeff7) at hk
          exact isFZPD3_of_orbit hk (positive_7 (F := ZMod 2))))

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_of_memT_zmod2

/-- Trace-zero parametrizations are preserved by a coefficient-wise ring
 equivalence. -/
lemma memT_mapP3 {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {α : P3c K} (hT : MemT α) : MemT (mapP3 e α) := by
  -- Apply the equivalence to the four parameters.
  rcases hT with ⟨A, B, C, D, rfl⟩
  refine ⟨e A, e B, e C, e D, ?_⟩
  -- The ring equivalence commutes with the two sums and negations.
  funext i
  fin_cases i <;>
    simp only [mapP3, traceZeroAlpha, Matrix.cons_val_zero,
      Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
      Matrix.cons_val_succ', Matrix.cons_val, map_add, map_neg, map_sub]

#print axioms Zpd.FzpdM2.TraceZeroChar2.memT_mapP3

/-- Positivity on the trace-zero plane transports from `ZMod 2` to every
 two-element field. -/
theorem isFZPD3_of_memT_of_card_two {K : Type u} [Field K] [CharP K 2]
    (hcard : Nat.card K = 2) (α : P3c K) (hT : MemT α) (hne : α ≠ 0) :
    IsFZPD3 α := by
  -- Install the finite-field interface and the canonical ring equivalence.
  have hpos : 0 < Nat.card K := by rw [hcard]; norm_num
  letI : Finite K := (Nat.card_pos_iff.mp hpos).2
  letI : Fintype K := Fintype.ofFinite K
  have hcard' : Fintype.card K = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  let e : ZMod 2 ≃+* K := ZMod.ringEquiv K hcard'
  let β : P3c (ZMod 2) := mapP3 e.symm α
  -- Nonzeroness and trace-zero membership transport to the binary model.
  have hβ : β ≠ 0 := by
    intro h
    apply hne
    have hm := congrArg (mapP3 e) h
    change mapP3 e (mapP3 e.symm α) = mapP3 e 0 at hm
    rwa [mapP3_mapP3_symm, mapP3_zero] at hm
  have hβT : MemT β := memT_mapP3 e.symm hT
  have hβpos : IsFZPD3 β := isFZPD3_of_memT_zmod2 β hβT hβ
  -- Transport positivity back along `e`.
  have hposIff : IsFZPD3 α ↔ IsFZPD3 β := by
    simpa only [β, mapP3_mapP3_symm] using (isFZPD3_map_equiv e β)
  exact hposIff.mpr hβpos

#print axioms Zpd.FzpdM2.TraceZeroChar2.isFZPD3_of_memT_of_card_two

/-- The complete `prop:trace-zero-char2` statement for a two-element field.
 The right-hand side is empty, and the census proves the left-hand side false. -/
theorem trace_zero_char2_of_card_two {K : Type u} [Field K] [CharP K 2]
    (hcard : Nat.card K = 2) (α : P3c K) (hT : MemT α) (hne : α ≠ 0) :
    (¬ IsFZPD3 α ↔ ∃ (t : K) (c : K), t ≠ 0 ∧ t ≠ 1 ∧ c ≠ 0 ∧
      α = c • char2Alpha t) := by
  constructor
  · -- Any proposed parameter contradicts the two-element hypothesis.
    intro hneg
    exfalso
    exact hneg (isFZPD3_of_memT_of_card_two hcard α hT hne)
  · -- This direction is impossible as well, using the same third-element fact.
    rintro ⟨t, c, ht0, ht1, hc, hform⟩
    exact (UniformAssembly.not_moreThanTwo_of_card_two hcard ⟨t, ht0, ht1⟩).elim

#print axioms Zpd.FzpdM2.TraceZeroChar2.trace_zero_char2_of_card_two

end Zpd.FzpdM2.TraceZeroChar2
