import Research.Zpd.FzpdM2StatementsFixes
import Research.Zpd.FzpdM2Deg3

/-!
# Assembly of the corrected uniform degree-three classification

This module derives `Statement_uniform_deg3_fixed` from its five independent
component classifications.  The odd trace-zero proposition is already absorbed
into `Statement_positive_odd`, so it is not a separate logical dependency.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.UniformAssembly

universe u

open Zpd.FzpdM2

variable {F : Type*} [Field F]

/-- A two-element field has no element distinct from both zero and one. -/
lemma eq_zero_or_one_of_card_two (hcard : Nat.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  rcases (Nat.card_eq_two_iff' (0 : F)).mp hcard with ⟨y, _hy, hu⟩
  have hy1 : y = 1 := (hu 1 (Ne.symm zero_ne_one)).symm
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((hu x hx).trans hy1)

/-- `MoreThanTwo` is impossible when `Nat.card F = 2`. -/
lemma not_moreThanTwo_of_card_two (hcard : Nat.card F = 2) :
    ¬ MoreThanTwo (F := F) := by
  rintro ⟨t, ht0, ht1⟩
  rcases eq_zero_or_one_of_card_two hcard t with h | h
  · exact ht0 h
  · exact ht1 h

/-- If the field is not two-element, `MoreThanTwo` supplies a third element. -/
lemma moreThanTwo_of_card_ne_two (hcard : Nat.card F ≠ 2) :
    MoreThanTwo (F := F) := by
  by_contra h
  have hall : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    exact (h ⟨x, hx0, hx1⟩).elim
  apply hcard
  rw [Nat.card_eq_two_iff]
  refine ⟨0, 1, zero_ne_one, ?_⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact hall x

/-- The vanishing cyclic sums give the trace-zero parametrization. -/
lemma memT_of_cyclic_sums_eq_zero {α : P3c F}
    (h : Cplus α = 0 ∧ Cminus α = 0) : MemT α := by
  refine ⟨α 0, α 1, α 2, α 3, ?_⟩
  exact Zpd.FZPDM2.PaperDeg3.eq_traceZeroAlpha_of_Cplus_Cminus_eq_zero α h.1 h.2

/-- Scalar multiples of the characteristic-two family have `C₊ = 0`. -/
lemma cplus_smul_char2Alpha [CharP F 2] (c t : F) :
    Cplus (c • char2Alpha (F := F) t) = 0 := by
  simp only [Cplus, char2Alpha, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  reduce_mod_char!

/-- Scalar multiples of the characteristic-two family have `C₋ = 0`. -/
lemma cminus_smul_char2Alpha [CharP F 2] (c t : F) :
    Cminus (c • char2Alpha (F := F) t) = 0 := by
  simp only [Cminus, char2Alpha, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  reduce_mod_char!

/-- Assemble the corrected uniform classification from its component theorems. -/
theorem paper_uniform_deg3_of_components
    (hf2 : Statement_f2_deg3_fixed.{u})
    (htrace2 : Statement_trace_zero_char2.{u})
    (hpositive : Statement_positive_odd.{u})
    (hchar3 : Statement_char3_all.{u})
    (hchar2 : Statement_char2_all.{u}) :
    Statement_uniform_deg3_fixed.{u} := by
  classical
  intro F _field α hα
  by_cases hchar2inst : CharP F 2
  · haveI : CharP F 2 := hchar2inst
    by_cases hcard : Nat.card F = 2
    · have hiff := hf2 F hcard α hα
      constructor
      · intro hneg
        exact Or.inl ⟨hchar2inst, hcard, hiff.mp hneg⟩
      · intro hrhs
        rcases hrhs with hfirst | hsecond
        · exact hiff.mpr hfirst.2.2
        · exact (not_moreThanTwo_of_card_two hcard hsecond.2.1).elim
    · have hmore : MoreThanTwo (F := F) := moreThanTwo_of_card_ne_two hcard
      by_cases hT : Cplus α = 0 ∧ Cminus α = 0
      · have hMem : MemT α := memT_of_cyclic_sums_eq_zero hT
        have hiff := htrace2 F α hMem hα
        constructor
        · intro hneg
          exact Or.inr ⟨hchar2inst, hmore, hiff.mp hneg⟩
        · intro hrhs
          rcases hrhs with hfirst | hsecond
          · exact (hcard hfirst.2.1).elim
          · exact hiff.mpr hsecond.2.2
      · have hrf : rf3 α = 4 := (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).2 hT
        have hpos : IsFZPD3 α := hchar2 F hmore α hrf
        constructor
        · intro hneg
          exact (hneg hpos).elim
        · intro hrhs
          rcases hrhs with hfirst | hsecond
          · exact (hcard hfirst.2.1).elim
          · rcases hsecond with ⟨_, _, t, c, _ht0, _ht1, _hc, hαeq⟩
            have hT' : Cplus α = 0 ∧ Cminus α = 0 := by
              rw [hαeq]
              exact ⟨cplus_smul_char2Alpha c t, cminus_smul_char2Alpha c t⟩
            exact (hT hT').elim
  · have hpos : IsFZPD3 α := by
      by_cases h3 : CharP F 3
      · haveI : CharP F 3 := h3
        exact hchar3 F α hα
      · exact hpositive F hchar2inst h3 α hα
    constructor
    · intro hneg
      exact (hneg hpos).elim
    · intro hrhs
      rcases hrhs with hfirst | hsecond
      · exact (hchar2inst hfirst.1).elim
      · exact (hchar2inst hsecond.1).elim

end Zpd.FzpdM2.UniformAssembly
