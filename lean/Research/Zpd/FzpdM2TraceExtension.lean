import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Support
import Research.Zpd.FzpdM2Monotonicity

/-!
# `cor:f2-trace-extension` from `thm:f2-trace-zero`

Assuming `thm:f2-trace-zero` over `F₂`, every binary quartic form with nonzero
coefficient sum is positive over every characteristic-two field.  The proof
uses the exact monotonicity theorem `Statement_monotonicity` and the bridge
between `coeffP4` of the embedding `embedF2 α` and the base change of
`coeffP4 α` along `ZMod 2 → F`.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

variable {F : Type*} [Field F]

/-- Every element of `ZMod 2` is zero or one. -/
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Base change of a binary coefficient through `ZMod 2 → F` is the Boolean
embedding `embedF2`. -/
lemma algebraMap_coeffP4_eq_embedF2 [CharP F 2] [Algebra (ZMod 2) F]
    (α : P4c (ZMod 2)) (σ : Equiv.Perm (Fin 4)) :
    algebraMap (ZMod 2) F (coeffP4 α σ) =
      coeffP4 (embedF2 (F := F) α) σ := by
  have hz := zmod2_eq_zero_or_one (coeffP4 α σ)
  rcases hz with h0 | h1
  · rw [h0, map_zero]
    simp only [coeffP4] at h0
    simp only [coeffP4, embedF2]
    rw [if_pos h0]
  · rw [h1, map_one]
    simp only [coeffP4] at h1
    simp only [coeffP4, embedF2]
    rw [h1]
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    rw [if_neg h10]

/-- `cor:f2-trace-extension`, conditional on `thm:f2-trace-zero`. -/
theorem paper_cor_f2_trace_extension_of_f2_trace_zero.{u}
    (htz : Statement_f2_trace_zero) :
    Statement_f2_trace_extension.{u} := by
  intro α hS F _F _char2
  have hpos2 : IsFZPD4 α := by
    by_contra hnot
    exact hS (htz α hnot)
  have hgen2 : IsFZPDGen (coeffP4 α) :=
    (isFZPD4_iff_isFZPDGen_coeffP4 α).mp hpos2
  haveI : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hmono : IsFZPDGen
      (fun σ : Equiv.Perm (Fin 4) =>
        algebraMap (ZMod 2) F (coeffP4 α σ)) :=
    Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof
      (ZMod 2) F 4 (coeffP4 α) hgen2
  have hcoeff : (fun σ : Equiv.Perm (Fin 4) =>
      algebraMap (ZMod 2) F (coeffP4 α σ)) =
      coeffP4 (embedF2 (F := F) α) := by
    funext σ
    exact algebraMap_coeffP4_eq_embedF2 (F := F) α σ
  rw [hcoeff] at hmono
  exact (isFZPD4_iff_isFZPDGen_coeffP4 (embedF2 (F := F) α)).mpr hmono

end Zpd.FzpdM2
