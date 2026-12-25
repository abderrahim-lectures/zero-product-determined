import Research.Zpd.FzpdM2OrbitFormula
import Research.Zpd.FzpdM2OrbitBridge

/-! Prime-field orbit counts from the expanded cycle formula. -/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

/-- The full scaled group has `(q-1)·12` elements over a q-element field. -/
lemma card_fullGroup (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Fˣ × G3Paper) = (Fintype.card F - 1) * 12 := by
  norm_num [Fintype.card_prod, Fintype.card_units, G3Paper, C2,
    Fintype.card_perm, Fintype.card_fin]

/-- The expanded unit sum over `F₂`, checked by kernel reduction. -/
lemma fixedSum_zmod2 :
    ∑ h : (ZMod 2)ˣ × G3Paper, fixedCardComp (ZMod 2) h = 144 := by
  rw [fixedSum_expand]
  rfl

/-- The expanded unit sum over `F₃`, checked by kernel reduction. -/
lemma fixedSum_zmod3 :
    ∑ h : (ZMod 3)ˣ × G3Paper, fixedCardComp (ZMod 3) h = 1224 := by
  rw [fixedSum_expand]
  rfl

/-- The expanded unit sum over `F₅`, checked by kernel reduction. -/
lemma fixedSum_zmod5 :
    ∑ h : (ZMod 5)ˣ × G3Paper, fixedCardComp (ZMod 5) h = 18624 := by
  rw [fixedSum_expand]
  rfl

/-- The `F₂` projective orbit count follows by cancelling 12. -/
lemma count_zmod2 : g3ProjOrbitCountPaper (ZMod 2) = 12 := by
  have h := paperOrbitCount_mul_card_group (ZMod 2)
  have hcard : Fintype.card ((ZMod 2)ˣ × G3Paper) = 12 := by
    rw [card_fullGroup]
    norm_num
  rw [fixedSum_zmod2, hcard] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 12) h

/-- The `F₃` projective orbit count follows by cancelling 24. -/
lemma count_zmod3 : g3ProjOrbitCountPaper (ZMod 3) = 51 := by
  have h := paperOrbitCount_mul_card_group (ZMod 3)
  have hcard : Fintype.card ((ZMod 3)ˣ × G3Paper) = 24 := by
    rw [card_fullGroup]
    norm_num
  rw [fixedSum_zmod3, hcard] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 24) h

/-- The `F₅` projective orbit count follows by cancelling 48. -/
lemma count_zmod5 : g3ProjOrbitCountPaper (ZMod 5) = 388 := by
  have h := paperOrbitCount_mul_card_group (ZMod 5)
  have hcard : Fintype.card ((ZMod 5)ˣ × G3Paper) = 48 := by
    rw [card_fullGroup]
    norm_num
  rw [fixedSum_zmod5, hcard] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 48) h

end

end Zpd.FZPDM2.OrbitDeg3
