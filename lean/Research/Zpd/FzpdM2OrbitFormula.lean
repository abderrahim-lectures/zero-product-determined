import Research.Zpd.FzpdM2OrbitInfrastructure

/-! Expanded Burnside sum from the twelve cycle formulas. -/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

variable {F : Type*} [Field F]

/-- Sum over the twelve word permutations, grouped by cycle type. -/
lemma fixedSum_groups (u : Fˣ) [Fintype F] [DecidableEq F] :
    ∑ g : G3Paper, fixedCardComp F (u, g) =
      (if (u : F) = 1 then Fintype.card F ^ 6 - 1 else 0) +
      4 * (if (u : F) ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0) +
      3 * (if (u : F) = 1 then Fintype.card F ^ 4 - 1 else
        if (u : F) ^ 2 = 1 then Fintype.card F ^ 2 - 1 else 0) +
      2 * (if (u : F) ^ 3 = 1 then Fintype.card F ^ 2 - 1 else 0) +
      2 * (if (u : F) ^ 6 = 1 then Fintype.card F - 1 else 0) := by
  rw [← Equiv.sum_comp g3Equiv (fun g : G3Paper => fixedCardComp F (u, g))]
  rw [Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    g3Equiv_apply, Fin.reduceFinMk, Fin.reduceEq]
  norm_num only [Nat.reduceLT, dif_pos, dif_neg]
  simp only [fixedCard_0, fixedCard_1, fixedCard_2, fixedCard_3, fixedCard_4, fixedCard_5,
    fixedCard_6, fixedCard_7, fixedCard_8, fixedCard_9, fixedCard_10, fixedCard_11]
  ring

/-- Expanded Burnside sum over units and word permutations. -/
lemma fixedSum_expand (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∑ h : Fˣ × G3Paper, fixedCardComp F h =
      ∑ u : Fˣ,
        ((if (u : F) = 1 then Fintype.card F ^ 6 - 1 else 0) +
        4 * (if (u : F) ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0) +
        3 * (if (u : F) = 1 then Fintype.card F ^ 4 - 1 else
          if (u : F) ^ 2 = 1 then Fintype.card F ^ 2 - 1 else 0) +
        2 * (if (u : F) ^ 3 = 1 then Fintype.card F ^ 2 - 1 else 0) +
        2 * (if (u : F) ^ 6 = 1 then Fintype.card F - 1 else 0)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  exact fixedSum_groups u

end

end Zpd.FZPDM2.OrbitDeg3
