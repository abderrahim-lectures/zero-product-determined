import Research.Zpd.V0NegWitnessCore

/-! # A uniform five-form negativity certificate -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Module

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- Five independent zero-preserving forms bound `dim E_f` by 251. -/
lemma finrank_Ef_le_251_of_five {α : P4c F3} (forms : Fin 5 → WGen F3 4)
    (hzero : ∀ j x, evalMap (coeffP4 α) x = 0 → forms j x = 0)
    (hli : LinearIndependent F3 forms) :
    finrank F3 (Ef (coeffP4 α)) ≤ 251 := by
  have hle : Ef (coeffP4 α) ≤
      (Submodule.span F3 (Set.range forms)).dualAnnihilator := by
    rw [Ef, Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change evAt x ∈ (Submodule.span F3 (Set.range forms)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    change w x = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      exact hzero j x hx
    · exact zero_apply _
    · intro a b _ _ ha hb
      simp only [add_apply, ha, hb, add_zero]
    · intro c a _ ha
      simp only [_root_.smul_apply, ha, smul_zero]
  have hspan : finrank F3 (Submodule.span F3 (Set.range forms)) = 5 := by
    rw [finrank_span_eq_card hli]
    exact Fintype.card_fin 5
  have hann : finrank F3 (Submodule.span F3 (Set.range forms)).dualAnnihilator = 251 := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (K := F3) (V := WGen F3 4) (Submodule.span F3 (Set.range forms))
    have hW : finrank F3 (WGen F3 4) = 256 := by
      rw [finrank_WGen (F := F3) (m := 4)]
      exact of_decide_eq_true rfl
    rw [hW, hspan] at hsum
    have hsum' := hsum
    rw [add_comm] at hsum'
    have heq := Nat.eq_sub_of_add_eq hsum'
    exact heq
  rw [← hann]
  exact Submodule.finrank_mono hle

/-- Five independent zero-preserving forms refute `f`-zpd for every quartic,
without computing its output rank. -/
theorem not_isFZPD4_of_five_independent {α : P4c F3} (forms : Fin 5 → WGen F3 4)
    (hzero : ∀ j x, eval4 α x = 0 → forms j x = 0)
    (hli : LinearIndependent F3 forms) : ¬ IsFZPD4 α := by
  have hzero' : ∀ j x, evalMap (coeffP4 α) x = 0 → forms j x = 0 := by
    intro j x hx
    apply hzero j x
    rw [eval4_eq_evalP4, ← evalMap_coeffP4_apply]
    exact hx
  have hupper := finrank_Ef_le_251_of_five forms hzero' hli
  intro hf
  have hgen := (isFZPD4_iff_isFZPDGen_coeffP4 α).mp hf
  have hpos := (isFZPDGen_iff_finrank_Ef (coeffP4 α)).mp hgen
  have hrf_le_four : rf (coeffP4 α) ≤ 4 := by
    rw [rf]
    calc finrank F3 (Submodule.span F3 (Set.range (evalMap (coeffP4 α))))
        ≤ finrank F3 (⊤ : Submodule F3 (M2 F3)) := Submodule.finrank_mono le_top
      _ = 4 := by rw [finrank_top, finrank_M2]
  have hmin0 : 4 ^ 4 - 4 ≤ 4 ^ 4 - rf (coeffP4 α) :=
    Nat.sub_le_sub_left hrf_le_four _
  have hmin : 252 ≤ 4 ^ 4 - rf (coeffP4 α) := by
    simpa only [Nat.reducePow, Nat.reduceSub] using hmin0
  rw [← hpos] at hmin
  have hfalse : 252 ≤ 251 := hmin.trans hupper
  exact (Nat.not_succ_le_self 251) hfalse

end Zpd.FzpdM2.ExamplesF3.V0Negative
