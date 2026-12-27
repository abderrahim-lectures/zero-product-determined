import Research.Zpd.FzpdM2OrbitDeg4Table

/-!
# Kernel evaluation of the degree-four Burnside sums

The generic conjugacy-table expansion is in `OrbitDeg4TableM7`.  This module
checks the scalar layers by full-transparency kernel reduction and applies
Burnside's formula.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.OrbitDeg4

noncomputable section

/-- The 48-term sum at one field scalar. -/
def groupSumFormula (F : Type*) [Field F] [Fintype F] [DecidableEq F] (c : F) : ℕ :=
  ∑ j : Fin 24, ∑ b : Bool, fixedCardFormula F c (typeIdx j b)

/-- The identity-scalar layer over `F₃`, checked by kernel reduction. -/
lemma groupSum_zmod3_one : groupSumFormula (ZMod 3) 1 = 94193373264 := by
  with_unfolding_all rfl

/-- The other scalar layer over `F₃`, checked by kernel reduction. -/
lemma groupSum_zmod3_two : groupSumFormula (ZMod 3) 2 = 4274736 := by
  with_unfolding_all rfl

/-- The scaled Burnside sum over `F₃`, from its two scalar layers. -/
lemma fixedSum_zmod3 :
    ∑ h : (ZMod 3)ˣ × G4Paper,
      Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp (ZMod 3) h = 94197648000 := by
  rw [fixedSum_expand]
  let T : (ZMod 3)ˣ → ℕ := fun u => groupSumFormula (ZMod 3) (u : ZMod 3)
  change ∑ u : (ZMod 3)ˣ, T u = 94197648000
  have hterm (u : (ZMod 3)ˣ) :
      T u = 4274736 + if u = 1 then 94189098528 else 0 := by
    by_cases hu : u = 1
    · subst u
      simp only [if_pos rfl]
      exact groupSum_zmod3_one
    · have hu0 : (u : ZMod 3) ≠ 0 := Units.ne_zero u
      have hu1 : (u : ZMod 3) ≠ 1 := by
        intro h
        apply hu
        apply Units.ext
        exact h
      have hu2 : (u : ZMod 3) = 2 := by
        have hall : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by
          intro a
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hcases := hall (u : ZMod 3)
        rcases hcases with h | h | h
        · exact absurd h hu0
        · exact absurd h hu1
        · exact h
      simp only [if_neg hu]
      change groupSumFormula (ZMod 3) (u : ZMod 3) = 4274736
      rw [hu2]
      exact groupSum_zmod3_two
  calc
    ∑ u : (ZMod 3)ˣ, T u =
        ∑ u : (ZMod 3)ˣ, (4274736 + if u = 1 then 94189098528 else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      exact hterm u
    _ = (∑ _u : (ZMod 3)ˣ, 4274736) +
        ∑ u : (ZMod 3)ˣ, (if u = 1 then 94189098528 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = 94197648000 := by
      have hsingle : ∑ u : (ZMod 3)ˣ, (if u = 1 then 94189098528 else 0) =
          94189098528 := by
        rw [Finset.sum_eq_single (1 : (ZMod 3)ˣ)]
        · norm_num
        · intro u _ hu
          rw [if_neg hu]
        · intro h
          exact absurd (Finset.mem_univ (1 : (ZMod 3)ˣ)) h
      rw [hsingle, Finset.sum_const, Finset.card_univ]
      norm_num [Fintype.card_units]

/-- The scaled Burnside sum over the computational four-element field. -/
lemma fixedSum_gf4c :
    ∑ h : Zpd.FZPDM2.OrbitDeg4M9.GF4cˣ × G4Paper,
      Zpd.FZPDM2.OrbitDeg4M9.fixedCardComp Zpd.FZPDM2.OrbitDeg4M9.GF4c h =
        70372235073456 := by
  rw [fixedSum_expand]
  with_unfolding_all rfl

/-- The full scaled group has `(q-1)·48` elements. -/
lemma card_fullGroup (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Fˣ × G4Paper) = (Fintype.card F - 1) * 48 := by
  norm_num [Fintype.card_prod, Fintype.card_units, G4Paper, C2,
    Fintype.card_perm, Fintype.card_fin]

/-- Burnside's formula gives the paper's projective orbit count over `F₃`. -/
lemma count_zmod3 : g4ProjOrbitCountPaper (ZMod 3) = 981225500 := by
  have h := Zpd.FZPDM2.OrbitDeg4M9.paperOrbitCount_mul_card_group (ZMod 3)
  have hc : Fintype.card ((ZMod 3)ˣ × G4Paper) = 96 := by
    rw [card_fullGroup]
    norm_num
  rw [fixedSum_zmod3, hc] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 96) h

/-- Burnside's formula over the computational four-element field. -/
lemma count_gf4c :
    g4ProjOrbitCountPaper Zpd.FZPDM2.OrbitDeg4M9.GF4c = 488696076899 := by
  have h := Zpd.FZPDM2.OrbitDeg4M9.paperOrbitCount_mul_card_group
    Zpd.FZPDM2.OrbitDeg4M9.GF4c
  have hc : Fintype.card (Zpd.FZPDM2.OrbitDeg4M9.GF4cˣ × G4Paper) = 144 := by
    rw [card_fullGroup, Zpd.FZPDM2.OrbitDeg4M9.GF4c.card]
  rw [fixedSum_gf4c, hc] at h
  exact Nat.mul_right_cancel (by norm_num : 0 < 144) h

end

end Zpd.FzpdM2.OrbitDeg4

namespace Zpd.FzpdM2

/-- The corrected form of `prop:orbit-deg4`. -/
theorem paper_prop_orbit_deg4 : Statement_orbit_deg4_fixed := by
  constructor
  · exact OrbitDeg4.count_zmod3
  · rw [← Zpd.FZPDM2.OrbitDeg4M9.orbitCount_gf4c_eq_galoisField]
    exact OrbitDeg4.count_gf4c

end Zpd.FzpdM2
