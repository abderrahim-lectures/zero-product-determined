import Research.Zpd.Support4V0
import Research.Zpd.FzpdM2V0F3Core
import Research.Zpd.FzpdM2ExamplesF3FCFinal

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.V0Dim

namespace Zpd.FzpdM2.Support4

open Zpd.FZPDM2.OrbitDeg4M9

/-- Word permutations sending `fC` to the six ordered commutator products. -/
def negWordIndex : Fin 6 → Fin 24 := ![0, 2, 4, 8, 10, 16]

/-- The corresponding elements of the corrected word group. -/
def negG (k : Fin 6) : G4Paper := (w4permC (negWordIndex k), 1)

/-- All six representatives are explicit relabellings of `fC`. -/
lemma negRep_eq_actG4Comp (k : Fin 6) :
    negRep k = actG4Comp (negG k) (fCcoeff F3) := by
  fin_cases k <;> funext j <;> fin_cases j <;> rfl

/-- Every exceptional representative is negative, by transport of `fC`. -/
theorem not_isFZPD4_negRep (k : Fin 6) : ¬ IsFZPD4 (negRep k) := by
  rw [negRep_eq_actG4Comp, Zpd.FZPDM2.V0F3.actG4Comp_eq_paperRelabel_rev]
  change ¬ IsFZPD4 (paperRelabel4 (w4permC (negWordIndex k)) (fCcoeff F3))
  rw [isFZPD4_iff_isFZPDGen_coeffP4,
    Zpd.FZPDM2.V0F3.coeffP4_paperRelabel4,
    Zpd.FZPDM2.M8.isFZPDGen_permCoeffGen_iff,
    ← isFZPD4_iff_isFZPDGen_coeffP4]
  exact Zpd.FzpdM2.ExamplesF3.FC.not_fzpd

/-- The support of each representative is its displayed four-element set. -/
lemma support4_negRep (k : Fin 6) : SupportF3.support4 (negRep k) = negSet k := by
  apply Finset.ext
  intro j
  rw [SupportF3.mem_support4]
  fin_cases k <;> fin_cases j <;> exact of_decide_eq_true rfl

/-- Each exceptional representative has support size four. -/
lemma supportSize4_negRep (k : Fin 6) : supportSize4 (negRep k) = 4 := by
  rw [SupportF3.supportSize4_eq_card_support4, support4_negRep]
  fin_cases k <;> rfl

/-- Each exceptional representative is scalar-blind. -/
lemma memV0_negRep (k : Fin 6) : MemV0 F3 (negRep k) := by
  apply memV0_of_contractCoeff_eq_zero
  intro i r
  fin_cases k <;> fin_cases i <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The six displayed support sets are pairwise distinct. -/
lemma negSet_injective : Function.Injective negSet := by
  exact of_decide_eq_true rfl

/-- Projective equality of two exceptional representatives forces equal indices. -/
lemma negRep_projective_injective {k l : Fin 6}
    (h : Quotient.mk (projSetoid4 F3) (negRep k) =
      Quotient.mk (projSetoid4 F3) (negRep l)) : k = l := by
  obtain ⟨c, hc, hrel⟩ := Quotient.exact h
  have hs := congrArg SupportF3.support4 hrel
  rw [SupportF3.support4_smul hc, support4_negRep, support4_negRep] at hs
  exact (negSet_injective hs).symm

/-- The negative support-four projective points whose representative is scalar-blind. -/
abbrev V0NegPoint := {x : Quotient (projSetoid4 F3) //
  ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧ MemV0 F3 α ∧
    Quotient.mk (projSetoid4 F3) α = x ∧ ¬ IsFZPD4 α}

/-- The canonical negative support-four projective points from the paper statement. -/
abbrev NegPoint := {x : Quotient (projSetoid4 F3) //
  ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧
    Quotient.mk (projSetoid4 F3) α = x ∧ ¬ IsFZPD4 α}

/-- Each exceptional representative is nonzero. -/
lemma negRep_ne_zero (k : Fin 6) : negRep k ≠ 0 := by
  intro hz
  have hzero := (SupportF3.supportSize4_eq_zero_iff (negRep k)).mpr hz
  rw [supportSize4_negRep] at hzero
  exact Nat.noConfusion hzero

/-- The six scalar-blind negative projective points. -/
def v0NegPointOf (k : Fin 6) : V0NegPoint :=
  ⟨Quotient.mk (projSetoid4 F3) (negRep k),
    ⟨negRep k, negRep_ne_zero k, supportSize4_negRep k, memV0_negRep k,
      rfl, not_isFZPD4_negRep k⟩⟩

/-- The same six points in the canonical support-four statement. -/
def negPointOf (k : Fin 6) : NegPoint :=
  ⟨Quotient.mk (projSetoid4 F3) (negRep k),
    ⟨negRep k, negRep_ne_zero k, supportSize4_negRep k, rfl, not_isFZPD4_negRep k⟩⟩

lemma v0NegPointOf_injective : Function.Injective v0NegPointOf := by
  intro k l h
  exact negRep_projective_injective (congrArg Subtype.val h)

lemma negPointOf_injective : Function.Injective negPointOf := by
  intro k l h
  exact negRep_projective_injective (congrArg Subtype.val h)

lemma v0NegPointOf_surjective : Function.Surjective v0NegPointOf := by
  intro x
  obtain ⟨α, _hα0, hα4, hV0, hx, _hneg⟩ := x.property
  have hcard : (SupportF3.support4 α).card = 4 := by
    rw [← SupportF3.supportSize4_eq_card_support4]
    exact hα4
  obtain ⟨c, k, hc, hα⟩ := eq_smul_negRep_of_memV0 α hcard hV0
  refine ⟨k, Subtype.ext ?_⟩
  change Quotient.mk (projSetoid4 F3) (negRep k) = x.1
  rw [← hx]
  exact Quotient.sound ⟨c, hc, hα⟩

/-- There are exactly six negative support-four projective points in `V₀`. -/
theorem natCard_v0NegPoint : Nat.card V0NegPoint = 6 := by
  calc
    Nat.card V0NegPoint = Nat.card (Fin 6) :=
      (Nat.card_congr (Equiv.ofBijective v0NegPointOf
        ⟨v0NegPointOf_injective, v0NegPointOf_surjective⟩)).symm
    _ = 6 := by exact Nat.card_eq_fintype_card.trans (Fintype.card_fin 6)

/-- The canonical support-four negative count is at least six. -/
theorem six_le_natCard_negPoint : 6 ≤ Nat.card NegPoint := by
  have h := Nat.card_le_card_of_injective negPointOf negPointOf_injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- The six points exhaust the canonical negative set under the sole remaining
positivity hypothesis: every negative support-four representative is scalar-blind. -/
lemma negPointOf_surjective_of_memV0
    (hV0 : ∀ α : P4c F3, supportSize4 α = 4 → ¬ IsFZPD4 α → MemV0 F3 α) :
    Function.Surjective negPointOf := by
  intro x
  obtain ⟨α, _hα0, hα4, hx, hneg⟩ := x.property
  have hcard : (SupportF3.support4 α).card = 4 := by
    rw [← SupportF3.supportSize4_eq_card_support4]
    exact hα4
  obtain ⟨c, k, hc, hα⟩ := eq_smul_negRep_of_memV0 α hcard (hV0 α hα4 hneg)
  refine ⟨k, Subtype.ext ?_⟩
  change Quotient.mk (projSetoid4 F3) (negRep k) = x.1
  rw [← hx]
  exact Quotient.sound ⟨c, hc, hα⟩

/-- The exact support-four negative count follows as soon as negativity is
shown to force scalar-blindness. -/
theorem natCard_negPoint_of_memV0
    (hV0 : ∀ α : P4c F3, supportSize4 α = 4 → ¬ IsFZPD4 α → MemV0 F3 α) :
    Nat.card NegPoint = 6 := by
  calc
    Nat.card NegPoint = Nat.card (Fin 6) :=
      (Nat.card_congr (Equiv.ofBijective negPointOf
        ⟨negPointOf_injective, negPointOf_surjective_of_memV0 hV0⟩)).symm
    _ = 6 := by exact Nat.card_eq_fintype_card.trans (Fintype.card_fin 6)

/-- The full paper statement is reduced to the same single positivity gap.
This conditional wrapper is not counted as an unconditional solution. -/
theorem statement_support4_f3_of_memV0
    (hV0 : ∀ α : P4c F3, supportSize4 α = 4 → ¬ IsFZPD4 α → MemV0 F3 α) :
    Statement_support4_f3 := by
  exact ⟨SupportF3.paper_support4_total, natCard_negPoint_of_memV0 hV0⟩

end Zpd.FzpdM2.Support4
