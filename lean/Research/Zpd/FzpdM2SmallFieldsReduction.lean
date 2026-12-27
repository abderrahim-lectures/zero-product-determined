import Mathlib.SetTheory.Cardinal.NatCard
import Research.Zpd.FzpdM2LiePlane
import Research.Zpd.FzpdM2Char2AllFinal
import Research.Zpd.FzpdM2PositiveOdd
import Research.Zpd.UniformDeg3Assembly

/-!
# Reduction of the small-field degree-three counts

The two zero counts follow from positivity of every nonzero form.  In
characteristic two, rank-four positivity and the trace-zero classification
identify the negative projective points with the negative points of the Lie
plane.  The already proved Lie-plane count then gives the middle count.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Zpd.FzpdM2.SmallFieldsDeg3

open Zpd.FzpdM2

universe u

variable {F : Type u} [Field F]

/-- If every nonzero coefficient vector is `f`-zpd, the subtype defining
`negProjCount3` is empty. -/
theorem negProjCount3_eq_zero_of_all_positive [Fintype F]
    (hpos : ∀ α : P3c F, α ≠ 0 → IsFZPD3 α) : negProjCount3 F = 0 := by
  classical
  unfold negProjCount3
  rw [Finite.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  obtain ⟨α, hα, _hx, hneg⟩ := x.property
  exact hneg (hpos α hα)

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.negProjCount3_eq_zero_of_all_positive

/-- A nonzero scalar multiple of the characteristic-two family lies in the
Lie plane.  The displayed Lie coordinates are `c` and `c*t`. -/
lemma memLiePlane_of_eq_smul_char2Alpha [CharP F 2]
    {α : P3c F} {t c : F} (hc : c ≠ 0)
    (hα : α = c • char2Alpha t) : MemLiePlane α := by
  refine ⟨c, c * t, Or.inl hc, ?_⟩
  rw [hα]
  funext i
  fin_cases i <;>
    simp only [lieAlpha, char2Alpha, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;>
    ring

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.memLiePlane_of_eq_smul_char2Alpha

/-- Membership in the Lie plane includes nonzeroness of its coefficient
vector. -/
lemma ne_zero_of_memLiePlane {α : P3c F} (hα : MemLiePlane α) : α ≠ 0 := by
  intro hzero
  rcases Zpd.FZPDM2.LiePlane.memLiePlane_coord_ne_zero hα with h0 | h1
  · apply h0
    simpa only [Pi.zero_apply] using congrFun hzero 0
  · apply h1
    simpa only [Pi.zero_apply] using congrFun hzero 1

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.ne_zero_of_memLiePlane

/-- Under the two characteristic-two component classifications, every negative
nonzero form lies in the Lie plane.  Away from the trace-zero plane its image
rank is four; on the trace-zero plane the exceptional family is used. -/
theorem memLiePlane_of_negative [CharP F 2]
    (htrace2 : Statement_trace_zero_char2.{u})
    (hchar2 : Statement_char2_all.{u}) (hmore : MoreThanTwo (F := F))
    {α : P3c F} (hα : α ≠ 0) (hneg : ¬ IsFZPD3 α) : MemLiePlane α := by
  by_cases hT : Cplus α = 0 ∧ Cminus α = 0
  · have hmemT : MemT α := UniformAssembly.memT_of_cyclic_sums_eq_zero hT
    obtain ⟨t, c, _ht0, _ht1, hc, hfamily⟩ := (htrace2 F α hmemT hα).mp hneg
    exact memLiePlane_of_eq_smul_char2Alpha hc hfamily
  · have hrank : rf3 α = 4 :=
      (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).2 hT
    exact (hneg (hchar2 F hmore α hrank)).elim

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.memLiePlane_of_negative

/-- The component classifications identify the two projective negative
subtypes, so their cardinalities agree. -/
theorem negProjCount3_eq_negLieProjCount [CharP F 2]
    (htrace2 : Statement_trace_zero_char2.{u})
    (hchar2 : Statement_char2_all.{u}) (hmore : MoreThanTwo (F := F)) :
    negProjCount3 F = negLieProjCount F := by
  unfold negProjCount3 negLieProjCount
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro x
  constructor
  · rintro ⟨α, hα, hx, hneg⟩
    exact ⟨α, memLiePlane_of_negative htrace2 hchar2 hmore hα hneg, hx, hneg⟩
  · rintro ⟨α, hlie, hx, hneg⟩
    exact ⟨α, ne_zero_of_memLiePlane hlie, hx, hneg⟩

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.negProjCount3_eq_negLieProjCount

/-- Consequently the number of negative projective points in a finite
characteristic-two field is `card F - 2`. -/
theorem negProjCount3_eq_card_sub_two [CharP F 2] [Fintype F]
    (htrace2 : Statement_trace_zero_char2.{u})
    (hchar2 : Statement_char2_all.{u}) (hmore : MoreThanTwo (F := F)) :
    negProjCount3 F = Fintype.card F - 2 := by
  rw [negProjCount3_eq_negLieProjCount htrace2 hchar2 hmore]
  exact Zpd.FZPDM2.LiePlane.paper_cor_lie_count F

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.negProjCount3_eq_card_sub_two

/-- The concrete four-element ledger field has four elements. -/
lemma natCard_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 := by
  have h := GaloisField.card 2 2 (by norm_num : (2 : ℕ) ≠ 0)
  norm_num at h ⊢
  exact h

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.natCard_galoisField_two_two

/-- The characteristic-three input proves the `F₃` count. -/
theorem negProjCount3_zmod3_eq_zero
    (hchar3 : Statement_char3_all.{0}) : negProjCount3 (ZMod 3) = 0 := by
  apply negProjCount3_eq_zero_of_all_positive
  intro α hα
  exact hchar3 (ZMod 3) α hα

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.negProjCount3_zmod3_eq_zero

/-- The characteristic-two inputs prove the `F₄` count, using the canonical
unconditional rank-four theorem. -/
theorem negProjCount3_galoisField_two_two_eq_two
    (htrace2 : Statement_trace_zero_char2.{0}) :
    negProjCount3 (GaloisField 2 2) = 2 := by
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_two_two]
  have hmore : MoreThanTwo (F := GaloisField 2 2) := by
    apply UniformAssembly.moreThanTwo_of_card_ne_two
    rw [natCard_galoisField_two_two]
    exact Nat.succ_ne_succ.mpr (Nat.succ_ne_succ.mpr (Nat.succ_ne_zero 1))
  calc
    negProjCount3 (GaloisField 2 2) = Fintype.card (GaloisField 2 2) - 2 :=
      negProjCount3_eq_card_sub_two (F := GaloisField 2 2) htrace2
        Zpd.FzpdM2.Char2All.paper_prop_char2_all hmore
    _ = 2 := by rw [hcard]

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.negProjCount3_galoisField_two_two_eq_two

/-- The already proved odd-characteristic positivity theorem gives the `F₅`
count. -/
theorem negProjCount3_zmod5_eq_zero : negProjCount3 (ZMod 5) = 0 := by
  apply negProjCount3_eq_zero_of_all_positive
  intro α hα
  apply Zpd.FzpdM2.PositiveOdd.paper_cor_positive_odd (ZMod 5) ?_ ?_ α hα
  · intro hchar
    letI : CharP (ZMod 5) 2 := hchar
    have hzero : (2 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 2
    have hne : (2 : ZMod 5) ≠ 0 := of_decide_eq_true rfl
    exact hne hzero
  · intro hchar
    letI : CharP (ZMod 5) 3 := hchar
    have hzero : (3 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 3
    have hne : (3 : ZMod 5) ≠ 0 := of_decide_eq_true rfl
    exact hne hzero

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.negProjCount3_zmod5_eq_zero

/-- **Reduction for `thm:small-fields-deg3`**.  Only the characteristic-three
and characteristic-two trace-zero propositions remain as hypotheses. -/
theorem statement_small_fields_deg3_of_components
    (htrace2 : Statement_trace_zero_char2.{0}) (hchar3 : Statement_char3_all.{0}) :
    Statement_small_fields_deg3 := by
  exact ⟨negProjCount3_zmod3_eq_zero hchar3,
    negProjCount3_galoisField_two_two_eq_two htrace2,
    negProjCount3_zmod5_eq_zero⟩

#print axioms Zpd.FzpdM2.SmallFieldsDeg3.statement_small_fields_deg3_of_components

end Zpd.FzpdM2.SmallFieldsDeg3
