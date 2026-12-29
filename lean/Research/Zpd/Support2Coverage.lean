import Research.Zpd.Support2CoverageSlice00
import Research.Zpd.Support2CoverageSlice01
import Research.Zpd.Support2CoverageSlice02
import Research.Zpd.Support2CoverageSlice03
import Research.Zpd.Support2CoverageSlice04
import Research.Zpd.Support2CoverageSlice05
import Research.Zpd.Support2CoverageSlice06
import Research.Zpd.Support2CoverageSlice07
import Research.Zpd.Support2CoverageSlice08
import Research.Zpd.Support2CoverageSlice09
import Research.Zpd.Support2CoverageSlice10
import Research.Zpd.Support2CoverageSlice11
import Research.Zpd.Support2CoverageSlice12
import Research.Zpd.Support2CoverageSlice13
import Research.Zpd.Support2CoverageSlice14
import Research.Zpd.Support2CoverageSlice15
import Research.Zpd.Support2CoverageSlice16
import Research.Zpd.Support2CoverageSlice17
import Research.Zpd.Support2CoverageSlice18
import Research.Zpd.Support2CoverageSlice19
import Research.Zpd.Support2CoverageSlice20
import Research.Zpd.Support2CoverageSlice21
import Research.Zpd.Support2CoverageSlice22
import Research.Zpd.Support2CoverageSlice23
import Research.Zpd.Support3CoverageGap

/-!
# Complete positivity of the support-two stratum over `F₃`

The checked table identifies every normalized two-word form with a scaled
corrected-group transform of one of 24 certified representatives.  Algebraic
support reconstruction covers every, not necessarily normalized, vector.
The numbered support-three theorem is thereby reduced to support three only.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.SupportF3

open Zpd.FzpdM2.Sparse4
open Zpd.FzpdM2.ExamplesF3

local notation "F3" => ZMod 3

/-- Every valid normalized pair is its tabulated scaled group transform. -/
lemma support2Pair_eq_transform {j k : Fin 24} {d : Fin 3}
    (hjk : j < k) (hd : d ≠ 0) :
    support2Pair j k d = support2Transform j k d := by
  fin_cases j
  · exact support2Pair_eq_transform_of_check support2TransformCheck_00 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_01 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_02 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_03 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_04 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_05 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_06 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_07 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_08 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_09 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_10 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_11 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_12 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_13 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_14 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_15 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_16 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_17 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_18 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_19 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_20 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_21 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_22 hjk hd
  · exact support2Pair_eq_transform_of_check support2TransformCheck_23 hjk hd

/-- The normalized pair has exactly its two displayed support positions. -/
lemma support4_support2Pair {j k : Fin 24} {d : Fin 3}
    (hjk : j < k) (hd : d ≠ 0) :
    support4 (support2Pair j k d) = {j, k} := by
  classical
  ext l
  simp only [mem_support4, support2Pair, Finset.mem_insert, Finset.mem_singleton]
  by_cases hlj : l = j
  · simp only [hlj, ite_true]
    exact iff_of_true one_ne_zero (Or.inl trivial)
  by_cases hlk : l = k
  · simp only [hlj, hlk, Ne.symm hjk.ne, ite_true, ite_false]
    exact iff_of_true hd (Or.inr trivial)
  · simp only [hlj, hlk, ite_true, ite_false]
    exact iff_of_false (not_ne_iff.mpr rfl)
      (fun h => h.elim (fun hj => hj.elim) (fun hk => hk.elim))

/-- Evaluation at the first support position gives the coefficient one. -/
lemma support2Pair_apply_left (j k : Fin 24) (d : Fin 3) :
    support2Pair j k d j = 1 := by
  rw [support2Pair, if_pos rfl]

/-- Evaluation at the second support position gives `d`. -/
lemma support2Pair_apply_right {j k : Fin 24} (hjk : j < k) (d : Fin 3) :
    support2Pair j k d k = (d : F3) := by
  unfold support2Pair
  have hkj : k ≠ j := Ne.symm hjk.ne
  exact (if_neg hkj).trans (if_pos rfl)

/-- Every table scale is nonzero, including unused default rows. -/
lemma support2Scale_ne (j k : Fin 24) (d : Fin 3) : support2Scale j k d ≠ 0 := by
  unfold support2Scale
  split <;> exact of_decide_eq_true rfl

/-- All 24 representatives in the table are positive by their sliced certificates. -/
theorem isFZPD4_support2RepForm (r : Fin 24) : IsFZPD4 (support2RepForm r) := by
  fin_cases r
  · exact isFZPD4_support2O001
  · exact isFZPD4_support2O002
  · exact isFZPD4_support2O003
  · exact isFZPD4_support2O004
  · exact isFZPD4_support2O005
  · exact isFZPD4_support2O008
  · exact isFZPD4_support2O011
  · exact isFZPD4_support2O014
  · exact isFZPD4_support2O023
  · exact isFZPD4_support2O026
  · exact isFZPD4_support2O031
  · exact isFZPD4_support2O036
  · exact isFZPD4_support2O041
  · exact isFZPD4_support2O050
  · exact isFZPD4_support2O059
  · exact isFZPD4_support2O070
  · exact isFZPD4_support2O089
  · exact isFZPD4_support2O098
  · exact isFZPD4_support2O105
  · exact isFZPD4_support2O114
  · exact isFZPD4_support2O131
  · exact isFZPD4_support2O138
  · exact isFZPD4_support2O153
  · exact isFZPD4_support2O164

/-- Every valid normalized two-word form is positive. -/
theorem isFZPD4_support2Pair {j k : Fin 24} {d : Fin 3}
    (hjk : j < k) (hd : d ≠ 0) : IsFZPD4 (support2Pair j k d) := by
  rw [support2Pair_eq_transform hjk hd]
  apply (isFZPD4_smul_iff (support2Scale_ne j k d) _).mpr
  exact (isFZPD4_actG4Comp_iff _ _).mpr (isFZPD4_support2RepForm _)

/-- Two vectors with the same two-element support and the same two supported
values are equal. -/
lemma eq_of_support4_eq_pair {α β : P4c F3} {j k : Fin 24}
    (hα : support4 α = {j, k}) (hβ : support4 β = {j, k})
    (hj : α j = β j) (hk : α k = β k) : α = β := by
  funext l
  by_cases hlj : l = j
  · subst l
    exact hj
  by_cases hlk : l = k
  · subst l
    exact hk
  have ha0 : α l = 0 := by
    by_contra hne
    have hm := (mem_support4 α l).mpr hne
    rw [hα, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim hlj hlk
  have hb0 : β l = 0 := by
    by_contra hne
    have hm := (mem_support4 β l).mpr hne
    rw [hβ, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim hlj hlk
  rw [ha0, hb0]

/-- Positivity of every vector with a displayed ordered two-element support. -/
theorem isFZPD4_of_support4_eq_pair {α : P4c F3} {j k : Fin 24}
    (hjk : j < k) (hs : support4 α = {j, k}) : IsFZPD4 α := by
  have hαj : α j ≠ 0 := by
    apply (mem_support4 α j).mp
    rw [hs]
    exact Finset.mem_insert.mpr (Or.inl rfl)
  have hαk : α k ≠ 0 := by
    apply (mem_support4 α k).mp
    rw [hs]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self k))
  let d : F3 := α k * (α j)⁻¹
  have hd : d ≠ 0 := by
    dsimp [d]
    exact mul_ne_zero hαk (inv_ne_zero hαj)
  let di : Fin 3 := ⟨d.val, ZMod.val_lt d⟩
  have hdi : (di : F3) = d := by
    apply Fin.ext
    rfl
  have hdi0 : di ≠ 0 := by
    intro hz
    apply hd
    rw [← hdi, hz]
    rfl
  let β : P4c F3 := support2Pair j k di
  have hβsupp : support4 β = {j, k} := support4_support2Pair hjk hdi0
  have hβpos : IsFZPD4 β := isFZPD4_support2Pair hjk hdi0
  have hsmulSupp : support4 (α j • β) = {j, k} := by
    rw [support4_smul hαj, hβsupp]
  have hleft : (α j • β) j = α j := by
    dsimp [β]
    rw [support2Pair_apply_left, mul_one]
  have hright : (α j • β) k = α k := by
    dsimp [β]
    rw [support2Pair_apply_right hjk, hdi]
    dsimp [d]
    rw [mul_left_comm, mul_inv_cancel₀ hαj, mul_one]
  have hαeq : α = α j • β :=
    eq_of_support4_eq_pair hs hsmulSupp hleft.symm hright.symm
  rw [hαeq]
  exact (isFZPD4_smul_iff hαj β).mpr hβpos

/-- Unconditional positivity of every projective representative of support two. -/
theorem isFZPD4_of_supportSize4_eq_two :
    ∀ α : P4c F3, supportSize4 α = 2 → IsFZPD4 α := by
  intro α hs
  have hcard : (support4 α).card = 2 := by
    rw [← supportSize4_eq_card_support4]
    exact hs
  obtain ⟨j, k, hne, hsupp⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact isFZPD4_of_support4_eq_pair hjk hsupp
  · apply isFZPD4_of_support4_eq_pair hkj
    rw [hsupp, Finset.pair_comm]

/-- The only remaining negative coverage input is on support three. -/
def SupportThreeNegativeCoverage : Prop :=
  ∀ x : NegativeSupport3,
    3 ≤ supportSize4 (Classical.choose x.property) →
    ∃ i, negativePoint i = x

/-- Support-two positivity removes that stratum from the old coverage gap. -/
theorem supportTwoThreeCoverage_of_supportThree
    (hcover : SupportThreeNegativeCoverage) : SupportTwoThreeNegativeCoverage := by
  intro x hs2
  let α := Classical.choose x.property
  have hspec := Classical.choose_spec x.property
  by_cases hs3 : 3 ≤ supportSize4 α
  · exact hcover x hs3
  · have hslt : supportSize4 α < 3 := Nat.lt_of_not_ge hs3
    have hsle : supportSize4 α ≤ 2 := Nat.le_of_lt_succ hslt
    have hseq : supportSize4 α = 2 := Nat.le_antisymm hsle hs2
    have hpos : IsFZPD4 α := isFZPD4_of_supportSize4_eq_two α hseq
    exact (hspec.2.2.2 hpos).elim

/-- The full numbered statement is reduced to negative coverage on support three. -/
theorem paper_support3_f3_of_supportThreeCoverage
    (hcover : SupportThreeNegativeCoverage) : Statement_support3_f3 := by
  exact paper_support3_f3_of_supportTwoThreeCoverage
    (supportTwoThreeCoverage_of_supportThree hcover)

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.support2Pair_eq_transform
#print axioms Zpd.FzpdM2.SupportF3.support4_support2Pair
#print axioms Zpd.FzpdM2.SupportF3.support2Pair_apply_left
#print axioms Zpd.FzpdM2.SupportF3.support2Pair_apply_right
#print axioms Zpd.FzpdM2.SupportF3.support2Scale_ne
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_support2RepForm
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_support2Pair
#print axioms Zpd.FzpdM2.SupportF3.eq_of_support4_eq_pair
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_of_support4_eq_pair
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_of_supportSize4_eq_two
#print axioms Zpd.FzpdM2.SupportF3.SupportThreeNegativeCoverage
#print axioms Zpd.FzpdM2.SupportF3.supportTwoThreeCoverage_of_supportThree
#print axioms Zpd.FzpdM2.SupportF3.paper_support3_f3_of_supportThreeCoverage
