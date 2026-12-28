import Research.Zpd.PaperNullstellensatzM2ForwardResidualInduction
import Research.Zpd.PaperNullstellensatzM2SparseSupport
import Research.Zpd.PaperNullstellensatzM2MixedRankExact

/-!
# Support-cardinality base cases for the first depth-four gap

A partition target inherits every low-margin kernel of its source.  The
canonical exponential isolation theorem therefore gives an unconditional
support-cardinality base case: at low-margin depth four, a target with fewer
than sixteen support words vanishes.  Consequently the proper-support
reduction of P128 need only treat targets with at least sixteen support words.
In a proper inclusion, the source then has at least seventeen support words.

This is a verified reduction, not a proof of the remaining large-support case.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ProperSupportBase

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ForwardResidualInduction

universe u

variable {F : Type u} [Field F]

/-- The second vector of a partition pair inherits the source low-margin
kernel, provided that kernel's depth is in the allowed partition range. -/
theorem lowMarginKernel_target_of_partitionProp {m d t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (ht : t ≤ d)
    (hP : PartitionProp α β d) (hK : LowMarginKernel α t) :
    LowMarginKernel β t := by
  intro U hUcard σ
  have hUd : U.card < d := lt_of_lt_of_le hUcard ht
  obtain ⟨lam, hlam⟩ := hP U hUd
  rw [hlam σ, hK U hUcard σ, mul_zero]

/-- Exponential isolation gives sixteen support words for every nonzero
vector annihilated by all staircase marginals of size below four. -/
theorem sixteen_le_coeffSupport_of_lowMarginKernel_four {m : ℕ}
    {α : Equiv.Perm (Fin m) → F} (hK : LowMarginKernel α 4) (hα : α ≠ 0) :
    16 ≤ (coeffSupport α).card := by
  have hbound := two_pow_le_support_card_of_partSum_eq_zero hα 4 hK
  have hpow : (2 : ℕ) ^ 4 = 16 := of_decide_eq_true rfl
  rw [hpow] at hbound
  exact hbound

/-- Unconditional small-target base case for depth-four partition pairs.  The
conclusion holds with scalar zero because the target itself vanishes. -/
theorem exists_smul_of_target_support_card_lt_sixteen {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (ht : 4 ≤ d)
    (hP : PartitionProp α β d) (hK : LowMarginKernel α 4)
    (hcard : (coeffSupport β).card < 16) :
    ∃ lam : F, β = lam • α := by
  have hKβ : LowMarginKernel β 4 :=
    lowMarginKernel_target_of_partitionProp ht hP hK
  have hβzero : β = 0 := by
    by_contra hβ
    have hlarge : 16 ≤ (coeffSupport β).card :=
      sixteen_le_coeffSupport_of_lowMarginKernel_four hKβ hβ
    exact (Nat.not_le_of_gt hcard) hlarge
  refine ⟨0, ?_⟩
  rw [hβzero, zero_smul]

/-- The remaining proper-support case, with the unconditional small-target
base cases removed.  The last two hypotheses are explicit premises of this
predicate, not asserted existence properties. -/
def LargeProperSupportDepthFourPartitionPropertyFive (F : Type u) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 → LowMarginKernel α 4 →
      coeffSupport β ⊂ coeffSupport α →
        16 ≤ (coeffSupport β).card → ∃ lam : F, β = lam • α

/-- P128's proper-support predicate follows from its large-target special
case.  Below sixteen target support words, the unconditional base case applies. -/
theorem properSupportDepthFourPartitionPropertyFive_of_large
    (hlarge : LargeProperSupportDepthFourPartitionPropertyFive F) :
    ProperSupportDepthFourPartitionPropertyFive F := by
  intro α β hP hK hproper
  by_cases hcard : 16 ≤ (coeffSupport β).card
  · exact hlarge α β hP hK hproper hcard
  · have hsmall : (coeffSupport β).card < 16 := Nat.lt_of_not_ge hcard
    exact exists_smul_of_target_support_card_lt_sixteen
      (of_decide_eq_true rfl) hP hK hsmall

/-- The large-target proper-support premise suffices for the whole first open
depth-four instance through P128's forward residual induction. -/
theorem depthFourPartitionProperty_five_of_largeProperSupport
    (hlarge : LargeProperSupportDepthFourPartitionPropertyFive F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  apply depthFourPartitionProperty_five_of_properSupport
  exact properSupportDepthFourPartitionPropertyFive_of_large hlarge

/-- Exact strengthened equivalent form of the first open depth-four instance. -/
theorem depthFourPartitionProperty_five_iff_largeProperSupport :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 ↔
      LargeProperSupportDepthFourPartitionPropertyFive F := by
  constructor
  · intro h α β hP hK _hproper _hlarge
    exact h α β hP hK
  · exact depthFourPartitionProperty_five_of_largeProperSupport

/-- In the remaining large proper-support case, the source has at least
seventeen support words. -/
theorem seventeen_le_coeffSupport_source
    {α β : Equiv.Perm (Fin 10) → F}
    (hproper : coeffSupport β ⊂ coeffSupport α)
    (hlarge : 16 ≤ (coeffSupport β).card) :
    17 ≤ (coeffSupport α).card := by
  have hlt : (coeffSupport β).card < (coeffSupport α).card :=
    Finset.card_lt_card hproper
  have hfinal : 17 ≤ (coeffSupport α).card := by omega
  exact hfinal

/-- Conditional pure partition lemma at `(7,10)`, with all small target
supports already discharged. -/
theorem partitionLemma_seven_ten_of_largeProperSupport
    (hlarge : LargeProperSupportDepthFourPartitionPropertyFive F) :
    PartitionLemma F 7 10 := by
  apply partitionLemma_seven_ten_of_properSupport
  exact properSupportDepthFourPartitionPropertyFive_of_large hlarge

/-- Conditional corrected source statement at `(7,10)`.  This is only the
first matrix instance; no general source theorem is claimed. -/
theorem paper_thm_source_statement_seven_ten_of_largeProperSupport
    (hlarge : LargeProperSupportDepthFourPartitionPropertyFive F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  apply paper_thm_source_statement_seven_ten_of_properSupport
  exact properSupportDepthFourPartitionPropertyFive_of_large hlarge

/-- The narrowed residual gap: proper and large target support, and genuinely
mixed inclusion-minimal detected ranks four and five. -/
def LargeMixedProperSupportDepthFourPartitionPropertyFive
    (F : Type u) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 → LowMarginKernel α 4 →
      coeffSupport β ⊂ coeffSupport α →
        16 ≤ (coeffSupport β).card →
          Zpd.PaperM2.MixedRankExact.HasMixedMinimalRanks α →
            ∃ lam : F, β = lam • α

/-- The mixed-rank version implies the large proper-support version.  The two
non-mixed branches are the canonical unconditional extreme-case closures. -/
theorem largeProperSupportDepthFourPartitionPropertyFive_of_largeMixed
    (hmixed : LargeMixedProperSupportDepthFourPartitionPropertyFive F) :
    LargeProperSupportDepthFourPartitionPropertyFive F := by
  intro α β hP hK hproper hlarge
  by_cases hno : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card ≠ 4
  · exact Zpd.PaperM2.DepthFourLower.exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
      hP hK hno
  by_cases hall : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card = 4
  · exact Zpd.PaperM2.DepthFourLower.exists_smul_of_partitionProp_of_all_minimalDetected_card_four
      hP hall
  push Not at hno hall
  obtain ⟨A, hAmin, hAcard⟩ := hno
  obtain ⟨B, hBmin, hBne⟩ := hall
  obtain ⟨hBlower, hBupper⟩ :=
    Zpd.PaperM2.MixedRankExact.card_bounds_of_lowMarginKernel_four hK hBmin
  have hBcard : B.card = 5 := by
    have hfinal : B.card = 5 := by omega
    exact hfinal
  apply hmixed α β hP hK hproper hlarge
  exact ⟨A, B, hAmin, hAcard, hBmin, hBcard⟩

/-- The exact narrow equivalent of the first open depth-four instance.  All
small-target and non-mixed cases are unconditional. -/
theorem depthFourPartitionProperty_five_iff_largeMixedProperSupport :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 ↔
      LargeMixedProperSupportDepthFourPartitionPropertyFive F := by
  constructor
  · intro h α β hP hK _hproper _hlarge _hmixed
    exact h α β hP hK
  · intro hmixed
    apply depthFourPartitionProperty_five_of_largeProperSupport
    exact largeProperSupportDepthFourPartitionPropertyFive_of_largeMixed hmixed

end Zpd.PaperM2.ProperSupportBase
