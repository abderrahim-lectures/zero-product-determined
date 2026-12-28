import Research.Zpd.PaperNullstellensatzM2TargetIncidence
import Research.Zpd.PaperNullstellensatzM2ReducedPrefix

/-!
# Mixed-rank disconnection at the first open depth-four boundary

A normalized zero-four/nonzero-five certificate is itself a disconnection
certificate.  Enlarging the zero-scalar four-set to a detected five-set gives
two detected middle vertices with different partition scalars, so no middle
path (and, using minimality, no short path) can join them.

Consequently the first open depth-four instance follows from middle
connectivity only for mixed-rank sources occurring in partition pairs.  This
is a new conditional reduction; no general connectivity theorem is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MixedDisconnection

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.SupportSurgery

universe u

variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- The zero-scalar equation in the form used by scalar-transport lemmas. -/
lemma target_eq_zero_mul_of_zeroFourFiveConfigurationAt
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    ∀ σ, partSum β A σ = 0 * partSum α A σ := by
  obtain ⟨_hAmin, _hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ :=
    hconfig
  intro σ
  rw [hAzero σ, zero_mul]

/-- A depth-four low-margin vector has zero total coefficient sum, using the
empty staircase partition. -/
theorem totalSum_eq_zero_of_lowMarginKernel_four
    (hK : LowMarginKernel α 4) :
    (∑ σ : Equiv.Perm (Fin 10), α σ) = 0 := by
  have hempty : (∅ : Finset (Fin 10)).card < 4 := by
    exact of_decide_eq_true rfl
  have hzero := hK ∅ hempty (1 : Equiv.Perm (Fin 10))
  rw [Zpd.PaperM2.StaircasePencil.partSum_empty] at hzero
  exact hzero

/-- The normalized zero-four/nonzero-five configuration has mixed minimal
ranks, by definition. -/
theorem hasMixedMinimalRanks_of_zeroFourFiveConfigurationAt
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    HasMixedMinimalRanks α := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, _hAzero, _hT, _hmu, _hinter⟩ :=
    hconfig
  exact ⟨A, T, hAmin, hAcard, hTmin, hTcard⟩

/-- **Normalized middle disconnection.**  A detected five-set containing the
zero-scalar four-set cannot be connected by a middle path to the nonzero-scalar
five-set. -/
theorem not_middleConnected_of_zeroFourFiveConfigurationAt
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    ¬ MiddleConnected α 5 (5 + 1) := by
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ :=
    target_eq_zero_mul_of_zeroFourFiveConfigurationAt hconfig
  obtain ⟨hAmin, hAcard, hTmin, hTcard, _hAzero, hT, hmu, _hinter⟩ :=
    hconfig
  have hAcardLe : A.card ≤ 5 := by omega
  have hfiveLe : 5 ≤ 10 := by exact of_decide_eq_true rfl
  obtain ⟨V, hAV, hVcard, hVdet⟩ :=
    Zpd.PaperM2.PartitionKernel.exists_detected_superset_card
      hAmin.1 hAcardLe hfiveLe
  have hVallowed : V.card < 7 := by
    rw [hVcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamV, hV⟩ := hP V hVallowed
  obtain ⟨σ, hσ⟩ := hAmin.1
  have hzeroV : 0 = lamV := lam_eq_of_subset hAV hA hV σ hσ
  intro hconn
  have hpath : Relation.ReflTransGen (MiddleStep α 5 (5 + 1)) V T :=
    hconn V T hVcard hTcard hVdet hTmin.1
  have hu : 5 + 1 < 7 := by exact of_decide_eq_true rfl
  have hVmu : lamV = mu := Zpd.PaperM2.MiddleScalar.lam_eq_of_middlePath
    hP hu hpath hTmin.1 hV hT
  exact hmu (hzeroV.trans hVmu).symm

/-- The same two normalized sets also rule out connectivity of the
inclusion-minimal short-link graph. -/
theorem not_shortConnected_of_zeroFourFiveConfigurationAt
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    ¬ ShortConnected α := by
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ :=
    target_eq_zero_mul_of_zeroFourFiveConfigurationAt hconfig
  obtain ⟨hAmin, _hAcard, hTmin, _hTcard, _hAzero, hT, hmu, _hinter⟩ :=
    hconfig
  intro hconn
  have hpath : Relation.ReflTransGen (ShortStep α) A T :=
    hconn A T hAmin hTmin
  have hzeroMu : 0 = mu := scalar_eq_of_shortPath
    hP hK hpath hTmin hA hT
  exact hmu hzeroMu.symm

/-- A normalized configuration therefore lies in the canonical
support-reduced class surviving two-word surgery. -/
theorem middleSupportReduced_of_zeroFourFiveConfigurationAt
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    MiddleSupportReduced α 5 := by
  have hnot : ¬ MiddleConnected α 5 (5 + 1) :=
    not_middleConnected_of_zeroFourFiveConfigurationAt hP hconfig
  have hq : 1 ≤ 5 := by exact of_decide_eq_true rfl
  exact middleSupportReduced_of_not_middleConnected hq hnot

/-- The full structural certificate carried by a normalized configuration. -/
theorem disconnection_certificate_of_zeroFourFiveConfigurationAt
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    HasMixedMinimalRanks α ∧ ¬ ShortConnected α ∧
      ¬ MiddleConnected α 5 (5 + 1) ∧ MiddleSupportReduced α 5 ∧
      (∑ σ : Equiv.Perm (Fin 10), α σ) = 0 := by
  exact ⟨hasMixedMinimalRanks_of_zeroFourFiveConfigurationAt hconfig,
    not_shortConnected_of_zeroFourFiveConfigurationAt hP hK hconfig,
    not_middleConnected_of_zeroFourFiveConfigurationAt hP hconfig,
    middleSupportReduced_of_zeroFourFiveConfigurationAt hP hconfig,
    totalSum_eq_zero_of_lowMarginKernel_four hK⟩

/-- **Cross-support undetected separator.**  In the uniform-target branch,
every target-support word and residual-support word are separated by a
balanced partition on which all three vectors are undetected.  This is a
consequence of normalized middle disconnection, not of support cardinalities. -/
theorem exists_undetected_separator_of_target_residual_support
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {σ τ : Equiv.Perm (Fin 10)} (hσ : β σ ≠ 0)
    (hτ : residual α β mu τ ≠ 0) :
    ∃ U : Finset (Fin 10), U.card = 5 ∧ ¬ Detected α U ∧
      ¬ Detected β U ∧ ¬ Detected (residual α β mu) U ∧
      ¬ SameBlock U σ τ := by
  have hred : MiddleSupportReduced α 5 :=
    middleSupportReduced_of_zeroFourFiveConfigurationAt hP hconfig
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ := hconfig
  have hKβ : LowMarginKernel β 4 := lowMarginKernel_target_of_partitionProp hP hK
  have hγsupport : coeffSupport (residual α β mu) = coeffSupport α \ coeffSupport β :=
    Zpd.PaperM2.TargetIncidence.coeffSupport_residual_eq_sdiff_of_no_target_four
      hP hKβ hno hTmin hTcard hT hmu
  have hτmem : τ ∈ coeffSupport (residual α β mu) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩
  have hτdiff : τ ∈ coeffSupport α \ coeffSupport β := by
    rw [← hγsupport]
    exact hτmem
  have hατ : α τ ≠ 0 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hτdiff).1).2
  have hβτ : β τ = 0 := by
    by_contra hne
    exact (Finset.mem_sdiff.mp hτdiff).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hne⟩)
  have hασ : α σ ≠ 0 := by
    intro hzero
    have hβzero := Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hzero
    exact hσ hβzero
  have hστ : σ ≠ τ := by
    intro heq
    subst τ
    exact hσ hβτ
  obtain ⟨U, hUcard, hUundet, hUsep⟩ := hred σ τ hασ hατ hστ
  have hUallowed : U.card < 7 := by
    rw [hUcard]
    exact of_decide_eq_true rfl
  have hUβ : ¬ Detected β U := by
    intro hdet
    exact hUundet (Zpd.PaperM2.TargetIncidence.detected_source_of_detected_target
      hP hUallowed hdet)
  have hUγ : ¬ Detected (residual α β mu) U := by
    intro hdet
    exact hUundet (detected_alpha_of_detected_residual hP hUallowed hdet)
  exact ⟨U, hUcard, hUundet, hUβ, hUγ, hUsep⟩

/-- A short-graph premise for the first open depth-four instance.  This
weakens P128's global mixed-rank connector by restricting to sources that
occur in a partition pair. -/
def MixedDepthFourShortConnected (F : Type u) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 → LowMarginKernel α 4 →
      HasMixedMinimalRanks α → ShortConnected α

/-- The pair-restricted short-graph premise rules out the normalized
configuration. -/
theorem zeroFourFiveScalarSync_of_mixedDepthFourShortConnected
    (hconn : MixedDepthFourShortConnected F) :
    ZeroFourFiveScalarSync F := by
  intro α β hP hK hconfig
  obtain ⟨A, T, mu, hconfigAt⟩ := hconfig
  have hmixed : HasMixedMinimalRanks α :=
    hasMixedMinimalRanks_of_zeroFourFiveConfigurationAt hconfigAt
  have hshort : ShortConnected α := hconn α β hP hK hmixed
  exact not_shortConnected_of_zeroFourFiveConfigurationAt
    hP hK hconfigAt hshort

/-- The pair-restricted short-graph premise implies the first open depth-four
partition property. -/
theorem depthFourPartitionProperty_five_of_mixedDepthFourShortConnected
    (hconn : MixedDepthFourShortConnected F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  exact depthFourPartitionProperty_five_of_zeroFourFiveScalarSync
    (zeroFourFiveScalarSync_of_mixedDepthFourShortConnected hconn)

/-- P128's unrestricted mixed-rank short-connectivity premise supplies the
weaker pair-restricted premise above. -/
theorem mixedDepthFourShortConnected_of_global
    (hconn : ∀ α : Equiv.Perm (Fin 10) → F,
      HasMixedMinimalRanks α → ShortConnected α) :
    MixedDepthFourShortConnected F := by
  intro α _β _hP _hK hmixed
  exact hconn α hmixed

/-- Exact new connectivity premise for the first open depth-four instance.
Only sources with mixed minimal ranks, and only sources occurring as the
first vector of a partition pair, are quantified over. -/
def MixedDepthFourMiddleConnected (F : Type u) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 → LowMarginKernel α 4 →
      HasMixedMinimalRanks α → MiddleConnected α 5 (5 + 1)

/-- Mixed-rank middle connectivity rules out the normalized zero-four/
nonzero-five configuration. -/
theorem zeroFourFiveScalarSync_of_mixedDepthFourMiddleConnected
    (hconn : MixedDepthFourMiddleConnected F) :
    ZeroFourFiveScalarSync F := by
  intro α β hP hK hconfig
  obtain ⟨A, T, mu, hconfigAt⟩ := hconfig
  have hmixed : HasMixedMinimalRanks α :=
    hasMixedMinimalRanks_of_zeroFourFiveConfigurationAt hconfigAt
  have hmiddle : MiddleConnected α 5 (5 + 1) :=
    hconn α β hP hK hmixed
  exact not_middleConnected_of_zeroFourFiveConfigurationAt
    hP hconfigAt hmiddle

/-- **New reduction.**  Mixed-rank middle connectivity implies the complete
first open depth-four partition property. -/
theorem depthFourPartitionProperty_five_of_mixedDepthFourMiddleConnected
    (hconn : MixedDepthFourMiddleConnected F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  exact depthFourPartitionProperty_five_of_zeroFourFiveScalarSync
    (zeroFourFiveScalarSync_of_mixedDepthFourMiddleConnected hconn)

/-- Conditional corrected source instance at `(d,m) = (7,10)`.  The premise
is exactly `MixedDepthFourMiddleConnected F`, not an existence assertion. -/
theorem paper_thm_source_statement_seven_ten_of_mixedDepthFourMiddleConnected
    (hconn : MixedDepthFourMiddleConnected F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  exact paper_thm_source_statement_seven_ten_of_zeroFourFiveScalarSync
    (zeroFourFiveScalarSync_of_mixedDepthFourMiddleConnected hconn)

/-- The sharper short-graph premise also gives the corrected `(7,10)`
source instance. -/
theorem paper_thm_source_statement_seven_ten_of_mixedDepthFourShortConnected
    (hconn : MixedDepthFourShortConnected F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  exact paper_thm_source_statement_seven_ten_of_zeroFourFiveScalarSync
    (zeroFourFiveScalarSync_of_mixedDepthFourShortConnected hconn)

end Zpd.PaperM2.MixedDisconnection
