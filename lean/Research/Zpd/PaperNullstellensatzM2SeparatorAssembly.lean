import Research.Zpd.PaperNullstellensatzM2UniformTarget
import Research.Zpd.PaperNullstellensatzM2NonzeroFourElimination

/-!
# Assembly of the uniform-target separator and the remaining four-set case

The P135 separator eliminates a normalized configuration whenever the target
has no minimal detected four-set.  This module makes the two resulting steps
explicit.  First, a disjoint zero-scalar four-set supplies that hypothesis and
hence completes the `B4` assembly.  Second, if a target-minimal four-set does
exist, both its complement and the complement of the zero four-set have
balanced minimal detected blocks, and those blocks meet in exactly three
labels.  No finite enumeration or unproved separator is assumed here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SeparatorAssembly

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar

universe u

variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- The label-independent form of the finite separator input.  The cardinality
hypotheses are exactly those of the normalized `(4,5,2)` configuration. -/
def UniversalTopCubeSeparator (F : Type u) [Field F] : Prop :=
  ∀ A T : Finset (Fin 10), A.card = 4 → T.card = 5 → (A ∩ T).card = 2 →
    Zpd.PaperM2.UniformTarget.TopCubeSeparatorCertificate F A T

/-- The second and independent residual input after the uniform-target
separator: no normalized pair has a target-minimal detected four-set.  This is
stated directly at a configuration, without a packaged existence premise. -/
def TargetMinimalFourExclusion (F : Type u) [Field F] : Prop :=
  ∀ (α β : Equiv.Perm (Fin 10) → F),
    PartitionProp α β 7 → LowMarginKernel α 4 →
    ∀ (A T : Finset (Fin 10)) (mu : F),
      ZeroFourFiveConfigurationAt α β A T mu →
      ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4

/-- Apply a separator proved for every normalized label pair to the original
uniform-target theorem. -/
theorem false_of_uniform_target_of_universalTopCubeSeparator
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    (hsep : UniversalTopCubeSeparator F) : False := by
  have hconfig0 := hconfig
  obtain ⟨_hAmin, hAcard, _hTmin, hTcard, _hAzero, _hT, _hmu, hinter⟩ := hconfig
  have hcert : Zpd.PaperM2.UniformTarget.TopCubeSeparatorCertificate F A T :=
    hsep A T hAcard hTcard hinter
  exact Zpd.PaperM2.UniformTarget.false_of_uniform_target_of_topCubeSeparatorCertificate
    hP hK hconfig0 hno hcert

/-- Complete the uniform-target assembly in the `B4` complement case.  P135's
nonzero-four elimination supplies exactly the extra target hypothesis needed
by the separator. -/
theorem false_of_complement_four_of_topCubeSeparatorCertificate
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hcert : Zpd.PaperM2.UniformTarget.TopCubeSeparatorCertificate F A T) : False := by
  have hno : ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4 :=
    Zpd.PaperM2.NonzeroFourElimination.target_no_minimalDetected_card_four_of_complement_four
      hP hK hconfig hBmin hBcard hBC hB
  exact Zpd.PaperM2.UniformTarget.false_of_uniform_target_of_topCubeSeparatorCertificate
    hP hK hconfig hno hcert

/-- The separator and the target-four exclusion are the only two inputs needed
for normalized scalar synchronization. -/
theorem zeroFourFiveScalarSync_of_universalTopCubeSeparator
    (hsep : UniversalTopCubeSeparator F)
    (hfour : TargetMinimalFourExclusion F) : ZeroFourFiveScalarSync F := by
  intro α β hP hK hconfig
  obtain ⟨A, T, mu, hconfigAt⟩ := hconfig
  by_cases hf : ∃ C : Finset (Fin 10), MinimalDetected β C ∧ C.card = 4
  · obtain ⟨C, hCmin, hCcard⟩ := hf
    exact (hfour α β hP hK A T mu hconfigAt C hCmin) hCcard
  · push Not at hf
    exact false_of_uniform_target_of_universalTopCubeSeparator
      hP hK hconfigAt hf hsep

/-- Assemble the complete depth-four instance from the two explicit residual
inputs. -/
theorem depthFourPartitionProperty_five_of_universalTopCubeSeparator
    (hsep : UniversalTopCubeSeparator F)
    (hfour : TargetMinimalFourExclusion F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  exact depthFourPartitionProperty_five_of_zeroFourFiveScalarSync
    (zeroFourFiveScalarSync_of_universalTopCubeSeparator hsep hfour)

/-- The same two inputs give the staircase partition lemma at `(7,10)`. -/
theorem partitionLemma_seven_ten_of_universalTopCubeSeparator
    (hsep : UniversalTopCubeSeparator F)
    (hfour : TargetMinimalFourExclusion F) :
    Zpd.PaperM2.PartitionKernel.PartitionLemma F 7 10 := by
  have hFive : Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 :=
    depthFourPartitionProperty_five_of_universalTopCubeSeparator hsep hfour
  exact Zpd.PaperM2.DepthFourReduction.partitionLemma_evenBoundary_of_depthFour
    (q := 5) hFive

/-- Conditional corrected source instance.  Its conclusion uses the canonical
`g = lam • f` orientation; no unconditional source theorem is asserted. -/
theorem paper_thm_source_statement_seven_ten_of_universalTopCubeSeparator
    (hsep : UniversalTopCubeSeparator F)
    (hfour : TargetMinimalFourExclusion F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  exact paper_thm_source_statement_seven_ten_of_zeroFourFiveScalarSync
    (zeroFourFiveScalarSync_of_universalTopCubeSeparator hsep hfour)

/-- If a normalized configuration has a target-minimal four-set `C`, then the
zero four-set `A` and the nonzero four-set `C` both have balanced minimal
complement blocks.  Write `lamC` for the nonzero scalar at `C`.  The zero and
`lamC` blocks can be chosen to meet in exactly three labels.

This is the precise residual case after the uniform-target separator.  A
four-label complement block on either side would contradict P135's
nonzero-four elimination; after excluding that alternative, intersection at
least four would give a short link and identify the two distinct scalars. -/
theorem exists_selfDual_complement_blocks_of_target_minimalDetected_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ (B D : Finset (Fin 10)) (lamC : F),
      B ⊆ Aᶜ ∧ D ⊆ Cᶜ ∧
      MinimalDetected α B ∧ MinimalDetected α D ∧
      B.card = 5 ∧ D.card = 5 ∧
      (∀ σ, partSum β B σ = 0 * partSum α B σ) ∧
      (∀ σ, partSum β D σ = lamC * partSum α D σ) ∧
      MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      lamC ≠ 0 ∧ (B ∩ D).card = 3 ∧ B ∩ D = (A ∪ C)ᶜ := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, _hinter⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  obtain ⟨lamC, hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  have hzeroNe : (0 : F) ≠ mu := Ne.symm hmu
  obtain ⟨B, lamB, hBA, hBmin, hBcards, hBscalar, hBlam, _hBAdisj, _hBT⟩ :=
    Zpd.PaperM2.SynchronizedBlocks.exists_synchronized_sourceCompl_block_of_scalar_ne
      hP hK hAmin hTmin hAcard hTcard hA hT hzeroNe
  have hB : ∀ σ, partSum β B σ = 0 * partSum α B σ := by
    intro σ
    rw [hBscalar σ, hBlam]
  have hBcard : B.card = 5 := by
    by_contra hnotFive
    have hBfour : B.card = 4 := by omega
    exact Zpd.PaperM2.NonzeroFourElimination.not_exists_different_scalar_four_of_complement_four
      hP hK hAmin hBmin hCmin hAcard hBfour hCcard hBA hA hB hC hlamC
  have hCcomplDet : Detected α Cᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hCmin
  obtain ⟨D, hDC, hDmin⟩ := exists_minimalDetected_subset hCcomplDet
  obtain ⟨hDlower, hDupper⟩ := card_bounds_of_lowMarginKernel_four hK hDmin
  have hDcards : D.card = 4 ∨ D.card = 5 := by omega
  have hDallowed : D.card < 7 := by omega
  obtain ⟨lamD, hDscalar⟩ := hP D hDallowed
  have hCDdisj : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    exact (Finset.mem_compl.mp (hDC hxD)) hxC
  have hDlam' : lamC = lamD :=
    scalar_eq_of_disjoint_minimal_four (lamA := lamC) (lamT := lamD)
      hP hCmin hDmin.1 hCcard hCDdisj hC hDscalar
  have hDlam : lamD = lamC := hDlam'.symm
  have hD : ∀ σ, partSum β D σ = lamC * partSum α D σ := by
    intro σ
    rw [hDscalar σ, hDlam]
  have hDcard : D.card = 5 := by
    by_contra hnotFive
    have hDfour : D.card = 4 := by omega
    exact Zpd.PaperM2.NonzeroFourElimination.not_exists_different_scalar_four_of_complement_four
      hP hK hCmin hDmin hAmin hCcard hDfour hAcard hDC hC hD hA (Ne.symm hlamC)
  have hACnear : ¬ NearOrDisjoint A C := by
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hCmin hnear hA hC
    exact hlamC heq.symm
  have hACone : (A ∩ C).card = 1 :=
    card_inter_eq_one_of_not_nearOrDisjoint hAcard hCcard hACnear
  let R : Finset (Fin 10) := (A ∪ C)ᶜ
  have hACunion : (A ∪ C).card = 7 := by
    have hc := Finset.card_union_add_card_inter A C
    rw [hAcard, hCcard, hACone] at hc
    have hfinal : (A ∪ C).card = 7 := by omega
    exact hfinal
  have hRcard : R.card = 3 := by
    dsimp only [R]
    rw [Finset.card_compl, Fintype.card_fin, hACunion]
  have hCBinter : (C ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hCmin hBmin hCcard hBcard hne hC hB
    exact hlamC heq
  have hBCinter : (B ∩ C).card = 2 := by
    rw [Finset.inter_comm]
    exact hCBinter
  have hBCdiffCard : (B \ C).card = 3 := by
    have hc := Finset.card_sdiff_add_card_inter B C
    rw [hBcard, hBCinter] at hc
    have hfinal : (B \ C).card = 3 := by omega
    exact hfinal
  have hBCdiffSub : B \ C ⊆ R := by
    intro x hx
    have hxB := (Finset.mem_sdiff.mp hx).1
    have hxC := (Finset.mem_sdiff.mp hx).2
    apply Finset.mem_compl.mpr
    intro hxUnion
    rcases Finset.mem_union.mp hxUnion with hxA | hxC'
    · exact (Finset.mem_compl.mp (hBA hxB)) hxA
    · exact hxC hxC'
  have hBCdiffEq : B \ C = R := by
    apply Finset.eq_of_subset_of_card_le hBCdiffSub
    rw [hRcard, hBCdiffCard]
  have hRB : R ⊆ B := by
    rw [← hBCdiffEq]
    exact Finset.sdiff_subset
  have hADinter : (A ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hAmin hDmin hAcard hDcard hne hA hD
    exact hlamC heq.symm
  have hDAinter : (D ∩ A).card = 2 := by
    rw [Finset.inter_comm]
    exact hADinter
  have hDAdiffCard : (D \ A).card = 3 := by
    have hc := Finset.card_sdiff_add_card_inter D A
    rw [hDcard, hDAinter] at hc
    have hfinal : (D \ A).card = 3 := by omega
    exact hfinal
  have hDAdiffSub : D \ A ⊆ R := by
    intro x hx
    have hxD := (Finset.mem_sdiff.mp hx).1
    have hxA := (Finset.mem_sdiff.mp hx).2
    apply Finset.mem_compl.mpr
    intro hxUnion
    rcases Finset.mem_union.mp hxUnion with hxA' | hxC
    · exact hxA hxA'
    · exact (Finset.mem_compl.mp (hDC hxD)) hxC
  have hDAdiffEq : D \ A = R := by
    apply Finset.eq_of_subset_of_card_le hDAdiffSub
    rw [hRcard, hDAdiffCard]
  have hRD : R ⊆ D := by
    rw [← hDAdiffEq]
    exact Finset.sdiff_subset
  have hRinter : R ⊆ B ∩ D := Finset.subset_inter hRB hRD
  have hinterLower : 3 ≤ (B ∩ D).card := by
    rw [← hRcard]
    exact Finset.card_le_card hRinter
  have hinterUpper : (B ∩ D).card ≤ 3 := by
    by_contra hnot
    have hfour : 4 ≤ (B ∩ D).card := by omega
    have hc := Finset.card_union_add_card_inter B D
    rw [hBcard, hDcard] at hc
    have hunion : (B ∪ D).card ≤ 6 := by omega
    have heq := scalar_eq_of_shortLink hP hK hBmin hDmin (Or.inr hunion) hB hD
    exact hlamC heq.symm
  have hinter : (B ∩ D).card = 3 := by omega
  have hReqInter : R = B ∩ D := by
    apply Finset.eq_of_subset_of_card_le hRinter
    rw [hRcard]
    exact hinterUpper
  have hinterEq : B ∩ D = (A ∪ C)ᶜ := by
    rw [← hReqInter]
  exact ⟨B, D, lamC, hBA, hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, hinter, hinterEq⟩

end Zpd.PaperM2.SeparatorAssembly
