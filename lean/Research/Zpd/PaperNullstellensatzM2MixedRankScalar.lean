import Research.Zpd.PaperNullstellensatzM2DepthFourLower
import Research.Zpd.PaperNullstellensatzM2MiddleScalar
import Research.Zpd.PaperNullstellensatzM2RunGap

/-!
# The exact mixed-rank scalar obstruction at the ten-label boundary

A minimal detected four-set `A` and a minimal detected balanced set `T`
have at most four labels in common.  Their local scalars synchronize unless
that intersection has exactly two labels.  In the remaining case, unequal
scalars produce a particularly rigid residual certificate: a common isolated
support word, exact run-cover cost seven, no odd `A`-gaps, and residual
detection of the seven-label union `A ∪ T`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MixedRankScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.ComplementBoundary
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.SupportedParityPath

variable {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- A minimal detected four-set synchronizes with any disjoint detected
set through the detected complement of the four-set. -/
lemma scalar_eq_of_disjoint_minimal_four
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTdet : Detected α T)
    (hAcard : A.card = 4)
    (hdisj : Disjoint A T) {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) :
    lamA = lamT := by
  have hCdet : Detected α Aᶜ := detected_compl_of_MinimalDetected hAmin
  have hCcardSix : Aᶜ.card = 6 := by
    rw [Finset.card_compl, Fintype.card_fin, hAcard]
  have hCcard : Aᶜ.card < 7 := by
    rw [hCcardSix]
    exact of_decide_eq_true rfl
  obtain ⟨lamC, hC⟩ := hP Aᶜ hCcard
  have hAlamC : lamA = lamC := scalar_eq_compl_of_minimalDetected
    hAmin.1 (not_detected_erase_of_minimalDetected hAmin) hA hC
  have hTsub : T ⊆ Aᶜ := by
    intro x hxT
    exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hxT)
  obtain ⟨σ, hσ⟩ := hTdet
  have hTlamC : lamT = lamC := lam_eq_of_subset hTsub hT hC σ hσ
  exact hAlamC.trans hTlamC.symm

/-- The only possible scalar gap between a minimal detected four-set and a
minimal detected balanced five-set is the split-two intersection case.
Intersection zero uses the complement of the four-set; intersection one uses
the complement of the five-set; intersection three is a direct allowed-union
step.  Intersection four is excluded by minimality of the five-set. -/
theorem scalar_eq_of_card_inter_ne_two
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    (hinter : (A ∩ T).card ≠ 2) {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) :
    lamA = lamT := by
  have hinterLe : (A ∩ T).card ≤ 4 := by
    have hle := Finset.card_le_card (Finset.inter_subset_left : A ∩ T ⊆ A)
    rw [hAcard] at hle
    exact hle
  have hinterNeFour : (A ∩ T).card ≠ 4 := by
    intro hfour
    have hinterEq : A ∩ T = A := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [hfour, hAcard]
    have hAT : A ⊆ T := Finset.inter_eq_left.mp hinterEq
    have hAproper : A ⊂ T := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hAT, ?_⟩
      intro heq
      have hc := congrArg Finset.card heq
      rw [hAcard, hTcard] at hc
      exact (of_decide_eq_true rfl : (4 : ℕ) ≠ 5) hc
    exact hTmin.2 A hAproper hAmin.1
  have hcases : (A ∩ T).card = 0 ∨ (A ∩ T).card = 1 ∨
      (A ∩ T).card = 3 := by omega
  rcases hcases with hzero | hone | hthree
  · have hdisj : Disjoint A T := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hzero)
    exact scalar_eq_of_disjoint_minimal_four hP hAmin hTmin.1
      hAcard hdisj hA hT
  · have hCdet : Detected α Tᶜ := detected_compl_of_MinimalDetected hTmin
    have hCcard : Tᶜ.card = 5 := by
      rw [Finset.card_compl, Fintype.card_fin, hTcard]
    obtain ⟨lamC, hC⟩ := hP Tᶜ (by rw [hCcard]; exact of_decide_eq_true rfl)
    have hTlamC : lamT = lamC := scalar_eq_compl_of_minimalDetected_balanced
      (q := 5) hTcard hTmin.1 (not_detected_erase_of_minimalDetected hTmin) hT hC
    have hsplit := Finset.card_sdiff_add_card_inter A T
    rw [Finset.sdiff_eq_inter_compl, hAcard, hone] at hsplit
    have hinterC : (A ∩ Tᶜ).card = 3 := by omega
    have hlarge : A.card < (A ∩ Tᶜ).card + 2 := by
      rw [hAcard, hinterC]
      exact of_decide_eq_true rfl
    have hAlamC : lamA = lamC :=
      Zpd.PaperM2.EvenBoundary.scalar_eq_of_inter_card_lt_even
        (q := 5) hP hAmin.1 hCdet hA hC hCcard hlarge
    exact hAlamC.trans hTlamC.symm
  · have hlarge : A.card < (A ∩ T).card + 2 := by
      rw [hAcard, hthree]
      exact of_decide_eq_true rfl
    exact Zpd.PaperM2.EvenBoundary.scalar_eq_of_inter_card_lt_even
      (q := 5) hP hAmin.1 hTmin.1 hA hT hTcard hlarge

/-- **Supported-path connector.**  Let `A` be a minimal detected four-set.
If a detected middle path reaches a five-set `V` that is disjoint from `A`
or has union with `A` of size at most six, then the scalar at the path's
initial vertex agrees with the scalar at `A`.  No minimality assumption is
made on any intermediate or final path vertex. -/
theorem scalar_eq_of_middlePath_of_nearOrDisjoint
    (hP : PartitionProp α β 7) {A T V : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hVcard : V.card = 5)
    (hpath : Relation.ReflTransGen (MiddleStep α 5 6) T V)
    (hVdet : Detected α V) (hnear : NearOrDisjoint A V)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) :
    lamA = lamT := by
  have hVallowed : V.card < 7 := by
    rw [hVcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamV, hV⟩ := hP V hVallowed
  have hu : 6 < 7 := of_decide_eq_true rfl
  have hTVlam : lamT = lamV := Zpd.PaperM2.MiddleScalar.lam_eq_of_middlePath
    hP hu hpath hVdet hT hV
  have hAVlam : lamA = lamV := by
    rcases hnear with hdisj | hunion
    · exact scalar_eq_of_disjoint_minimal_four hP hAmin hVdet
        hAcard hdisj hA hV
    · have hUnionLt : (A ∪ V).card < 7 :=
        lt_of_le_of_lt hunion (of_decide_eq_true rfl)
      have hstep : UnionStep α 7 A V := by
        refine ⟨?_, hVallowed, hAmin.1, hVdet, hUnionLt⟩
        rw [hAcard]
        exact of_decide_eq_true rfl
      exact lam_eq_of_unionStep hP hstep hA hV
  exact hAVlam.trans hTVlam.symm

/-- Parity-cover form of the supported-path connector.  If two endpoints
are parity covers of one source support word, it suffices to find any parity
cover near or disjoint from the minimal detected four-set. -/
theorem scalar_eq_of_exists_near_parityCover
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (σ : Equiv.Perm (Fin 10)) (hσ : α σ ≠ 0)
    {k₀ : ℕ} (hk₀ : k₀ ≤ 5) (hTeq : T = parityCover (q := 5) σ k₀)
    (hex : ∃ k ≤ 5, NearOrDisjoint A (parityCover (q := 5) σ k))
    {lamA lamT : F}
    (hA : ∀ τ, partSum β A τ = lamA * partSum α A τ)
    (hT : ∀ τ, partSum β T τ = lamT * partSum α T τ) :
    lamA = lamT := by
  obtain ⟨k, hk, hnear⟩ := hex
  have hpath := detected_parityCover_path_of_le (α := α) σ hσ hk₀ hk
  rw [← hTeq] at hpath
  have hVdet : Detected α (parityCover (q := 5) σ k) :=
    detected_parityCover (α := α) (q := 5) σ k hσ
  have hVcard : (parityCover (q := 5) σ k).card = 5 := card_parityCover (q := 5) σ k
  exact scalar_eq_of_middlePath_of_nearOrDisjoint hP hAmin hAcard
    hVcard hpath hVdet hnear hA hT

/-- **Exact split-two equality certificate.**  If the local scalars of a
minimal detected four-set `A` and a minimal detected balanced five-set `T`
differ, then their intersection is split two.  Moreover there is a word `σ`
isolated by both `T` and `Tᶜ` such that:

* `σ` supports the residual at the scalar of `A`;
* its run-cover bound at `A` is exactly seven;
* it has no odd `A`-gaps; and
* `A ∪ T` is a seven-label partition isolating `σ` and detected by that
  residual.

Thus any further mixed-rank argument need only analyze this equality case. -/
theorem exists_splitTwo_equality_certificate_of_scalar_ne
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ σ : Equiv.Perm (Fin 10),
      (A ∩ T).card = 2 ∧ α σ ≠ 0 ∧ residual α β lamA σ ≠ 0 ∧
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
      Isolates (A ∪ T) σ ∧ (A ∪ T).card = 7 ∧
      Detected (residual α β lamA) (A ∪ T) := by
  have hinter : (A ∩ T).card = 2 := by
    by_contra hnot
    exact hne (scalar_eq_of_card_inter_ne_two hP hAmin hTmin
      hAcard hTcard hnot hA hT)
  obtain ⟨σ, hTisol, hTCisol, hTsum, hTCsum⟩ :=
    exists_isolates_compl_of_minimalDetected_balanced
      (q := 5) hTcard hTmin.1 (not_detected_erase_of_minimalDetected hTmin)
  have hασ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTsum
    exact hTsum
  have hβσ : β σ = lamT * α σ := by
    have heq := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at heq
    exact heq
  have hres : residual α β lamA σ ≠ 0 := by
    change β σ - lamA * α σ ≠ 0
    rw [hβσ]
    apply sub_ne_zero.mpr
    intro heq
    exact hne (mul_right_cancel₀ hασ heq).symm
  have hoddLe := Zpd.PaperM2.RunGap.oddGapCount_add_four_le_card_of_residual_apply_ne_zero
    (q := 5) hP hAmin.1 hA hres
  rw [hAcard] at hoddLe
  have hodd : oddGapCount A σ = 0 := by omega
  have hboundGe := Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
    hP hAmin.1 hA hres
  have hboundLe := runCoverBound_le_parity σ A
  rw [hAcard] at hboundLe
  have hbound : runCoverBound σ A = 7 := by omega
  have hUnionIsol : Isolates (A ∪ T) σ :=
    hTisol.mono (Finset.subset_union_right : T ⊆ A ∪ T)
  have hUnionCard : (A ∪ T).card = 7 := by
    have hc := Finset.card_union_add_card_inter A T
    rw [hAcard, hTcard, hinter] at hc
    exact by omega
  have hUnionDet : Detected (residual α β lamA) (A ∪ T) := by
    refine ⟨σ, ?_⟩
    rw [partSum_of_singleton _ hUnionIsol]
    exact hres
  exact ⟨σ, hinter, hασ, hres, hbound, hodd, hUnionIsol,
    hUnionCard, hUnionDet⟩

end Zpd.PaperM2.MixedRankScalar
