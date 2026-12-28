import Research.Zpd.PaperNullstellensatzM2DepthFourLower

/-!
# An exact mixed-rank short-link reduction at `(m,d)=(10,7)`

At the first open depth-four instance, every inclusion-minimal detected set
has cardinality four or five.  Both kinds of `NearOrDisjoint` link synchronize
local scalars for this whole mixed family: a disjoint link uses the detected
complement (of size five or six), and a union link has union size at most six.
This module proves global proportionality from connectivity of the minimal
family under these short links.  It does not assert that connectivity in
general.  In particular, the old four-set connector cannot simply be reused:
two five-set partners can have union size seven.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MixedRankExact

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.CubeFiltrationKernel

variable {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- One short edge between inclusion-minimal detected sets. -/
def ShortStep (α : Equiv.Perm (Fin 10) → F)
    (T V : Finset (Fin 10)) : Prop :=
  MinimalDetected α T ∧ MinimalDetected α V ∧ NearOrDisjoint T V

/-- The minimal detected family is connected by disjoint links or by links
whose union has at most six labels. -/
def ShortConnected (α : Equiv.Perm (Fin 10) → F) : Prop :=
  ∀ T V : Finset (Fin 10), MinimalDetected α T → MinimalDetected α V →
    Relation.ReflTransGen (ShortStep α) T V

/-- At the ten-label depth-four boundary, minimal detected sets have only the
two possible cardinalities four and five. -/
lemma card_bounds_of_lowMarginKernel_four
    {T : Finset (Fin 10)} (hK : LowMarginKernel α 4)
    (hTmin : MinimalDetected α T) : 4 ≤ T.card ∧ T.card ≤ 5 := by
  have hnot : ¬ T.card < 4 := by
    intro hcard
    obtain ⟨σ, hσ⟩ := hTmin.1
    exact hσ (hK T hcard σ)
  have hlower : 4 ≤ T.card := Nat.le_of_not_gt hnot
  have hupper : T.card ≤ 5 :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
      (q := 5) hTmin
  exact ⟨hlower, hupper⟩

/-- A short link synchronizes local scalars for minimal detected sets of mixed
sizes four and five. -/
lemma scalar_eq_of_shortLink
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {T V : Finset (Fin 10)}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hnear : NearOrDisjoint T V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamT = lamV := by
  obtain ⟨hTlower, hTupper⟩ := card_bounds_of_lowMarginKernel_four hK hTmin
  obtain ⟨_hVlower, hVupper⟩ := card_bounds_of_lowMarginKernel_four hK hVmin
  have hTallowed : T.card < 7 := by
    exact by omega
  have hVallowed : V.card < 7 := by
    exact by omega
  rcases hnear with hdisj | hunion
  · have hTCdet : Detected α Tᶜ :=
      Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
    have hTCcard : Tᶜ.card < 7 := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact by omega
    obtain ⟨lamC, hC⟩ := hP Tᶜ hTCcard
    have hminErase : ∀ a ∈ T, ¬ Detected α (T.erase a) :=
      Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin
    have hTlamC : lamT = lamC :=
      Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected
        hTmin.1 hminErase hT hC
    have hVsub : V ⊆ Tᶜ := by
      intro x hxV
      exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hxV)
    obtain ⟨σ, hσ⟩ := hVmin.1
    have hVlamC : lamV = lamC := lam_eq_of_subset hVsub hV hC σ hσ
    exact hTlamC.trans hVlamC.symm
  · have hstep : UnionStep α 7 T V :=
      ⟨hTallowed, hVallowed, hTmin.1, hVmin.1,
        lt_of_le_of_lt hunion (of_decide_eq_true rfl : 6 < 7)⟩
    exact lam_eq_of_unionStep hP hstep hT hV

/-- Scalar equality transports along an entire mixed-rank short-link path. -/
lemma scalar_eq_of_shortPath
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {T V : Finset (Fin 10)}
    (hpath : Relation.ReflTransGen (ShortStep α) T V)
    (hVmin : MinimalDetected α V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamT = lamV := by
  revert lamT
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro lamT hT
      obtain ⟨σ, hσ⟩ := hVmin.1
      have hmul : lamT * partSum α V σ = lamV * partSum α V σ := by
        rw [← hT σ, ← hV σ]
      exact mul_right_cancel₀ hσ hmul
  | @head A C hAC hCV ih =>
      intro lamA hA
      rcases hAC with ⟨hAmin, hCmin, hnear⟩
      obtain ⟨_hClower, hCupper⟩ := card_bounds_of_lowMarginKernel_four hK hCmin
      have hCallowed : C.card < 7 := by
        exact by omega
      obtain ⟨lamC, hC⟩ := hP C hCallowed
      have hAClam : lamA = lamC :=
        scalar_eq_of_shortLink hP hK hAmin hCmin hnear hA hC
      have hCVlam : lamC = lamV := ih hC
      exact hAClam.trans hCVlam

/-- Conditional mixed-rank closure.  If the minimal short-link graph is
connected, every depth-four partition pair at `(10,7)` is proportional.  The
case with no minimal four-set is discharged by the canonical top-stratum
theorem; otherwise one minimal four-set supplies the common scalar. -/
theorem exists_smul_of_lowMarginKernel_four_of_shortConnected
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hconn : ShortConnected α) : ∃ lam : F, β = lam • α := by
  by_cases hno : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card ≠ 4
  · exact exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
      hP hK hno
  · push Not at hno
    obtain ⟨A, hAmin, hAcard⟩ := hno
    have hAallowed : A.card < 7 := by
      rw [hAcard]
      exact of_decide_eq_true rfl
    obtain ⟨lamA, hA⟩ := hP A hAallowed
    have hcover : SingletonCover 10 (min (7 - 1) 10) :=
      singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl)
    have hu : min (7 - 1) 10 < 7 := of_decide_eq_true rfl
    apply exists_smul_of_uniformDetectedScalar hcover hu hP lamA
    intro U hUcard hUdet
    obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
    obtain ⟨hTlower, hTupper⟩ := card_bounds_of_lowMarginKernel_four hK hTmin
    have hTallowed : T.card < 7 := by
      exact by omega
    obtain ⟨lamT, hT⟩ := hP T hTallowed
    obtain ⟨lamU, hU⟩ := hP U hUcard
    obtain ⟨σ, hσ⟩ := hTmin.1
    have hTUlam : lamT = lamU := lam_eq_of_subset hTU hT hU σ hσ
    have hpath : Relation.ReflTransGen (ShortStep α) T A := hconn T A hTmin hAmin
    have hTAlam : lamT = lamA :=
      scalar_eq_of_shortPath hP hK hpath hAmin hT hA
    have hUAlam : lamU = lamA := hTUlam.symm.trans hTAlam
    intro τ
    rw [hU τ, hUAlam]

/-- The genuinely mixed configuration: inclusion-minimal detected sets of both
possible cardinalities occur. -/
def HasMixedMinimalRanks (α : Equiv.Perm (Fin 10) → F) : Prop :=
  ∃ A B : Finset (Fin 10), MinimalDetected α A ∧ A.card = 4 ∧
    MinimalDetected α B ∧ B.card = 5

/-- Canonical depth-four assembly with the new hypothesis confined to the
 genuinely mixed case.  The all-minimal-four and no-minimal-four extremes use
 their existing unconditional proofs. -/
theorem depthFourPartitionProperty_five_of_mixedShortConnected
    (hconn : ∀ α : Equiv.Perm (Fin 10) → F,
      HasMixedMinimalRanks α → ShortConnected α) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  intro α β hP hK
  by_cases hno : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card ≠ 4
  · exact exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
      hP hK hno
  by_cases hall : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card = 4
  · exact exists_smul_of_partitionProp_of_all_minimalDetected_card_four hP hall
  push Not at hno hall
  obtain ⟨A, hAmin, hAcard⟩ := hno
  obtain ⟨B, hBmin, hBne⟩ := hall
  obtain ⟨hBlower, hBupper⟩ := card_bounds_of_lowMarginKernel_four hK hBmin
  have hBcard : B.card = 5 := by
    exact by omega
  have hmixed : HasMixedMinimalRanks α :=
    ⟨A, B, hAmin, hAcard, hBmin, hBcard⟩
  exact exists_smul_of_lowMarginKernel_four_of_shortConnected hP hK
    (hconn α hmixed)

end Zpd.PaperM2.MixedRankExact
