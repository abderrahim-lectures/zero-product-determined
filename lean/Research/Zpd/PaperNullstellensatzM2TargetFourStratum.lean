import Research.Zpd.PaperNullstellensatzM2TargetFourCoefficientSeparator

/-!
# The whole minimal four-stratum in the presence of two scalar classes

If two inclusion-minimal detected four-sets carry different partition scalars,
then no inclusion-minimal detected four-set has a detected four-set in its
complement. Consequently every such set has a minimal detected five-set in
its complement, and the whole minimal detected four-family is intersecting.
This strengthens the complement geometry previously exported only for the two
distinguished sets in the normalized target-four configuration.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourStratum

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar

universe u
variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- Two different scalar classes on minimal detected four-sets exclude a
detected four-set in the complement of every minimal detected four-set. -/
theorem not_detected_card_four_subset_compl_of_two_scalar_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {Z N E : Finset (Fin 10)} {lamZ lamN : F}
    (hZmin : MinimalDetected α Z) (hZcard : Z.card = 4)
    (hNmin : MinimalDetected α N) (hNcard : N.card = 4)
    (hZ : ∀ σ, partSum β Z σ = lamZ * partSum α Z σ)
    (hN : ∀ σ, partSum β N σ = lamN * partSum α N σ)
    (hne : lamZ ≠ lamN)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (D : Finset (Fin 10)) (hDE : D ⊆ Eᶜ) (hDcard : D.card = 4) :
    ¬ Detected α D := by
  intro hDdet
  have hEallowed : E.card < 7 := by
    rw [hEcard]
    exact of_decide_eq_true rfl
  have hDallowed : D.card < 7 := by
    rw [hDcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamE, hE⟩ := hP E hEallowed
  obtain ⟨lamD, hD⟩ := hP D hDallowed
  have hDmin : MinimalDetected α D :=
    Zpd.PaperM2.ComplementScalar.minimalDetected_of_card_eq_of_lowMarginKernel
      hK hDcard hDdet
  have hdisj : Disjoint E D := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxD
    exact (Finset.mem_compl.mp (hDE hxD)) hxE
  have hlamED : lamE = lamD :=
    scalar_eq_of_disjoint_minimal_four hP hEmin hDdet hEcard hdisj hE hD
  have hDscalar : ∀ σ, partSum β D σ = lamE * partSum α D σ := by
    intro σ
    rw [hD σ, ← hlamED]
  by_cases hEZ : lamE = lamZ
  · have hneN : lamN ≠ lamE := by
      rw [hEZ]
      exact Ne.symm hne
    exact Zpd.PaperM2.NonzeroFourElimination.not_exists_different_scalar_four_of_complement_four
      hP hK hEmin hDmin hNmin hEcard hDcard hNcard hDE hE hDscalar hN hneN
  · exact Zpd.PaperM2.NonzeroFourElimination.not_exists_different_scalar_four_of_complement_four
      hP hK hEmin hDmin hZmin hEcard hDcard hZcard hDE hE hDscalar hZ (Ne.symm hEZ)

/-- Under the same two-class hypothesis, every minimal detected four-set has
an inclusion-minimal detected five-set in its complement. -/
theorem exists_minimalDetected_card_five_subset_compl_of_two_scalar_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {Z N E : Finset (Fin 10)} {lamZ lamN : F}
    (hZmin : MinimalDetected α Z) (hZcard : Z.card = 4)
    (hNmin : MinimalDetected α N) (hNcard : N.card = 4)
    (hZ : ∀ σ, partSum β Z σ = lamZ * partSum α Z σ)
    (hN : ∀ σ, partSum β N σ = lamN * partSum α N σ)
    (hne : lamZ ≠ lamN)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4) :
    ∃ D : Finset (Fin 10), D ⊆ Eᶜ ∧ MinimalDetected α D ∧ D.card = 5 := by
  have hcomp : Detected α Eᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hEmin
  obtain ⟨D, hDE, hDmin⟩ := exists_minimalDetected_subset hcomp
  obtain ⟨hlo, hhi⟩ := card_bounds_of_lowMarginKernel_four hK hDmin
  have hDcards : D.card = 4 ∨ D.card = 5 := by
    interval_cases h : D.card
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnotFour : D.card ≠ 4 := by
    intro hfour
    exact not_detected_card_four_subset_compl_of_two_scalar_four
      hP hK hZmin hZcard hNmin hNcard hZ hN hne hEmin hEcard D hDE hfour hDmin.1
  have hDfive : D.card = 5 := by
    exact hDcards.resolve_left hnotFour
  exact ⟨D, hDE, hDmin, hDfive⟩

/-- The full minimal detected four-family is intersecting whenever two of its
members carry different scalars. -/
theorem not_disjoint_of_two_scalar_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {Z N E G : Finset (Fin 10)} {lamZ lamN : F}
    (hZmin : MinimalDetected α Z) (hZcard : Z.card = 4)
    (hNmin : MinimalDetected α N) (hNcard : N.card = 4)
    (hZ : ∀ σ, partSum β Z σ = lamZ * partSum α Z σ)
    (hN : ∀ σ, partSum β N σ = lamN * partSum α N σ)
    (hne : lamZ ≠ lamN)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4) :
    ¬ Disjoint E G := by
  intro hdisj
  have hGE : G ⊆ Eᶜ := by
    intro x hxG
    exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hxG)
  exact not_detected_card_four_subset_compl_of_two_scalar_four
    hP hK hZmin hZcard hNmin hNcard hZ hN hne hEmin hEcard G hGE hGcard hGmin.1

/-- Cardinality form of global intersection of the minimal four-stratum. -/
theorem card_inter_pos_of_two_scalar_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {Z N E G : Finset (Fin 10)} {lamZ lamN : F}
    (hZmin : MinimalDetected α Z) (hZcard : Z.card = 4)
    (hNmin : MinimalDetected α N) (hNcard : N.card = 4)
    (hZ : ∀ σ, partSum β Z σ = lamZ * partSum α Z σ)
    (hN : ∀ σ, partSum β N σ = lamN * partSum α N σ)
    (hne : lamZ ≠ lamN)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4) :
    0 < (E ∩ G).card := by
  apply Finset.card_pos.mpr
  by_contra hempty
  have hdisj : Disjoint E G := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp hempty)
  exact not_disjoint_of_two_scalar_four
    hP hK hZmin hZcard hNmin hNcard hZ hN hne hEmin hEcard hGmin hGcard hdisj

/-- Specialization to the normalized target-minimal four-set: every
source-minimal four-set, not only the distinguished zero and nonzero sets,
has a minimal detected five-set in its complement. -/
theorem exists_minimalDetected_card_five_subset_compl_of_target_minimalDetected_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4) :
    ∃ D : Finset (Fin 10), D ⊆ Eᶜ ∧ MinimalDetected α D ∧ D.card = 5 := by
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨lamC, hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  exact exists_minimalDetected_card_five_subset_compl_of_two_scalar_four
    hP hK hAmin hAcard hCmin hCcard hA hC (Ne.symm hlamC) hEmin hEcard

/-- In the normalized target-minimal four-set case, no two source-minimal
four-sets are disjoint. -/
theorem not_disjoint_of_target_minimalDetected_four
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E G : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4) :
    ¬ Disjoint E G := by
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨lamC, hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  exact not_disjoint_of_two_scalar_four
    hP hK hAmin hAcard hCmin hCcard hA hC (Ne.symm hlamC)
    hEmin hEcard hGmin hGcard

end Zpd.PaperM2.TargetFourStratum

namespace Zpd.PaperM2.TargetFourStratum

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar

attribute [-instance] Classical.propDecidable

/-- Canonical zero/nonzero four-sets and one self-dual pair of five-blocks. -/
def canonicalA : Finset (Fin 10) := {0, 1, 2, 3}
def canonicalC : Finset (Fin 10) := {0, 4, 5, 6}
def canonicalB : Finset (Fin 10) := {4, 5, 7, 8, 9}
def canonicalD : Finset (Fin 10) := {1, 2, 7, 8, 9}

/-- Set equations forced on a four-set carrying a scalar different from both
zero and the distinguished nonzero scalar. -/
def ThirdClassCandidate (E : Finset (Fin 10)) : Prop :=
  E.card = 4 ∧ (canonicalA ∩ E).card = 1 ∧ (canonicalC ∩ E).card = 1 ∧
    (E ∩ canonicalB).card = 2 ∧ (E ∩ canonicalD).card = 2

instance decidableThirdClassCandidate (E : Finset (Fin 10)) :
    Decidable (ThirdClassCandidate E) := by
  unfold ThirdClassCandidate
  infer_instance

/-- The finite set of all candidates, computed by filtering the 1024 label
subsets rather than enumerating pairs of arbitrary label subsets. -/
def thirdClassCandidates : Finset (Finset (Fin 10)) :=
  Finset.univ.filter (fun E => ThirdClassCandidate E)

set_option maxRecDepth 100000

/-- The explicit candidate list is kernel-checked. -/
theorem thirdClassCandidates_eq : thirdClassCandidates =
    {{3, 6, 7, 8}, {3, 6, 7, 9}, {3, 6, 8, 9}} := of_decide_eq_true rfl

/-- Exact finite certificate: any two distinct candidates meet in three
labels. Only the three filtered candidates are quantified over. -/
theorem card_inter_eq_three_of_thirdClassCandidate
    (E G : Finset (Fin 10))
    (hE : ThirdClassCandidate E) (hG : ThirdClassCandidate G)
    (hne : E ≠ G) : (E ∩ G).card = 3 := by
  have hcomputed : ∀ E ∈ thirdClassCandidates, ∀ G ∈ thirdClassCandidates,
      E ≠ G → (E ∩ G).card = 3 := of_decide_eq_true rfl
  have hEmem : E ∈ thirdClassCandidates := by
    unfold thirdClassCandidates
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ E, hE⟩
  have hGmem : G ∈ thirdClassCandidates := by
    unfold thirdClassCandidates
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
  exact hcomputed E hEmem G hGmem hne

attribute [instance] Classical.propDecidable

variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- In the canonical self-dual configuration, there is at most one scalar
class beyond the zero class and the distinguished nonzero class. The four
intersection equations are derived from `PartitionProp`, not assumed as an
existence premise. -/
theorem scalar_eq_of_canonical_thirdClass
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {E G : Finset (Fin 10)} {lamC lamE lamG : F}
    (hAmin : MinimalDetected α canonicalA)
    (hBmin : MinimalDetected α canonicalB)
    (hCmin : MinimalDetected α canonicalC)
    (hDmin : MinimalDetected α canonicalD)
    (hA : ∀ σ, partSum β canonicalA σ = 0 * partSum α canonicalA σ)
    (hB : ∀ σ, partSum β canonicalB σ = 0 * partSum α canonicalB σ)
    (hC : ∀ σ, partSum β canonicalC σ = lamC * partSum α canonicalC σ)
    (hD : ∀ σ, partSum β canonicalD σ = lamC * partSum α canonicalD σ)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hG : ∀ σ, partSum β G σ = lamG * partSum α G σ)
    (hE0 : lamE ≠ 0) (hEC : lamE ≠ lamC)
    (hG0 : lamG ≠ 0) (hGC : lamG ≠ lamC) :
    lamE = lamG := by
  have hAcard : canonicalA.card = 4 := of_decide_eq_true rfl
  have hBcard : canonicalB.card = 5 := of_decide_eq_true rfl
  have hCcard : canonicalC.card = 4 := of_decide_eq_true rfl
  have hDcard : canonicalD.card = 5 := of_decide_eq_true rfl
  have hAE : (canonicalA ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hEmin hnear hA hE
    exact hE0 heq.symm
  have hCE : (canonicalC ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hEmin hnear hC hE
    exact hEC heq.symm
  have hEB : (E ∩ canonicalB).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hBmin
      hEcard hBcard hne hE hB
    exact hE0 heq
  have hED : (E ∩ canonicalD).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hDmin
      hEcard hDcard hne hE hD
    exact hEC heq
  have hAG : (canonicalA ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hGmin hnear hA hG
    exact hG0 heq.symm
  have hCG : (canonicalC ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hGmin hnear hC hG
    exact hGC heq.symm
  have hGB : (G ∩ canonicalB).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hGmin hBmin
      hGcard hBcard hne hG hB
    exact hG0 heq
  have hGD : (G ∩ canonicalD).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hGmin hDmin
      hGcard hDcard hne hG hD
    exact hGC heq
  have hcandE : ThirdClassCandidate E := ⟨hEcard, hAE, hCE, hEB, hED⟩
  have hcandG : ThirdClassCandidate G := ⟨hGcard, hAG, hCG, hGB, hGD⟩
  by_contra hscalar
  have hEGone : (E ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hEcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hEmin hGmin hnear hE hG
    exact hscalar heq
  have hne : E ≠ G := by
    intro heq
    subst G
    rw [Finset.inter_self, hEcard] at hEGone
    exact (of_decide_eq_true rfl : (4 : ℕ) ≠ 1) hEGone
  have hEGthree := card_inter_eq_three_of_thirdClassCandidate E G hcandE hcandG hne
  have h13 : (1 : ℕ) = 3 := hEGone.symm.trans hEGthree
  exact (of_decide_eq_true rfl : (1 : ℕ) ≠ 3) h13

end Zpd.PaperM2.TargetFourStratum
