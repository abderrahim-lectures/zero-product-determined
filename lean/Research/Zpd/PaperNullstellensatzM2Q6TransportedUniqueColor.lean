import Research.Zpd.PaperNullstellensatzM2Q6AggregateColor
import Research.Zpd.PaperNullstellensatzM2Q6TwinResidualIsolation

/-!
# Pointwise residual colors on transported `q = 6` blocks

The aggregate double-coset theorem assigns one of three colors to every
transported summand, but its disjunction does not say that the colors are
exclusive. This module adds the missing elementary geometry: an allowed
block has fewer than eight labels, so it cannot contain two disjoint
four-label color sets.

We also sharpen residual detection to a pointwise coefficient statement. On
an allowed block, the residual at `lamT` is nonzero at a word exactly when
the source is nonzero at that same word and the block contains one of the
other two color sets. The transported version is obtained directly from the
canonical right-symmetrizer formula. No cancellation between the two
remaining colors is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedUniqueColor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.Q6AggregateColor
open Zpd.PaperM2.Q6ResidualDetection
open Zpd.PaperM2.Q6TransportedCertificate

universe u
variable {F : Type u} [Field F]

/-- Two disjoint four-subsets cannot both lie in a `q = 6` allowed block:
their union already has eight labels, while the block has fewer than eight. -/
theorem not_two_four_subsets_of_card_lt_eight
    {T V W : Finset (Fin 12)}
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hTV : Disjoint T V) (hWcard : W.card < 8) :
    ¬ (T ⊆ W ∧ V ⊆ W) := by
  rintro ⟨hTW, hVW⟩
  have hunionW : T ∪ V ⊆ W := Finset.union_subset hTW hVW
  have hcardUnion : (T ∪ V).card = 8 := by
    rw [Finset.card_union_of_disjoint hTV, hTcard, hVcard]
  have hcardLe : 8 ≤ W.card := by
    rw [← hcardUnion]
    exact Finset.card_le_card hunionW
  have hfalse : 8 < 8 := lt_of_le_of_lt hcardLe hWcard
  exact (Nat.lt_irrefl 8) hfalse

/-- **Pointwise residual-color equivalence.** Unlike existential residual
detection, this statement fixes one word on both sides. The forward source
nonvanishing follows from the local partition equation. Conversely, a block
containing `V` or `R` inherits that block's scalar, so the scalar gap and the
source nonvanishing make the residual nonzero. -/
theorem residual_partSum_ne_zero_iff_source_and_otherColor_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hVcard : V.card = 4) (hRcard : (T ∪ V)ᶜ.card = 4)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {W : Finset (Fin 12)} (hWcard : W.card < 8)
    (σ : Equiv.Perm (Fin 12)) :
    partSum (residual α β lamT) W σ ≠ 0 ↔
      partSum α W σ ≠ 0 ∧ (V ⊆ W ∨ (T ∪ V)ᶜ ⊆ W) := by
  constructor
  · intro hres
    obtain ⟨lamW, hW⟩ := hP W hWcard
    have hsource : partSum α W σ ≠ 0 := by
      intro hzero
      apply hres
      rw [partSum_residual, hW σ, hzero, mul_zero, mul_zero, sub_zero]
    have hdet : Detected (residual α β lamT) W := ⟨σ, hres⟩
    have hcontains := (detected_residual_iff_of_tripartite_qSix
      hP hTmin hVmin hRmin hVcard hRcard hT hV hR hne hRneT hunique W).mp hdet
    exact ⟨hsource, hcontains⟩
  · rintro ⟨hsource, hVW | hRW⟩
    · obtain ⟨lamW, hW⟩ := hP W hWcard
      obtain ⟨τ, hτ⟩ := hVmin.1
      have hlam : lamV = lamW := lam_eq_of_subset hVW hV hW τ hτ
      have hβ : partSum β W σ = lamV * partSum α W σ := by
        rw [hW σ, ← hlam]
      rw [partSum_residual, hβ, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hne.symm) hsource
    · obtain ⟨lamW, hW⟩ := hP W hWcard
      obtain ⟨τ, hτ⟩ := hRmin.1
      have hlam : lamR = lamW := lam_eq_of_subset hRW hR hW τ hτ
      have hβ : partSum β W σ = lamR * partSum α W σ := by
        rw [hW σ, ← hlam]
      rw [partSum_residual, hβ, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hRneT) hsource

/-- The pointwise residual-color equivalence evaluated by a transported right
block symmetrizer. The transported set is exactly the one in the canonical
formula for the coefficient at `w`; no return or joint-zero certificate is
assumed. -/
theorem residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_otherColor_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hVcard : V.card = 4) (hRcard : (T ∪ V)ᶜ.card = 4)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (σ w : Equiv.Perm (Fin 12)) :
    ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff w ≠ 0 ↔
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w ≠ 0 ∧
        (V ⊆ U.image (w * σ⁻¹) ∨ (T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹)) := by
  have hWcard : (U.image (w * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
    exact hU
  have h := residual_partSum_ne_zero_iff_source_and_otherColor_qSix
    hP hTmin hVmin hRmin hVcard hRcard hT hV hR hne hRneT hunique hWcard w
  rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image (residual α β lamT) U σ w,
    ← coeff_mul_blockSymmetrizer_at_eq_partSum_image α U σ w] at h
  exact h

/-- **Exclusive transported residual normal form.** A nonzero transported
residual coefficient has a nonzero source coefficient at the same word.
Moreover exactly one of `V` and `R` is contained in the transported block,
and the removed color `T` is absent. This leaves only the two-color
cancellation problem; it does not claim that either remaining sum is
nonzero. -/
theorem residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_uniqueOtherColor_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (σ w : Equiv.Perm (Fin 12)) :
    ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff w ≠ 0 ↔
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w ≠ 0 ∧
        ((V ⊆ U.image (w * σ⁻¹) ∧ ¬ ((T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹)) ∧
            ¬ (T ⊆ U.image (w * σ⁻¹))) ∨
          ((T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹) ∧ ¬ (V ⊆ U.image (w * σ⁻¹)) ∧
            ¬ (T ⊆ U.image (w * σ⁻¹)))) := by
  let W : Finset (Fin 12) := U.image (w * σ⁻¹)
  have hWcard : W.card < 8 := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
    exact hU
  have hbase := residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_otherColor_qSix
    hP hTmin hVmin hRmin hVcard hRcard hT hV hR hne hRneT hunique hU σ w
  change ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff w ≠ 0 ↔
    ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w ≠ 0 ∧
      (V ⊆ W ∨ (T ∪ V)ᶜ ⊆ W) at hbase
  rw [hbase]
  apply and_congr Iff.rfl
  constructor
  · rintro (hVW | hRW)
    · left
      have hRnot : ¬ ((T ∪ V)ᶜ ⊆ W) := by
        intro hRW
        exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard ⟨hVW, hRW⟩
      have hTnot : ¬ (T ⊆ W) := by
        intro hTW
        exact not_two_four_subsets_of_card_lt_eight hTcard hVcard hTV hWcard ⟨hTW, hVW⟩
      exact ⟨hVW, hRnot, hTnot⟩
    · right
      have hVnot : ¬ (V ⊆ W) := by
        intro hVW
        exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard ⟨hVW, hRW⟩
      have hTnot : ¬ (T ⊆ W) := by
        intro hTW
        exact not_two_four_subsets_of_card_lt_eight hTcard hRcard hTR hWcard ⟨hTW, hRW⟩
      exact ⟨hRW, hVnot, hTnot⟩
  · rintro (⟨hVW, _hRnot, _hTnot⟩ | ⟨hRW, _hVnot, _hTnot⟩)
    · exact Or.inl hVW
    · exact Or.inr hRW


/-- A nonzero residual double-coset coefficient has an actual surviving
summand. That summand has nonzero source coefficient and exactly one of the
two remaining colors, with the removed color absent. This is an existential
consequence of the full sum, not a claim that all terms return or that the
surviving terms cannot cancel with one another. -/
theorem exists_source_uniqueOtherColor_term_of_residual_doubleCoset_ne_zero_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hnonzero : (((toPermAlgebra (residual α β lamT)) *
      blockSymmetrizer F U σ) * blockSymmetrizer F B τ).coeff ρ ≠ 0) :
    ∃ η : blockSubgroup B τ,
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
          (ρ * (η : Equiv.Perm (Fin 12))⁻¹) ≠ 0 ∧
        ((V ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
            ¬ ((T ∪ V)ᶜ ⊆ U.image
              ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)) ∧
            ¬ (T ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))) ∨
          ((T ∪ V)ᶜ ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
            ¬ (V ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)) ∧
            ¬ (T ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)))) := by
  have hterm : ∃ η : blockSubgroup B τ,
      ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff
        (ρ * (η : Equiv.Perm (Fin 12))⁻¹) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hnonzero
    rw [Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element]
    exact Finset.sum_eq_zero (fun η _hη => hnone η)
  obtain ⟨η, hη⟩ := hterm
  have hnormal :=
    (residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_uniqueOtherColor_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
      hT hV hR hne hRneT hunique hU σ (ρ * (η : Equiv.Perm (Fin 12))⁻¹)).mp hη
  exact ⟨η, hnormal⟩

/-- **Global q=6 form with no tripartite-existence premise.** Under only the
canonical partition property and uniform minimal-four hypothesis, either the
pair is proportional or the non-proportional branch carries the exclusive
pointwise residual normal form for every allowed transported block. -/
theorem exists_smul_or_residualUniqueColor_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4) :
    (∃ lam : F, β = lam • α) ∨
      ∃ (T V : Finset (Fin 12)) (lamT lamV lamR : F),
        MinimalDetected α T ∧ MinimalDetected α V ∧
        MinimalDetected α (T ∪ V)ᶜ ∧
        T.card = 4 ∧ V.card = 4 ∧ (T ∪ V)ᶜ.card = 4 ∧
        Disjoint T V ∧ Disjoint T (T ∪ V)ᶜ ∧ Disjoint V (T ∪ V)ᶜ ∧
        (∀ σ, partSum β T σ = lamT * partSum α T σ) ∧
        (∀ σ, partSum β V σ = lamV * partSum α V σ) ∧
        (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
        lamT ≠ lamV ∧ lamR ≠ lamT ∧ lamR ≠ lamV ∧
        (∀ E : Finset (Fin 12), MinimalDetected α E →
          E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) ∧
        ∀ (U : Finset (Fin 12)), U.card < 8 →
          ∀ (σ w : Equiv.Perm (Fin 12)),
            ((toPermAlgebra (residual α β lamT)) *
              blockSymmetrizer F U σ).coeff w ≠ 0 ↔
            ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w ≠ 0 ∧
              ((V ⊆ U.image (w * σ⁻¹) ∧
                  ¬ ((T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹)) ∧
                  ¬ (T ⊆ U.image (w * σ⁻¹))) ∨
                ((T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹) ∧
                  ¬ (V ⊆ U.image (w * σ⁻¹)) ∧
                  ¬ (T ⊆ U.image (w * σ⁻¹)))) := by
  rcases Zpd.PaperM2.Q6EqualityGeometry.exists_smul_or_unique_tripartite_qSix
    hP honly with hsmul | htri
  · exact Or.inl hsmul
  · obtain ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hTV, hTR, hVR,
      hT, hV, hR, hne, hRneT, hRneV, hunique⟩ := htri
    right
    refine ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hTV, hTR, hVR,
      hT, hV, hR, hne, hRneT, hRneV, hunique, ?_⟩
    intro U hU σ w
    exact residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_uniqueOtherColor_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
      hT hV hR hne hRneT hunique hU σ w

end Zpd.PaperM2.Q6TransportedUniqueColor
