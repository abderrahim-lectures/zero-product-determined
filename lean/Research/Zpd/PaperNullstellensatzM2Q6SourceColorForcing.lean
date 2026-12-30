import Research.Zpd.PaperNullstellensatzM2Q6OtherColorEvaluation

/-!
# P154: global source data determines a second non-root color at `q = 6`

The canonical residual formula retains the geometric `V`- and `R`-subsums.
This module adds the matching three-color decomposition of the *source*
double-coset coefficient. If the root-color source subsum is zero, the full
source coefficient is nonzero, and the full `lamT`-residual vanishes, then both
non-root source subsums are nonzero. Consequently there are actual surviving
source summands of both colors. Given a `V`-geometric index, a different index
with `R`-geometry can therefore be selected, without claiming noncancellation
of any individual residual terms.

The selected `R`-summand also inherits the canonical source-zero-safe
pure-`lamR` versus mixed-`lamT/lamV` support dichotomy. The root-subsum-zero
and full-source-nonzero premises are explicit throughout.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6SourceColorForcing

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6AggregateColor
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6TransportedUniqueColor
open Zpd.PaperM2.Q6TransportedColorCancellation
open Zpd.PaperM2.Q6RootFreeColorSubsums
open Zpd.PaperM2.Q6OtherColorEvaluation

universe u
variable {F : Type u} [Field F]

/-- Exact pointwise source-color decomposition on an allowed transported
block. At most one indicator is nonzero by cardinality; if no minimal color
is contained, the source block sum itself is zero. -/
theorem source_coeff_eq_three_colorIndicators_qSix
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
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (σ w : Equiv.Perm (Fin 12)) :
    ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w =
      (if T ⊆ U.image (w * σ⁻¹) then
        ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w else 0) +
      (if V ⊆ U.image (w * σ⁻¹) then
        ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w else 0) +
      (if (T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹) then
        ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w else 0) := by
  let W : Finset (Fin 12) := U.image (w * σ⁻¹)
  have hWcard : W.card < 8 := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
    exact hU
  have hlocal := partSum_tripartite_color_or_zero hP hTmin hVmin hRmin
    hT hV hR hunique hWcard w
  simp_rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
  change partSum α W w =
    (if T ⊆ W then partSum α W w else 0) +
      (if V ⊆ W then partSum α W w else 0) +
      (if (T ∪ V)ᶜ ⊆ W then partSum α W w else 0)
  rcases hlocal with hcolorT | hcolorV | hcolorR | ⟨hnone, hαzero, _hβzero⟩
  · have hVnot : ¬ V ⊆ W := by
      intro hVW
      exact not_two_four_subsets_of_card_lt_eight hTcard hVcard hTV hWcard
        ⟨hcolorT.1, hVW⟩
    have hRnot : ¬ (T ∪ V)ᶜ ⊆ W := by
      intro hRW
      exact not_two_four_subsets_of_card_lt_eight hTcard hRcard hTR hWcard
        ⟨hcolorT.1, hRW⟩
    rw [ite_eq_left hcolorT.1, ite_eq_right hVnot, ite_eq_right hRnot,
      add_zero, add_zero]
  · have hTnot : ¬ T ⊆ W := by
      intro hTW
      exact not_two_four_subsets_of_card_lt_eight hTcard hVcard hTV hWcard
        ⟨hTW, hcolorV.1⟩
    have hRnot : ¬ (T ∪ V)ᶜ ⊆ W := by
      intro hRW
      exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
        ⟨hcolorV.1, hRW⟩
    rw [ite_eq_right hTnot, ite_eq_left hcolorV.1, ite_eq_right hRnot,
      zero_add, add_zero]
  · have hTnot : ¬ T ⊆ W := by
      intro hTW
      exact not_two_four_subsets_of_card_lt_eight hTcard hRcard hTR hWcard
        ⟨hTW, hcolorR.1⟩
    have hVnot : ¬ V ⊆ W := by
      intro hVW
      exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
        ⟨hVW, hcolorR.1⟩
    rw [ite_eq_right hTnot, ite_eq_right hVnot, ite_eq_left hcolorR.1,
      zero_add, zero_add]
  · have hTnot : ¬ T ⊆ W := fun h => hnone (Or.inl h)
    have hVnot : ¬ V ⊆ W := fun h => hnone (Or.inr (Or.inl h))
    have hRnot : ¬ (T ∪ V)ᶜ ⊆ W := fun h => hnone (Or.inr (Or.inr h))
    rw [hαzero, ite_eq_right hTnot, ite_eq_right hVnot, ite_eq_right hRnot,
      add_zero, add_zero]

/-- The full source double-coset coefficient is the sum of the three literal
geometric color subsums. This is the source counterpart of the canonical
residual formula; no arbitrary reassignment of zero terms is involved. -/
theorem source_doubleCoset_eq_three_geometricColorSubsums_qSix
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
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12)) :
    (((toPermAlgebra α) * blockSymmetrizer F U σ) *
        blockSymmetrizer F B τ).coeff ρ =
      transportedColorSubsum α T U B σ τ ρ +
        transportedColorSubsum α V U B σ τ ρ +
        transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ := by
  rw [Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element]
  unfold transportedColorSubsum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _hη
  exact source_coeff_eq_three_colorIndicators_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU σ (ρ * (η : Equiv.Perm (Fin 12))⁻¹)

/-- A nonzero geometric source subsum has an actual nonzero summand whose
transported block contains the selecting color set. -/
theorem exists_source_term_of_transportedColorSubsum_ne_zero {m : ℕ}
    {α : Equiv.Perm (Fin m) → F} (S U B : Finset (Fin m))
    (σ τ ρ : Equiv.Perm (Fin m))
    (hne : transportedColorSubsum α S U B σ τ ρ ≠ 0) :
    ∃ η : blockSubgroup B τ,
      S ⊆ U.image ((ρ * (η : Equiv.Perm (Fin m))⁻¹) * σ⁻¹) ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (η : Equiv.Perm (Fin m))⁻¹) ≠ 0 := by
  unfold transportedColorSubsum at hne
  by_contra hno
  push Not at hno
  apply hne
  apply Finset.sum_eq_zero
  intro η _hη
  by_cases hS : S ⊆ U.image ((ρ * (η : Equiv.Perm (Fin m))⁻¹) * σ⁻¹)
  · rw [ite_eq_left hS]
    exact hno η hS
  · exact ite_eq_right hS

/-- **Global color forcing.** With zero geometric root subsum, nonzero full
source and zero full residual force both non-root source subsums to be
nonzero. This is an aggregate coefficient statement, not a claim that an
individual term is uncancellable. -/
theorem nonroot_colorSubsums_ne_zero_of_source_ne_zero_residual_eq_zero_of_rootSubsum_eq_zero_qSix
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
    (hTzero : transportedColorSubsum α T U B σ τ ρ = 0)
    (hsource : (((toPermAlgebra α) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ ≠ 0)
    (hzero : (((toPermAlgebra (residual α β lamT)) *
      blockSymmetrizer F U σ) * blockSymmetrizer F B τ).coeff ρ = 0) :
    transportedColorSubsum α V U B σ τ ρ ≠ 0 ∧
      transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ ≠ 0 := by
  have hdecomp := source_doubleCoset_eq_three_geometricColorSubsums_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ
  have hrel := colorSubsum_relation_of_residual_doubleCoset_eq_zero_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
    hT hV hR hunique hU B σ τ ρ hzero
  have hnonroot : transportedColorSubsum α V U B σ τ ρ +
      transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ ≠ 0 := by
    intro hsumzero
    apply hsource
    rw [hdecomp, hTzero, zero_add]
    exact hsumzero
  have hVne : transportedColorSubsum α V U B σ τ ρ ≠ 0 := by
    intro hVzero
    rw [hVzero, mul_zero, zero_add] at hrel
    have hRzero : transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hRneT)
    apply hnonroot
    rw [hVzero, hRzero, add_zero]
  have hRne : transportedColorSubsum α (T ∪ V)ᶜ U B σ τ ρ ≠ 0 := by
    intro hRzero
    rw [hRzero, mul_zero, add_zero] at hrel
    have hVzero : transportedColorSubsum α V U B σ τ ρ = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hne.symm)
    apply hnonroot
    rw [hVzero, hRzero, zero_add]
  exact ⟨hVne, hRne⟩

/-- Actual surviving summands of both non-root colors, extracted from the
forced nonzero geometric subsums. -/
theorem exists_v_and_r_source_terms_of_source_ne_zero_residual_eq_zero_of_rootSubsum_eq_zero_qSix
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
    (hTzero : transportedColorSubsum α T U B σ τ ρ = 0)
    (hsource : (((toPermAlgebra α) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ ≠ 0)
    (hzero : (((toPermAlgebra (residual α β lamT)) *
      blockSymmetrizer F U σ) * blockSymmetrizer F B τ).coeff ρ = 0) :
    ∃ ηV ηR : blockSubgroup B τ,
      V ⊆ U.image ((ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) ≠ 0 ∧
      (T ∪ V)ᶜ ⊆ U.image ((ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) ≠ 0 := by
  obtain ⟨hVne, hRne⟩ :=
    nonroot_colorSubsums_ne_zero_of_source_ne_zero_residual_eq_zero_of_rootSubsum_eq_zero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
      hT hV hR hne hRneT hunique hU B σ τ ρ hTzero hsource hzero
  obtain ⟨ηV, hVsub, hηV⟩ := exists_source_term_of_transportedColorSubsum_ne_zero
    V U B σ τ ρ hVne
  obtain ⟨ηR, hRsub, hηR⟩ := exists_source_term_of_transportedColorSubsum_ne_zero
    (T ∪ V)ᶜ U B σ τ ρ hRne
  exact ⟨ηV, ηR, hVsub, hηV, hRsub, hηR⟩

/-- **Second-summand color determination.** Starting from any `V`-geometric
subgroup index, the global root-zero/source-nonzero/residual-zero hypotheses
select a *different* index whose transported block contains `R` and whose
source coefficient is nonzero. Its supported words are either `lamR`-pure
or contain both other colors `lamT` and `lamV`; no ratio or nonvanishing is
assumed at the evaluation word. -/
theorem exists_different_rGeometry_source_term_with_colorSupport_of_vGeometry_qSix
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
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (η : blockSubgroup B τ)
    (hVsub : V ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
    (hTzero : transportedColorSubsum α T U B σ τ ρ = 0)
    (hsource : (((toPermAlgebra α) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ ≠ 0)
    (hzero : (((toPermAlgebra (residual α β lamT)) *
      blockSymmetrizer F U σ) * blockSymmetrizer F B τ).coeff ρ = 0) :
    ∃ κ : blockSubgroup B τ, κ ≠ η ∧
      (T ∪ V)ᶜ ⊆ U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 ∧
      (((∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧ α ξ ≠ 0 ∧ β ξ = lamR * α ξ) ∧
        (∀ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ → α ξ ≠ 0 → β ξ = lamR * α ξ) ∧
        blockColorSubsum α β (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamT = 0 ∧
        blockColorSubsum α β (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamV = 0 ∧
        blockColorSubsum α β (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamR ≠ 0) ∨
        (blockColorSubsum α β (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamR = 0 ∧
        (∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧ α ξ ≠ 0 ∧ β ξ = lamT * α ξ) ∧
        (∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧ α ξ ≠ 0 ∧ β ξ = lamV * α ξ) ∧
        blockColorSubsum α β (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamT ≠ 0 ∧
        blockColorSubsum α β (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamV ≠ 0 ∧
        partSum (residual α β lamT)
          (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
        (lamV - lamT) * blockColorSubsum α β
          (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamV)) := by
  obtain ⟨_ηV, κ, _hVκ, _hsourceV, hRsub, hsourceR⟩ :=
    exists_v_and_r_source_terms_of_source_ne_zero_residual_eq_zero_of_rootSubsum_eq_zero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hTV hTR hVR
      hT hV hR hne hRneT hunique hU B σ τ ρ hTzero hsource hzero
  have hκne : κ ≠ η := by
    intro heq
    have hVsame : V ⊆ U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) := by
      rw [heq]
      exact hVsub
    have hWcard : (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)).card < 8 := by
      rw [Finset.card_image_of_injective _
        ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹).injective]
      exact hU
    exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
      ⟨hVsame, hRsub⟩
  have hWcard : (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _
      ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹).injective]
    exact hU
  have hpart : partSum α (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 := by
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    exact hsourceR
  rcases rBlock_colorDichotomy_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hTV hTR hVR hT hV hR hne hRneT hRneV
    hunique hWcard hRsub hpart with hpure | hmixed
  · obtain ⟨hRsupport, hallR, hCTzero, hCVzero, hCRne, _hsum⟩ := hpure
    exact ⟨κ, hκne, hRsub, hsourceR,
      Or.inl ⟨hRsupport, hallR, hCTzero, hCVzero, hCRne⟩⟩
  · obtain ⟨hCRzero, hTsupport, hVsupport, hCTne, hCVne, _hsum, hres⟩ := hmixed
    exact ⟨κ, hκne, hRsub, hsourceR,
      Or.inr ⟨hCRzero, hTsupport, hVsupport, hCTne, hCVne, hres⟩⟩

end Zpd.PaperM2.Q6SourceColorForcing
