import Research.Zpd.PaperNullstellensatzM2Q6SourceZeroEvaluationTransport

/-!
# Two-summand source-zero evaluation transport at `q = 6`

P155 transports the source-zero away-from-anchor alternative to a selected
`R`-geometric summand.  This module proves the corresponding theorem on a
`V`-geometric summand and then uses P154's global source-color selector to
retain both summands simultaneously.  Their subgroup indices are distinct,
both source coefficients are nonzero, and each anchor has its own transport
alternative when its source coefficient vanishes.

The conclusion is summandwise.  It does not assert noncancellation of the sum
of the two residual contributions, scalar synchronization, or the corrected
source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6SourceZeroEvaluationTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6TransportedUniqueColor
open Zpd.PaperM2.Q6RootFreeColorSubsums
open Zpd.PaperM2.Q6TransportedColorCancellation
open Zpd.PaperM2.Q6SourceZeroCrossColor
open Zpd.PaperM2.Q6OtherColorEvaluation
open Zpd.PaperM2.Q6SourceColorForcing

universe u
variable {F : Type u} [Field F]

/-- The away-from-anchor alternative at a source-zero evaluation.  Either a
second supported word has the block's own color, or two distinct supported
words, both different from the anchor, have the two complementary colors.
The source-zero condition itself is kept as the hypothesis of each theorem
using this predicate. -/
def SourceZeroAwayAlternative {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (W : Finset (Fin m))
    (w : Equiv.Perm (Fin m)) (lamSelf lamA lamB : F) : Prop :=
  (∃ ξ, SameBlock W w ξ ∧ ξ ≠ w ∧ α ξ ≠ 0 ∧ β ξ = lamSelf * α ξ) ∨
    (∃ ξA ξB, SameBlock W w ξA ∧ SameBlock W w ξB ∧
      ξA ≠ w ∧ ξB ≠ w ∧ ξA ≠ ξB ∧ α ξA ≠ 0 ∧ α ξB ≠ 0 ∧
      β ξA = lamA * α ξA ∧ β ξB = lamB * α ξB)

/-- **Source-zero evaluation transport on a `V`-block.**  The mixed branch
has distinct root and complementary-color words away from the source-zero
anchor.  Distinctness of those two words follows from `lamT ≠ lamR`. -/
theorem vBlock_exists_away_from_sourceZero_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {W : Finset (Fin 12)} (hWcard : W.card < 8)
    (hVW : V ⊆ W)
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0)
    (hwzero : α w = 0) :
    SourceZeroAwayAlternative α β W w lamV lamT lamR := by
  rcases vBlock_colorDichotomy_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
    hunique hWcard hVW hpart with hpure | hmixed
  · obtain ⟨⟨ξ, hξblock, hξα, hξratio⟩, _hallV,
      _hCTzero, _hCRzero, _hCVne, _hsum⟩ := hpure
    have hξne : ξ ≠ w := by
      intro hξw
      subst ξ
      exact hξα hwzero
    exact Or.inl ⟨ξ, hξblock, hξne, hξα, hξratio⟩
  · obtain ⟨_hCVzero, ⟨ξT, hTblock, hTα, hTratio⟩,
      ⟨ξR, hRblock, hRα, hRratio⟩,
      _hCTne, _hCRne, _hsum, _hres⟩ := hmixed
    have hTne : ξT ≠ w := by
      intro hTw
      subst ξT
      exact hTα hwzero
    have hRne : ξR ≠ w := by
      intro hRw
      subst ξR
      exact hRα hwzero
    have hTRne : ξT ≠ ξR := by
      intro hTR
      subst ξR
      have hscalar : lamT = lamR :=
        mul_right_cancel₀ hTα (hTratio.symm.trans hRratio)
      exact hRneT hscalar.symm
    exact Or.inr ⟨ξT, ξR, hTblock, hRblock, hTne, hRne, hTRne,
      hTα, hRα, hTratio, hRratio⟩

/-- **Transported source-zero evaluation on a `V`-summand.**  The transported
allowed block has the same cardinality bound and nonzero source block sum as
in the `R`-summand theorem. -/
theorem transported_vGeometry_exists_away_from_sourceZero_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (κ : blockSubgroup B τ)
    (hVsub : V ⊆ U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
    (hsource : ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0)
    (hwzero : α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) = 0) :
    SourceZeroAwayAlternative α β
      (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) lamV lamT lamR := by
  have hWcard : (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _
      ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹).injective]
    exact hU
  have hpart : partSum α (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 := by
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    exact hsource
  exact vBlock_exists_away_from_sourceZero_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hWcard hVsub hpart hwzero

/-- **Two distinct transported summands with source-zero transport.**  Under
all of P154's global root-subsum-zero, full-source-nonzero and
full-residual-zero premises, the forced `V` and `R` source terms can be chosen
simultaneously.  Their indices differ because one allowed block cannot contain
both disjoint four-sets.  Each summand retains its own away-from-anchor
alternative; no assertion is made about the aggregate of their residuals. -/
theorem exists_distinct_v_and_r_sourceZero_transport_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {U : Finset (Fin 12)} (hU : U.card < 8)
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (hTzero : transportedColorSubsum α T U B σ τ ρ = 0)
    (hsource : (((toPermAlgebra α) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ ≠ 0)
    (hzero : (((toPermAlgebra (residual α β lamT)) *
      blockSymmetrizer F U σ) * blockSymmetrizer F B τ).coeff ρ = 0) :
    ∃ ηV ηR : blockSubgroup B τ, ηV ≠ ηR ∧
      V ⊆ U.image ((ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) ≠ 0 ∧
      (T ∪ V)ᶜ ⊆ U.image ((ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) ≠ 0 ∧
      (α (ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) = 0 →
        SourceZeroAwayAlternative α β
          (U.image ((ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (ηV : Equiv.Perm (Fin 12))⁻¹) lamV lamT lamR) ∧
      (α (ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) = 0 →
        SourceZeroAwayAlternative α β
          (U.image ((ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) lamR lamT lamV) := by
  obtain ⟨ηV, ηR, hVsub, hsourceV, hRsub, hsourceR⟩ :=
    exists_v_and_r_source_terms_of_source_ne_zero_residual_eq_zero_of_rootSubsum_eq_zero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hunique hU B σ τ ρ hTzero hsource hzero
  have hneVR : ηV ≠ ηR := by
    intro heq
    have hVsame : V ⊆ U.image ((ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) := by
      rw [← heq]
      exact hVsub
    have hWcard : (U.image ((ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)).card < 8 := by
      rw [Finset.card_image_of_injective _
        ((ρ * (ηR : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹).injective]
      exact hU
    exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
      ⟨hVsame, hRsub⟩
  refine ⟨ηV, ηR, hneVR, hVsub, hsourceV, hRsub, hsourceR, ?_, ?_⟩
  · intro hwzero
    exact transported_vGeometry_exists_away_from_sourceZero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hU B σ τ ρ ηV hVsub hsourceV hwzero
  · intro hwzero
    exact transported_rGeometry_exists_away_from_sourceZero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hU B σ τ ρ ηR hRsub hsourceR hwzero

end Zpd.PaperM2.Q6SourceZeroEvaluationTransport
