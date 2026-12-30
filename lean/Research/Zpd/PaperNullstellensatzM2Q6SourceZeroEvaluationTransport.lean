import Research.Zpd.PaperNullstellensatzM2Q6SourceColorForcing

/-!
# P155: evaluation transport on forced `R`-blocks at `q = 6`

P154 selects a nonzero source summand with `R`-geometry and proves its
source-zero-safe pure/mixed dichotomy.  This module extracts the additional
pointwise information at the evaluation word itself.

At a source-zero anchor, the pure branch has an `R`-supported word different
from the anchor.  The mixed branch has two distinct supported words, both
different from the anchor, carrying the root color and the other non-root
color.  At a supported root/other-color anchor, the mixed branch supplies a
different word carrying the complementary color.  The same conclusions are
recorded on an arbitrary transported `R`-geometric source summand, so they
compose directly with P154's global source-color selector.

These are evaluation-level support theorems.  They do not assert aggregate
noncancellation, scalar synchronization, or a global `PartitionProp` model.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6SourceZeroEvaluationTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6RootFreeColorSubsums
open Zpd.PaperM2.Q6TransportedColorCancellation
open Zpd.PaperM2.Q6SourceZeroCrossColor
open Zpd.PaperM2.Q6OtherColorEvaluation
open Zpd.PaperM2.Q6SourceColorForcing

universe u
variable {F : Type u} [Field F]

/-- **Source-zero evaluation transport on an `R`-block.**  If the source sum
is nonzero but the anchor coefficient vanishes, either a different supported
word carries `lamR`, or two distinct supported words, both different from the
anchor, carry `lamT` and `lamV`.  In particular, the mixed branch has at least
two support points away from the source-zero evaluation. -/
theorem rBlock_exists_away_from_sourceZero_qSix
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
    (hRW : (T ∪ V)ᶜ ⊆ W)
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0)
    (hwzero : α w = 0) :
    (∃ ξ, SameBlock W w ξ ∧ ξ ≠ w ∧ α ξ ≠ 0 ∧ β ξ = lamR * α ξ) ∨
      (∃ ξT ξV, SameBlock W w ξT ∧ SameBlock W w ξV ∧
        ξT ≠ w ∧ ξV ≠ w ∧ ξT ≠ ξV ∧
        α ξT ≠ 0 ∧ α ξV ≠ 0 ∧
        β ξT = lamT * α ξT ∧ β ξV = lamV * α ξV) := by
  rcases rBlock_colorDichotomy_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
    hunique hWcard hRW hpart with hpure | hmixed
  · obtain ⟨⟨ξ, hξblock, hξα, hξratio⟩, _hallR,
      _hCTzero, _hCVzero, _hCRne, _hsum⟩ := hpure
    have hξne : ξ ≠ w := by
      intro hξw
      subst ξ
      exact hξα hwzero
    exact Or.inl ⟨ξ, hξblock, hξne, hξα, hξratio⟩
  · obtain ⟨_hCRzero, ⟨ξT, hTblock, hTα, hTratio⟩,
      ⟨ξV, hVblock, hVα, hVratio⟩,
      _hCTne, _hCVne, _hsum, _hres⟩ := hmixed
    have hTne : ξT ≠ w := by
      intro hTw
      subst ξT
      exact hTα hwzero
    have hVne : ξV ≠ w := by
      intro hVw
      subst ξV
      exact hVα hwzero
    have hTVne : ξT ≠ ξV := by
      intro hTV
      subst ξV
      have hscalar : lamT = lamV :=
        mul_right_cancel₀ hTα (hTratio.symm.trans hVratio)
      exact hne hscalar
    exact Or.inr ⟨ξT, ξV, hTblock, hVblock, hTne, hVne, hTVne,
      hTα, hVα, hTratio, hVratio⟩

/-- **Other-color evaluation transport on an `R`-block.**  A supported anchor
whose ratio is `lamT` or `lamV` forces the mixed branch.  It therefore has a
different supported word with the complementary one of those two ratios.
The inequality follows from distinctness of the two scalars, not from a
counting or purity argument. -/
theorem rBlock_exists_complementary_otherColor_qSix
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
    (hRW : (T ∪ V)ᶜ ⊆ W)
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0)
    (hw : α w ≠ 0) (hratio : β w = lamT * α w ∨ β w = lamV * α w) :
    ∃ ξ, SameBlock W w ξ ∧ ξ ≠ w ∧ α ξ ≠ 0 ∧
      ((β w = lamT * α w ∧ β ξ = lamV * α ξ) ∨
        (β w = lamV * α w ∧ β ξ = lamT * α ξ)) := by
  obtain ⟨_hCRzero, hTsupport, hVsupport,
    _hCTne, _hCVne, _hsum, _hres⟩ :=
    rBlock_mixed_of_otherEvaluation_qSix hP hTmin hVmin hRmin
      hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
      hunique hWcard hRW hpart hw hratio
  rcases hratio with hratioT | hratioV
  · obtain ⟨ξ, hξblock, hξα, hξratio⟩ := hVsupport
    have hξne : ξ ≠ w := by
      intro hξw
      subst ξ
      have hscalar : lamT = lamV :=
        mul_right_cancel₀ hξα (hratioT.symm.trans hξratio)
      exact hne hscalar
    exact ⟨ξ, hξblock, hξne, hξα, Or.inl ⟨hratioT, hξratio⟩⟩
  · obtain ⟨ξ, hξblock, hξα, hξratio⟩ := hTsupport
    have hξne : ξ ≠ w := by
      intro hξw
      subst ξ
      have hscalar : lamV = lamT :=
        mul_right_cancel₀ hξα (hratioV.symm.trans hξratio)
      exact hne hscalar.symm
    exact ⟨ξ, hξblock, hξne, hξα, Or.inr ⟨hratioV, hξratio⟩⟩


/-- **Transported source-zero evaluation.**  On any nonzero right-symmetrized
source summand whose transported allowed block contains `R`, a zero source
coefficient at the evaluation word has the same away-from-anchor alternative
as the local theorem.  P154's global source-color selector supplies exactly
this kind of summand; no aggregate cancellation hypothesis is added here. -/
theorem transported_rGeometry_exists_away_from_sourceZero_qSix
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
    (hRsub : (T ∪ V)ᶜ ⊆
      U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
    (hsource : ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0)
    (hwzero : α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) = 0) :
    (∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
        (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧
      ξ ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧ α ξ ≠ 0 ∧
      β ξ = lamR * α ξ) ∨
      (∃ ξT ξV,
        SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξT ∧
        SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
          (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξV ∧
        ξT ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧
        ξV ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧ ξT ≠ ξV ∧
        α ξT ≠ 0 ∧ α ξV ≠ 0 ∧
        β ξT = lamT * α ξT ∧ β ξV = lamV * α ξV) := by
  have hWcard : (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _
      ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹).injective]
    exact hU
  have hpart : partSum α (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 := by
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    exact hsource
  exact rBlock_exists_away_from_sourceZero_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hWcard hRsub hpart hwzero

/-- **Transported other-color evaluation.**  A supported root/other-color
word on a nonzero transported `R`-geometric summand has a distinct supported
mate with the complementary ratio.  This applies whether or not other
summands cancel; it is not a two-block noncancellation assertion. -/
theorem transported_rGeometry_exists_complementary_otherColor_qSix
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
    (hRsub : (T ∪ V)ᶜ ⊆
      U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
    (hsource : ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0)
    (hw : α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0)
    (hratio : β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
        lamT * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∨
      β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
        lamV * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹)) :
    ∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
        (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧
      ξ ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧ α ξ ≠ 0 ∧
      ((β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
          lamT * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧
        β ξ = lamV * α ξ) ∨
       (β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
          lamV * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧
        β ξ = lamT * α ξ)) := by
  have hWcard : (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _
      ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹).injective]
    exact hU
  have hpart : partSum α (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
      (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 := by
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    exact hsource
  exact rBlock_exists_complementary_otherColor_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hWcard hRsub hpart hw hratio


/-- **P154 source-color forcing with evaluation transport.**  Under exactly
P154's global root-subsum-zero, full-source-nonzero and full-residual-zero
premises, a `V`-geometric index selects a different nonzero `R`-geometric
source summand.  At that summand, a source-zero evaluation implies the
away-from-anchor alternative, while a supported `lamT`/`lamV` evaluation
implies a distinct complementary-color mate.  The implications are part of
the unconditional selected-summand package; neither evaluation case is
assumed in order to obtain the summand. -/
theorem exists_different_rGeometry_evaluation_transport_of_vGeometry_qSix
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
      (α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) = 0 →
        (∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
            (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧
          ξ ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧ α ξ ≠ 0 ∧
          β ξ = lamR * α ξ) ∨
          (∃ ξT ξV,
            SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
              (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξT ∧
            SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
              (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξV ∧
            ξT ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧
            ξV ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧ ξT ≠ ξV ∧
            α ξT ≠ 0 ∧ α ξV ≠ 0 ∧
            β ξT = lamT * α ξT ∧ β ξV = lamV * α ξV)) ∧
      (α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 →
        (β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
            lamT * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∨
          β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
            lamV * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹)) →
        ∃ ξ, SameBlock (U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
            (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ξ ∧
          ξ ≠ (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧ α ξ ≠ 0 ∧
          ((β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
              lamT * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧
            β ξ = lamV * α ξ) ∨
           (β (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) =
              lamV * α (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ∧
            β ξ = lamT * α ξ))) := by
  obtain ⟨κ, hκne, hRsub, hsourceR, _hdichotomy⟩ :=
    exists_different_rGeometry_source_term_with_colorSupport_of_vGeometry_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hU B σ τ ρ η hVsub
      hTzero hsource hzero
  refine ⟨κ, hκne, hRsub, hsourceR, ?_, ?_⟩
  · intro hwzero
    exact transported_rGeometry_exists_away_from_sourceZero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hU B σ τ ρ κ hRsub hsourceR hwzero
  · intro hw hratio
    exact transported_rGeometry_exists_complementary_otherColor_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hU B σ τ ρ κ hRsub hsourceR hw hratio

end Zpd.PaperM2.Q6SourceZeroEvaluationTransport
