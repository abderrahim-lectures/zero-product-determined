import Research.Zpd.PaperNullstellensatzM2Q6ExactPairGeometry

/-!
# P156: detected geometry in the global three-block/two-block alternative

P154 decomposes a zero global asymmetry and zero global non-root color sums
into two further nonzero block contributions or an exact two-block vector
cancellation.  P155 proves that a nonzero block color difference has detected
root-free geometry and nonzero source and color sums.

This module combines those two statements.  In the three-block branch all
three blocks are detected and root-free with nonzero source, `V`-color and
`R`-color sums.  In the two-block branch both blocks have the same geometry
and their source sums are exact negatives.  No aggregate noncancellation or
scalar synchronization is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6ThreeBlockGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution
open Zpd.PaperM2.Q6TransportedAsymmetry
open Zpd.PaperM2.Q6GlobalTripartiteAsymmetry
open Zpd.PaperM2.Q6GlobalCrossBlock
open Zpd.PaperM2.Q6ExactPairGeometry

universe u
variable {F : Type u} [Field F]

set_option maxHeartbeats 800000 in
/-- A detected root-free block with nonzero scalar defect has nonzero color
sums of both non-root colors.  The scalar-defect identity first makes the
color difference nonzero; P155's root-free block theorem then supplies the
remaining geometric package. -/
theorem colorSums_ne_zero_of_scalarDefect_of_rootFree_qSix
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
    {σ : Equiv.Perm (Fin 12)}
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hdefect : lamV + lamR - 2 * lamT ≠ 0) :
    blockRatioSum α β lamV T σ ≠ 0 ∧ blockRatioSum α β lamR T σ ≠ 0 := by
  -- The root-free scalar-defect identity converts source nonvanishing into
  -- nonvanishing of the difference between the two non-root color sums.
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hid := scalarDefect_mul_blockRatioDifference_of_rootFree
    σ hcolors (hT σ) hRneV hfree
  have hD : blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ ≠ 0 := by
    intro hzero
    have hprod : (lamV - lamR) *
        (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) ≠ 0 := by
      rw [hid]
      exact mul_ne_zero hdefect hpart
    apply hprod
    rw [hzero, mul_zero]
  -- P155 turns the nonzero difference into both individual nonvanishing
  -- claims, using the same-block exclusion of the root color.
  have hblock := rootFree_and_colorSums_ne_zero_of_ratioDifference_ne_zero_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hD
  exact ⟨hblock.2.2.1, hblock.2.2.2⟩

set_option maxHeartbeats 800000 in
/-- **Detected root-free geometry in the complete global alternative.**
Under P154's zero-global hypotheses, the initially detected root-free block
has both non-root color sums nonzero.  Moreover, either there are two further
representatives, giving three pairwise-distinct blocks with detected
root-free geometry and nonzero source and color sums, or there is one further
such block whose source sum is the exact negative of the initial source sum.
The conclusion describes actual staircase blocks; it does not rule out
additional blocks or cancellation between their residual contributions. -/
theorem three_detected_rootFree_blocks_or_opposite_pair_of_zeroGlobal_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ globalVWords T V)
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hdefect : lamV + lamR - 2 * lamT ≠ 0)
    (hglobal : globalTransportedAsymmetry α β lamV lamR T V = 0)
    (hVglobal : globalVRatioSum α β lamV T V = 0)
    (hRglobal : globalRRatioSum α β lamR T V = 0) :
    (blockRatioSum α β lamV T σ ≠ 0 ∧ blockRatioSum α β lamR T σ ≠ 0) ∧
      ((∃ τ₁ τ₂ : Equiv.Perm (Fin 12),
        staircaseBlock T τ₁ ≠ staircaseBlock T σ ∧
        staircaseBlock T τ₂ ≠ staircaseBlock T σ ∧
        staircaseBlock T τ₂ ≠ staircaseBlock T τ₁ ∧
        partSum α T τ₁ ≠ 0 ∧
        (∀ ρ, SameBlock T τ₁ ρ → α ρ ≠ 0 → β ρ ≠ lamT * α ρ) ∧
        blockRatioSum α β lamV T τ₁ ≠ 0 ∧
        blockRatioSum α β lamR T τ₁ ≠ 0 ∧
        partSum α T τ₂ ≠ 0 ∧
        (∀ ρ, SameBlock T τ₂ ρ → α ρ ≠ 0 → β ρ ≠ lamT * α ρ) ∧
        blockRatioSum α β lamV T τ₂ ≠ 0 ∧
        blockRatioSum α β lamR T τ₂ ≠ 0) ∨
      (∃ τ : Equiv.Perm (Fin 12),
        staircaseBlock T τ ≠ staircaseBlock T σ ∧
        partSum α T τ ≠ 0 ∧
        (∀ ρ, SameBlock T τ ρ → α ρ ≠ 0 → β ρ ≠ lamT * α ρ) ∧
        blockRatioSum α β lamV T τ ≠ 0 ∧
        blockRatioSum α β lamR T τ ≠ 0 ∧
        partSum α T τ = -partSum α T σ)) := by
  -- The initial block has the same nonzero-color geometry as every later
  -- block with nonzero color difference.
  have hinitial := colorSums_ne_zero_of_scalarDefect_of_rootFree_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hpart hfree hdefect
  refine ⟨hinitial, ?_⟩
  -- Apply P154's exact global alternative and then upgrade each nonzero
  -- color difference with P155's detected root-free block theorem.
  rcases threeBlocks_or_exactTwoBlockColorCancellation_of_zeroGlobal_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hσ hpart hfree hdefect
      hglobal hVglobal hRglobal with hthree | htwo
  · obtain ⟨B₁, hB₁, hB₁₀, hD₁, B₂, hB₂, hB₂₀, hB₂₁, hD₂⟩ := hthree
    -- Choose representatives first, so the finite-sum differences have the
    -- canonical `blockRatioSum` form expected by P155.
    obtain ⟨τ₁, _hτ₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨τ₂, _hτ₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hfirst := rootFree_and_colorSums_ne_zero_of_ratioDifference_ne_zero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hD₁
    have hsecond := rootFree_and_colorSums_ne_zero_of_ratioDifference_ne_zero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hD₂
    -- The three inequalities between the actual block images are retained
    -- verbatim.
    exact Or.inl ⟨τ₁, τ₂, hB₁₀, hB₂₀, hB₂₁,
      hfirst.1, hfirst.2.1, hfirst.2.2.1, hfirst.2.2.2,
      hsecond.1, hsecond.2.1, hsecond.2.2.1, hsecond.2.2.2⟩
  · obtain ⟨B₁, hB₁, hB₁₀, hDpair, hVpair, hRpair⟩ := htwo
    -- P155's exact-pair theorem supplies the detected opposite
    -- representative; P154 supplies its block-image inequality.
    obtain ⟨τ, hτ, hpartτ, hfreeτ, hCVτ, hCRτ, hopp⟩ :=
      exists_detected_opposite_rootFree_representative_of_exactTwoBlock_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hdefect hpart hfree
        hB₁ hDpair hVpair hRpair
    refine Or.inr ⟨τ, ?_, hpartτ, hfreeτ, hCVτ, hCRτ, hopp⟩
    rw [hτ]
    exact hB₁₀

end Zpd.PaperM2.Q6ThreeBlockGeometry
