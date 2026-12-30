import Research.Zpd.PaperNullstellensatzM2Q6GlobalCrossBlock

/-!
# P155: detected opposite blocks in the exact two-block branch

A nonzero block color difference has more geometric content than its scalar
value.  It supplies a supported non-root color, and the `q = 6` same-block
color exclusion then shows that the whole block is root-free.  The root-free
two-color equations imply that both color sums are nonzero and that the source
block sum is nonzero.

Consequently, in P154's exact two-block vector-cancellation branch, the second
actual block has a representative with nonzero root-free source sum.  Its
source block sum is the negative of the first block's source sum.  This is a
multi-block geometric consequence, not a claim that either residual sum is
nonzero.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6ExactPairGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution
open Zpd.PaperM2.Q6TransportedAsymmetry
open Zpd.PaperM2.Q6GlobalTripartiteAsymmetry
open Zpd.PaperM2.Q6GlobalCrossBlock

universe u
variable {F : Type u} [Field F]

set_option maxHeartbeats 800000 in
/-- A nonzero block color difference forces a detected root-free block with
both non-root color sums nonzero.  The proof first extracts a supported
`V`- or `R`-colored word.  Same-block color exclusion makes every root-colored
word in that block source-zero.  The two root-free block equations then give
the two color nonvanishing claims and the scalar-defect identity gives source
nonvanishing. -/
theorem rootFree_and_colorSums_ne_zero_of_ratioDifference_ne_zero_qSix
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
    (hD : blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ ≠ 0) :
    partSum α T σ ≠ 0 ∧
      (∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) ∧
      blockRatioSum α β lamV T σ ≠ 0 ∧
      blockRatioSum α β lamR T σ ≠ 0 := by
  have hother : ∃ τ, SameBlock T σ τ ∧ α τ ≠ 0 ∧
      (β τ = lamV * α τ ∨ β τ = lamR * α τ) := by
    by_cases hCV : blockRatioSum α β lamV T σ = 0
    · have hCR : blockRatioSum α β lamR T σ ≠ 0 := by
        intro hCR
        apply hD
        rw [hCV, hCR, sub_zero]
      change (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) ≠ 0 at hCR
      obtain ⟨τ, hτmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCR
      have hsupported : α τ ≠ 0 ∧ β τ = lamR * α τ := by
        unfold ratioTerm at hterm
        split_ifs at hterm with h
        · exact h
        · exact (hterm rfl).elim
      exact ⟨τ, mem_staircaseBlock.mp hτmem, hsupported.1, Or.inr hsupported.2⟩
    · change (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) ≠ 0 at hCV
      obtain ⟨τ, hτmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCV
      have hsupported : α τ ≠ 0 ∧ β τ = lamV * α τ := by
        unfold ratioTerm at hterm
        split_ifs at hterm with h
        · exact h
        · exact (hterm rfl).elim
      exact ⟨τ, mem_staircaseBlock.mp hτmem, hsupported.1, Or.inl hsupported.2⟩
  obtain ⟨τ, hτblock, hατ, hτcolor⟩ := hother
  have hfree : ∀ ρ, SameBlock T σ ρ → α ρ ≠ 0 → β ρ ≠ lamT * α ρ := by
    intro ρ hρblock hαρ hratioT
    have hρτ : SameBlock T ρ τ :=
      sameBlock_trans (sameBlock_symm hρblock) hτblock
    have hzero := eq_zero_of_sameBlock_of_otherRatio_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hαρ hratioT hρτ hτcolor
    exact hατ hzero
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hdecomp := partSum_eq_two_blockRatioSums_of_rootFree σ hcolors hfree hRneV
  have hrel : (lamV - lamT) * blockRatioSum α β lamV T σ +
      (lamR - lamT) * blockRatioSum α β lamR T σ = 0 := by
    calc
      (lamV - lamT) * blockRatioSum α β lamV T σ +
          (lamR - lamT) * blockRatioSum α β lamR T σ =
          (lamV * blockRatioSum α β lamV T σ +
            lamR * blockRatioSum α β lamR T σ) -
          lamT * (blockRatioSum α β lamV T σ +
            blockRatioSum α β lamR T σ) := by
        ring
      _ = partSum β T σ - lamT * partSum α T σ := by
        rw [← hdecomp.2, ← hdecomp.1]
      _ = 0 := by
        rw [hT σ]
        ring
  have hCV : blockRatioSum α β lamV T σ ≠ 0 := by
    intro hCV
    have hrelV := hrel
    rw [hCV, mul_zero, zero_add] at hrelV
    have hCR : blockRatioSum α β lamR T σ = 0 :=
      (mul_eq_zero.mp hrelV).resolve_left (sub_ne_zero.mpr hRneT)
    apply hD
    rw [hCV, hCR, sub_zero]
  have hCR : blockRatioSum α β lamR T σ ≠ 0 := by
    intro hCR
    have hrelR := hrel
    rw [hCR, mul_zero, add_zero] at hrelR
    have hCVzero : blockRatioSum α β lamV T σ = 0 :=
      (mul_eq_zero.mp hrelR).resolve_left (sub_ne_zero.mpr hne.symm)
    exact hCV hCVzero
  have hid := scalarDefect_mul_blockRatioDifference_of_rootFree
    σ hcolors (hT σ) hRneV hfree
  have hgap : lamV - lamR ≠ 0 := sub_ne_zero.mpr hRneV.symm
  have hleft : (lamV - lamR) *
      (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) ≠ 0 :=
    mul_ne_zero hgap hD
  have hpart : partSum α T σ ≠ 0 := by
    intro hpart
    apply hleft
    rw [hid, hpart, mul_zero]
  exact ⟨hpart, hfree, hCV, hCR⟩

set_option maxHeartbeats 800000 in
/-- **Detected opposite representative in the exact two-block branch.**
The hypotheses are the three exact vector-cancellation equations from P154,
stated on actual block finsets.  The second block has a global admissible
representative whose root block is detected and root-free, whose two color
sums are nonzero, and whose source block sum is the negative of the first
block's source sum. -/
theorem exists_detected_opposite_rootFree_representative_of_exactTwoBlock_qSix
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
    (hdefect : lamV + lamR - 2 * lamT ≠ 0)
    {σ : Equiv.Perm (Fin 12)}
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    {B₁ : Finset (Equiv.Perm (Fin 12))}
    (hB₁ : B₁ ∈ (globalVWords T V).image (staircaseBlock T))
    (hDpair : ((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) -
          ∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
        ((∑ τ ∈ B₁, ratioTerm α β lamR τ) -
          ∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0)
    (hVpair : (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
        (∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0)
    (hRpair : (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) +
        (∑ τ ∈ B₁, ratioTerm α β lamR τ) = 0) :
    ∃ τ, staircaseBlock T τ = B₁ ∧
      partSum α T τ ≠ 0 ∧
      (∀ ρ, SameBlock T τ ρ → α ρ ≠ 0 → β ρ ≠ lamT * α ρ) ∧
      blockRatioSum α β lamV T τ ≠ 0 ∧
      blockRatioSum α β lamR T τ ≠ 0 ∧
      partSum α T τ = -partSum α T σ := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hid₀ := scalarDefect_mul_blockRatioDifference_of_rootFree
    σ hcolors (hT σ) hRneV hfree
  have hD₀ : blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ ≠ 0 := by
    intro hzero
    have hprod : (lamV - lamR) *
        (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) ≠ 0 := by
      rw [hid₀]
      exact mul_ne_zero hdefect hpart
    apply hprod
    rw [hzero, mul_zero]
  obtain ⟨τ, _hτ, rfl⟩ := Finset.mem_image.mp hB₁
  change (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) +
      (blockRatioSum α β lamR T τ - blockRatioSum α β lamV T τ) = 0 at hDpair
  change blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ = 0 at hVpair
  change blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ = 0 at hRpair
  have hD₁ : blockRatioSum α β lamR T τ - blockRatioSum α β lamV T τ ≠ 0 := by
    intro hzero
    apply hD₀
    have hpair := hDpair
    rw [hzero, add_zero] at hpair
    exact hpair
  have hsecond := rootFree_and_colorSums_ne_zero_of_ratioDifference_ne_zero_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hD₁
  have hdecomp₀ := partSum_eq_two_blockRatioSums_of_rootFree
    σ hcolors hfree hRneV
  have hdecomp₁ := partSum_eq_two_blockRatioSums_of_rootFree
    τ hcolors hsecond.2.1 hRneV
  have hsum : partSum α T σ + partSum α T τ = 0 := by
    calc
      partSum α T σ + partSum α T τ =
          (blockRatioSum α β lamV T σ + blockRatioSum α β lamR T σ) +
            (blockRatioSum α β lamV T τ + blockRatioSum α β lamR T τ) := by
        rw [hdecomp₀.1, hdecomp₁.1]
      _ = (blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ) +
          (blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ) := by
        ring
      _ = 0 := by
        rw [hVpair, hRpair, add_zero]
  have hopp : partSum α T τ = -partSum α T σ := by
    linear_combination hsum
  exact ⟨τ, rfl, hsecond.1, hsecond.2.1, hsecond.2.2.1,
    hsecond.2.2.2, hopp⟩

end Zpd.PaperM2.Q6ExactPairGeometry
