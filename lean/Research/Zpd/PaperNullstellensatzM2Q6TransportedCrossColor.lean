import Research.Zpd.PaperNullstellensatzM2Q6RootFreeColorSubsums

/-!
# Cross-color normal forms on transported q=6 blocks

The root-color parity theorem excludes more than mixing in the four-set block
itself. If a block contains `V`, then a supported `lamT` word and a supported
`lamV` word cannot occur in the same block: `SameBlock` descends to `V`, where
the two root parity normal forms disagree.

Consequently, at a `lamT`-supported anchor of a nonzero `V`-geometric block,
the local `lamV` color is absent from the support. The root-free two-color
theorem then forces both `lamT` and `lamR` aggregate color sums to be nonzero,
and the residual at `lamT` is exactly the `lamR` subsum times its scalar gap.
The same calculation applies to every transported right-symmetrizer summand;
no isolation or coefficient-symmetry premise is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedCrossColor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TripartiteRunIsolation
open Zpd.PaperM2.Q6TwinResidualIsolation
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6QuadraticColor
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6RootFreeColorSubsums
open Zpd.PaperM2.Q6TransportedCertificate

universe u
variable {F : Type u} [Field F]

/-- A supported `lamT` word cannot share a block containing `V` with a
supported `lamV` word. The former has even `V`-gaps, whereas the latter has
first `V`-gap one. This is the global geometric input to the cross-color
transported residual formula. -/
theorem false_of_sameBlock_of_ratioT_of_ratioV_of_mem_qSix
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
    {W : Finset (Fin 12)} (hVW : V ⊆ W)
    {σ τ : Equiv.Perm (Fin 12)} (hσ : α σ ≠ 0)
    (hratioT : β σ = lamT * α σ) (hτ : α τ ≠ 0)
    (hratioV : β τ = lamV * α τ) (hblock : SameBlock W σ τ) : False := by
  have hblockV : SameBlock V σ τ := sameBlock_of_subset hVW hblock
  obtain ⟨_hisolation, hVodd, _hRodd⟩ :=
    complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hσ hratioT
  have hRminVT : MinimalDetected α (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hRmin
  have hRcardVT : (V ∪ T)ᶜ.card = 4 := by
    simpa only [Finset.union_comm] using hRcard
  have hRVT : ∀ ξ, partSum β (V ∪ T)ᶜ ξ = lamR * partSum α (V ∪ T)ᶜ ξ := by
    simpa only [Finset.union_comm] using hR
  have hVRroot : Disjoint V (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hVR
  have hTRother : Disjoint T (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hTR
  have huniqueV : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = V ∨ E = T ∨ E = (V ∪ T)ᶜ := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inl hEV
    · exact Or.inr (Or.inr (by simpa only [Finset.union_comm] using hER))
  have hroot := gapVector_and_isolates_compl_of_ratio_qSix
    hP hVmin hTmin hRminVT hVcard hTcard hRcardVT hdisj.symm hVRroot
    hTRother hV hT hRVT hne.symm hRneV hRneT huniqueV hτ hratioV
  let j : Fin (V.card + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hzero : gapVector V σ j % 2 = 0 :=
    gapVector_mod_two_eq_zero_of_oddGapCount_eq_zero hVodd j
  rw [Zpd.PaperM2.ComplementBoundary.gapVector_congr_of_sameBlock hblockV] at hzero
  have hone : gapVector V τ j = 1 := by
    rw [hroot.1 j]
    rfl
  rw [hone] at hzero
  exact (of_decide_eq_false rfl hzero).elim

/-- **Cross-color normal form at a `lamT`-supported `V`-geometric block.**
The `lamV` ratio is absent, so a nonzero source sum forces a supported `lamR`
word and nonzero `lamT` and `lamR` subsums. The residual at `lamT` is carried
exactly by the `lamR` subsum. -/
theorem rootT_vBlock_crossColor_qSix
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
    {W : Finset (Fin 12)} (hWcard : W.card < 8) (hVW : V ⊆ W)
    {σ : Equiv.Perm (Fin 12)} (hσ : α σ ≠ 0)
    (hratioT : β σ = lamT * α σ) (hpart : partSum α W σ ≠ 0) :
    (∃ τ, SameBlock W σ τ ∧ α τ ≠ 0 ∧ β τ = lamR * α τ) ∧
      blockColorSubsum α β W σ lamT ≠ 0 ∧
      blockColorSubsum α β W σ lamR ≠ 0 ∧
      partSum (residual α β lamT) W σ =
        (lamR - lamT) * blockColorSubsum α β W σ lamR := by
  have hfree : ∀ τ, SameBlock W σ τ → α τ ≠ 0 → β τ ≠ lamV * α τ := by
    intro τ hblock hτ hratioV
    exact false_of_sameBlock_of_ratioT_of_ratioV_of_mem_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hVW hσ hratioT hτ hratioV hblock
  have hcolors : ∀ τ, β τ = lamV * α τ ∨ β τ = lamT * α τ ∨
      β τ = lamR * α τ := by
    intro τ
    rcases ratio_eq_tripartite_scalar_of_tripartite_qSix
      hP hT hV hR hunique τ with hratioT' | hratioV' | hratioR'
    · exact Or.inr (Or.inl hratioT')
    · exact Or.inl hratioV'
    · exact Or.inr (Or.inr hratioR')
  obtain ⟨lamW, hW⟩ := hP W hWcard
  obtain ⟨ξ, hξ⟩ := hVmin.1
  have hlam : lamV = lamW := lam_eq_of_subset hVW hV hW ξ hξ
  have hlocal : ∀ τ, partSum β W τ = lamV * partSum α W τ := by
    intro τ
    rw [hW τ, ← hlam]
  obtain ⟨hCT, hCR, hrel, hsum⟩ := blockColorSubsums_ne_zero_of_rootFree
    hcolors hlocal hne.symm hRneV.symm hRneT hpart hfree
  have hsupport := exists_both_otherRatios_of_rootFree_block
    hcolors hne.symm hRneV.symm hlocal hpart hfree
  refine ⟨hsupport.2, hCT, hCR, ?_⟩
  calc
    partSum (residual α β lamT) W σ =
        (lamV - lamT) * partSum α W σ := by
      rw [partSum_residual, hlocal σ, ← sub_mul]
    _ = (lamV - lamT) *
        (blockColorSubsum α β W σ lamT + blockColorSubsum α β W σ lamR) := by
      rw [hsum]
    _ = (lamR - lamT) * blockColorSubsum α β W σ lamR := by
      linear_combination -hrel

/-- Transported-coefficient form of the cross-color normal form. The second
block subgroup is unrestricted, so the summand may be non-isolating. -/
theorem residual_coeff_rootT_vGeometry_eq_ratioR_qSix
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
    {U : Finset (Fin 12)} (hU : U.card < 8) (σ w : Equiv.Perm (Fin 12))
    (hVsub : V ⊆ U.image (w * σ⁻¹)) (hw : α w ≠ 0)
    (hratioT : β w = lamT * α w)
    (hsource : ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w ≠ 0) :
    (∃ τ, SameBlock (U.image (w * σ⁻¹)) w τ ∧ α τ ≠ 0 ∧ β τ = lamR * α τ) ∧
      blockColorSubsum α β (U.image (w * σ⁻¹)) w lamT ≠ 0 ∧
      blockColorSubsum α β (U.image (w * σ⁻¹)) w lamR ≠ 0 ∧
      ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff w =
        (lamR - lamT) * blockColorSubsum α β (U.image (w * σ⁻¹)) w lamR := by
  have hWcard : (U.image (w * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
    exact hU
  have hpart : partSum α (U.image (w * σ⁻¹)) w ≠ 0 := by
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    exact hsource
  obtain ⟨hsupport, hCT, hCR, hres⟩ := rootT_vBlock_crossColor_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hWcard hVsub hw hratioT hpart
  refine ⟨hsupport, hCT, hCR, ?_⟩
  rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
  exact hres

/-- The symmetric mixed-support exclusion for a block containing
`R = (T ∪ V)ᶜ`: supported `lamT` and `lamR` words have incompatible `R`-gap
parities. -/
theorem false_of_sameBlock_of_ratioT_of_ratioR_of_mem_qSix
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
    {W : Finset (Fin 12)} (hRW : (T ∪ V)ᶜ ⊆ W)
    {σ τ : Equiv.Perm (Fin 12)} (hσ : α σ ≠ 0)
    (hratioT : β σ = lamT * α σ) (hτ : α τ ≠ 0)
    (hratioR : β τ = lamR * α τ) (hblock : SameBlock W σ τ) : False := by
  have hblockR : SameBlock (T ∪ V)ᶜ σ τ := sameBlock_of_subset hRW hblock
  obtain ⟨_hisolation, _hVodd, hRodd⟩ :=
    complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hσ hratioT
  have hcomp : (((T ∪ V)ᶜ ∪ T)ᶜ) = V :=
    compl_union_left_eq_of_three_disjoint_four
      hTcard hVcard hRcard hdisj hTR hVR
  have hVminComp : MinimalDetected α (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hVmin
  have hVcardComp : (((T ∪ V)ᶜ ∪ T)ᶜ).card = 4 := by
    rw [hcomp]
    exact hVcard
  have hRcomp : Disjoint (T ∪ V)ᶜ (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    have hxNot : x ∉ (T ∪ V)ᶜ ∪ T := Finset.mem_compl.mp hxC
    exact hxNot (Finset.mem_union.mpr (Or.inl hxR))
  have hTcomp : Disjoint T (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hdisj
  have hVcompScalar : ∀ ξ, partSum β (((T ∪ V)ᶜ ∪ T)ᶜ) ξ =
      lamV * partSum α (((T ∪ V)ᶜ ∪ T)ᶜ) ξ := by
    intro ξ
    rw [hcomp]
    exact hV ξ
  have huniqueR : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = (T ∪ V)ᶜ ∨ E = T ∨ E = (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inr (Or.inr (by rw [hcomp]; exact hEV))
    · exact Or.inl hER
  have hroot := gapVector_and_isolates_compl_of_ratio_qSix
    hP hRmin hTmin hVminComp hRcard hTcard hVcardComp hTR.symm hRcomp
    hTcomp hR hT hVcompScalar hRneT hRneV.symm hne.symm huniqueR hτ hratioR
  let j : Fin ((T ∪ V)ᶜ.card + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hzero : gapVector (T ∪ V)ᶜ σ j % 2 = 0 :=
    gapVector_mod_two_eq_zero_of_oddGapCount_eq_zero hRodd j
  rw [Zpd.PaperM2.ComplementBoundary.gapVector_congr_of_sameBlock hblockR] at hzero
  have hone : gapVector (T ∪ V)ᶜ τ j = 1 := by
    rw [hroot.1 j]
    rfl
  rw [hone] at hzero
  exact (of_decide_eq_false rfl hzero).elim

/-- At a `lamT`-supported `R`-geometric block, the `lamR` ratio is absent.
A nonzero source sum consequently forces `lamV` support, and the residual at
`lamT` is exactly the `lamV` subsum times its scalar gap. -/
theorem rootT_rBlock_crossColor_qSix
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
    {W : Finset (Fin 12)} (hWcard : W.card < 8) (hRW : (T ∪ V)ᶜ ⊆ W)
    {σ : Equiv.Perm (Fin 12)} (hσ : α σ ≠ 0)
    (hratioT : β σ = lamT * α σ) (hpart : partSum α W σ ≠ 0) :
    (∃ τ, SameBlock W σ τ ∧ α τ ≠ 0 ∧ β τ = lamV * α τ) ∧
      blockColorSubsum α β W σ lamT ≠ 0 ∧
      blockColorSubsum α β W σ lamV ≠ 0 ∧
      partSum (residual α β lamT) W σ =
        (lamV - lamT) * blockColorSubsum α β W σ lamV := by
  have hfree : ∀ τ, SameBlock W σ τ → α τ ≠ 0 → β τ ≠ lamR * α τ := by
    intro τ hblock hτ hratioR
    exact false_of_sameBlock_of_ratioT_of_ratioR_of_mem_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hRW hσ hratioT hτ hratioR hblock
  have hcolors : ∀ τ, β τ = lamR * α τ ∨ β τ = lamT * α τ ∨
      β τ = lamV * α τ := by
    intro τ
    rcases ratio_eq_tripartite_scalar_of_tripartite_qSix
      hP hT hV hR hunique τ with hratioT' | hratioV' | hratioR'
    · exact Or.inr (Or.inl hratioT')
    · exact Or.inr (Or.inr hratioV')
    · exact Or.inl hratioR'
  obtain ⟨lamW, hW⟩ := hP W hWcard
  obtain ⟨ξ, hξ⟩ := hRmin.1
  have hlam : lamR = lamW := lam_eq_of_subset hRW hR hW ξ hξ
  have hlocal : ∀ τ, partSum β W τ = lamR * partSum α W τ := by
    intro τ
    rw [hW τ, ← hlam]
  obtain ⟨hCT, hCV, hrel, hsum⟩ := blockColorSubsums_ne_zero_of_rootFree
    hcolors hlocal hRneT hRneV hne.symm hpart hfree
  have hsupport := exists_both_otherRatios_of_rootFree_block
    hcolors hRneT hRneV hlocal hpart hfree
  refine ⟨hsupport.2, hCT, hCV, ?_⟩
  calc
    partSum (residual α β lamT) W σ =
        (lamR - lamT) * partSum α W σ := by
      rw [partSum_residual, hlocal σ, ← sub_mul]
    _ = (lamR - lamT) *
        (blockColorSubsum α β W σ lamT + blockColorSubsum α β W σ lamV) := by
      rw [hsum]
    _ = (lamV - lamT) * blockColorSubsum α β W σ lamV := by
      linear_combination -hrel

/-- Transported `R`-geometric form. No return, isolation, or coefficient
symmetry condition is imposed on the right-symmetrizer summand. -/
theorem residual_coeff_rootT_rGeometry_eq_ratioV_qSix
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
    {U : Finset (Fin 12)} (hU : U.card < 8) (σ w : Equiv.Perm (Fin 12))
    (hRsub : (T ∪ V)ᶜ ⊆ U.image (w * σ⁻¹)) (hw : α w ≠ 0)
    (hratioT : β w = lamT * α w)
    (hsource : ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff w ≠ 0) :
    (∃ τ, SameBlock (U.image (w * σ⁻¹)) w τ ∧ α τ ≠ 0 ∧ β τ = lamV * α τ) ∧
      blockColorSubsum α β (U.image (w * σ⁻¹)) w lamT ≠ 0 ∧
      blockColorSubsum α β (U.image (w * σ⁻¹)) w lamV ≠ 0 ∧
      ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff w =
        (lamV - lamT) * blockColorSubsum α β (U.image (w * σ⁻¹)) w lamV := by
  have hWcard : (U.image (w * σ⁻¹)).card < 8 := by
    rw [Finset.card_image_of_injective _ (w * σ⁻¹).injective]
    exact hU
  have hpart : partSum α (U.image (w * σ⁻¹)) w ≠ 0 := by
    rw [← coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    exact hsource
  obtain ⟨hsupport, hCT, hCV, hres⟩ := rootT_rBlock_crossColor_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique hWcard hRsub hw hratioT hpart
  refine ⟨hsupport, hCT, hCV, ?_⟩
  rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
  exact hres

end Zpd.PaperM2.Q6TransportedCrossColor
