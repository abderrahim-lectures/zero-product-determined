import Research.Zpd.PaperNullstellensatzM2Q6TransportedCrossColor

/-!
# Source-zero evaluations and cross-summand survival at `q = 6`

On an allowed block containing `V`, a supported `lamV` word forces every
supported word in that block to have ratio `lamV`.  If there is no such word,
the block is root-free at `lamV`, so the canonical direct color-sum theorem
gives nonzero `lamT` and `lamR` subsums.  This alternative needs no ratio or
nonvanishing hypothesis on the evaluation word, and hence includes
source-zero evaluations.

We also record the elementary cross-summand content of a vanishing transported
residual: if one right-symmetrizer summand is nonzero, a different summand is
nonzero as well.  No aggregate noncancellation assertion is made.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6SourceZeroCrossColor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TripartiteRunIsolation
open Zpd.PaperM2.Q6TwinResidualIsolation
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6QuadraticColor
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6RootFreeColorSubsums
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6TransportedUniqueColor
open Zpd.PaperM2.Q6TransportedCrossColor

universe u
variable {F : Type u} [Field F]

/-- A color subsum vanishes when the block has no source-supported word of
that color.  Source-zero words contribute zero on either branch of the
indicator. -/
theorem blockColorSubsum_eq_zero_of_no_support {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {W : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {lam : F}
    (hno : ∀ τ, SameBlock W σ τ → α τ ≠ 0 → β τ ≠ lam * α τ) :
    blockColorSubsum α β W σ lam = 0 := by
  unfold blockColorSubsum
  apply Finset.sum_eq_zero
  intro τ hτ
  have hblock : SameBlock W σ τ := (Finset.mem_filter.mp hτ).2
  by_cases hα : α τ = 0
  · simp only [hα, ite_self]
  · exact ite_eq_right (hno τ hblock hα)

/-- If every supported word in a block has one specified ratio, the source
block sum is exactly that color's subsum. -/
theorem partSum_eq_blockColorSubsum_of_ratio {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {W : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {lam : F}
    (hratio : ∀ τ, SameBlock W σ τ → α τ ≠ 0 → β τ = lam * α τ) :
    partSum α W σ = blockColorSubsum α β W σ lam := by
  unfold partSum blockColorSubsum
  apply Finset.sum_congr rfl
  intro τ hτ
  have hblock : SameBlock W σ τ := (Finset.mem_filter.mp hτ).2
  by_cases hα : α τ = 0
  · simp only [hα, ite_self]
  · exact (ite_eq_left (hratio τ hblock hα)).symm

/-- A supported `lamR` word cannot share a block containing `V` with a
supported `lamV` word.  The former has even `V`-gaps, while the latter has
first `V`-gap one. -/
theorem false_of_sameBlock_of_ratioR_of_ratioV_of_mem_qSix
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
    (hratioR : β σ = lamR * α σ) (hτ : α τ ≠ 0)
    (hratioV : β τ = lamV * α τ) (hblock : SameBlock W σ τ) : False := by
  have hblockV : SameBlock V σ τ := sameBlock_of_subset hVW hblock
  obtain ⟨_hisolation, _hTodd, hVodd⟩ :=
    complementary_or_two_isolatedScalarBlocks_of_ratioR_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hσ hratioR
  have hRminVT : MinimalDetected α (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hRmin
  have hRcardVT : (V ∪ T)ᶜ.card = 4 := by
    simpa only [Finset.union_comm] using hRcard
  have hRVT : ∀ ξ, partSum β (V ∪ T)ᶜ ξ = lamR * partSum α (V ∪ T)ᶜ ξ := by
    simpa only [Finset.union_comm] using hR
  have hVRroot : Disjoint V (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hVR
  have hTRother : Disjoint T (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hTR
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

/-- Once a supported `lamV` word occurs in a block containing `V`, every
supported word in that block has ratio `lamV`. -/
theorem supported_eq_ratioV_of_vBlock_qSix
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
    {W : Finset (Fin 12)} (hVW : V ⊆ W) {w ρ : Equiv.Perm (Fin 12)}
    (hρblock : SameBlock W w ρ) (hρα : α ρ ≠ 0)
    (hratioV : β ρ = lamV * α ρ) :
    ∀ τ, SameBlock W w τ → α τ ≠ 0 → β τ = lamV * α τ := by
  intro τ hτblock hτα
  have hτρ : SameBlock W τ ρ :=
    sameBlock_trans (sameBlock_symm hτblock) hρblock
  rcases ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique τ with hratioT | _hratioV | hratioR
  · exact (false_of_sameBlock_of_ratioT_of_ratioV_of_mem_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hVW hτα hratioT hρα hratioV hτρ).elim
  · exact _hratioV
  · exact (false_of_sameBlock_of_ratioR_of_ratioV_of_mem_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hVW hτα hratioR hρα hratioV hτρ).elim

/-- **Source-zero-safe color dichotomy on a block containing `V`.**  If a
`lamV`-supported word exists, all support is `lamV`, the other two color
subsums vanish, and the `lamV` subsum is the nonzero source sum.  Otherwise
both `lamT` and `lamR` support occur, their subsums are nonzero, the `lamV`
subsum vanishes, and the `lamT`-residual is carried only by `lamR`. -/
theorem vBlock_colorDichotomy_qSix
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
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0) :
    ((∃ ρ, SameBlock W w ρ ∧ α ρ ≠ 0 ∧ β ρ = lamV * α ρ) ∧
      (∀ τ, SameBlock W w τ → α τ ≠ 0 → β τ = lamV * α τ) ∧
      blockColorSubsum α β W w lamT = 0 ∧
      blockColorSubsum α β W w lamR = 0 ∧
      blockColorSubsum α β W w lamV ≠ 0 ∧
      partSum α W w = blockColorSubsum α β W w lamV) ∨
    (blockColorSubsum α β W w lamV = 0 ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamT * α τ) ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamR * α τ) ∧
      blockColorSubsum α β W w lamT ≠ 0 ∧
      blockColorSubsum α β W w lamR ≠ 0 ∧
      partSum α W w = blockColorSubsum α β W w lamT +
        blockColorSubsum α β W w lamR ∧
      partSum (residual α β lamT) W w =
        (lamR - lamT) * blockColorSubsum α β W w lamR) := by
  obtain ⟨lamW, hW⟩ := hP W hWcard
  obtain ⟨ξ, hξ⟩ := hVmin.1
  have hlam : lamV = lamW := lam_eq_of_subset hVW hV hW ξ hξ
  have hlocal : ∀ τ, partSum β W τ = lamV * partSum α W τ := by
    intro τ
    rw [hW τ, ← hlam]
  by_cases hVsupport : ∃ ρ, SameBlock W w ρ ∧ α ρ ≠ 0 ∧ β ρ = lamV * α ρ
  · obtain ⟨ρ, hρblock, hρα, hratioV⟩ := hVsupport
    have hpure := supported_eq_ratioV_of_vBlock_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hVW hρblock hρα hratioV
    have hnoT : ∀ τ, SameBlock W w τ → α τ ≠ 0 → β τ ≠ lamT * α τ := by
      intro τ hτblock hτα hratioT
      have hratioVτ := hpure τ hτblock hτα
      have hscalar : lamT = lamV :=
        mul_right_cancel₀ hτα (hratioT.symm.trans hratioVτ)
      exact hne hscalar
    have hnoR : ∀ τ, SameBlock W w τ → α τ ≠ 0 → β τ ≠ lamR * α τ := by
      intro τ hτblock hτα hratioR
      have hratioVτ := hpure τ hτblock hτα
      have hscalar : lamR = lamV :=
        mul_right_cancel₀ hτα (hratioR.symm.trans hratioVτ)
      exact hRneV hscalar
    have hsum := partSum_eq_blockColorSubsum_of_ratio hpure
    refine Or.inl ⟨⟨ρ, hρblock, hρα, hratioV⟩, hpure,
      blockColorSubsum_eq_zero_of_no_support hnoT,
      blockColorSubsum_eq_zero_of_no_support hnoR, ?_, hsum⟩
    rw [← hsum]
    exact hpart
  · right
    push Not at hVsupport
    have hcolors : ∀ τ, β τ = lamV * α τ ∨ β τ = lamT * α τ ∨
        β τ = lamR * α τ := by
      intro τ
      rcases ratio_eq_tripartite_scalar_of_tripartite_qSix
        hP hT hV hR hunique τ with hratioT | hratioV | hratioR
      · exact Or.inr (Or.inl hratioT)
      · exact Or.inl hratioV
      · exact Or.inr (Or.inr hratioR)
    obtain ⟨hCT, hCR, hrel, hsum⟩ := blockColorSubsums_ne_zero_of_rootFree
      hcolors hlocal hne.symm hRneV.symm hRneT hpart hVsupport
    obtain ⟨hTsupport, hRsupport⟩ := exists_both_otherRatios_of_rootFree_block
      hcolors hne.symm hRneV.symm hlocal hpart hVsupport
    refine ⟨blockColorSubsum_eq_zero_of_no_support hVsupport,
      hTsupport, hRsupport, hCT, hCR, hsum, ?_⟩
    calc
      partSum (residual α β lamT) W w =
          (lamV - lamT) * partSum α W w := by
        rw [partSum_residual, hlocal w, ← sub_mul]
      _ = (lamV - lamT) *
          (blockColorSubsum α β W w lamT +
            blockColorSubsum α β W w lamR) := by rw [hsum]
      _ = (lamR - lamT) * blockColorSubsum α β W w lamR := by
        linear_combination -hrel

/-- A supported `lamT` or `lamR` evaluation on a nonzero block containing `V`
selects the mixed branch of the source-zero-safe dichotomy.  In particular a
`lamR` evaluation gives the same conclusions previously requiring a
`lamT`-supported anchor. -/
theorem vBlock_mixed_of_otherEvaluation_qSix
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
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0)
    (hw : α w ≠ 0) (hratio : β w = lamT * α w ∨ β w = lamR * α w) :
    blockColorSubsum α β W w lamV = 0 ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamT * α τ) ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamR * α τ) ∧
      blockColorSubsum α β W w lamT ≠ 0 ∧
      blockColorSubsum α β W w lamR ≠ 0 ∧
      partSum α W w = blockColorSubsum α β W w lamT +
        blockColorSubsum α β W w lamR ∧
      partSum (residual α β lamT) W w =
        (lamR - lamT) * blockColorSubsum α β W w lamR := by
  rcases vBlock_colorDichotomy_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
    hunique hWcard hVW hpart with hpure | hmixed
  · obtain ⟨_hVsupport, hallV, _hCTzero, _hCRzero, _hCVne, _hsum⟩ := hpure
    have hratioV := hallV w (sameBlock_refl W w) hw
    rcases hratio with hratioT | hratioR
    · have hscalar : lamT = lamV := mul_right_cancel₀ hw (hratioT.symm.trans hratioV)
      exact (hne hscalar).elim
    · have hscalar : lamR = lamV := mul_right_cancel₀ hw (hratioR.symm.trans hratioV)
      exact (hRneV hscalar).elim
  · exact hmixed

/-- A zero double-coset residual cannot consist of just one nonzero
right-symmetrizer summand.  The second summand is explicitly different from
the first; this is a finite-sum argument with no reindexing involution. -/
theorem exists_different_residual_term_of_doubleCoset_eq_zero {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {lam : F} {U B : Finset (Fin m)}
    (σ τ ρ : Equiv.Perm (Fin m)) (η : blockSubgroup B τ)
    (hzero : (((toPermAlgebra (residual α β lam)) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ = 0)
    (hη : ((toPermAlgebra (residual α β lam)) * blockSymmetrizer F U σ).coeff
      (ρ * (η : Equiv.Perm (Fin m))⁻¹) ≠ 0) :
    ∃ κ : blockSubgroup B τ, κ ≠ η ∧
      ((toPermAlgebra (residual α β lam)) * blockSymmetrizer F U σ).coeff
        (ρ * (κ : Equiv.Perm (Fin m))⁻¹) ≠ 0 := by
  rw [Zpd.PaperM2.DoubleCosetCertificate.coeff_mul_blockSymmetrizer_at_element] at hzero
  by_contra hno
  push Not at hno
  have hsingle :
      (∑ κ : blockSubgroup B τ,
        ((toPermAlgebra (residual α β lam)) * blockSymmetrizer F U σ).coeff
          (ρ * (κ : Equiv.Perm (Fin m))⁻¹)) =
        ((toPermAlgebra (residual α β lam)) * blockSymmetrizer F U σ).coeff
          (ρ * (η : Equiv.Perm (Fin m))⁻¹) := by
    apply Finset.sum_eq_single η
    · intro κ _hκ hκne
      exact hno κ hκne
    · intro hηmem
      exact (hηmem (Finset.mem_univ η)).elim
  rw [hsingle] at hzero
  exact hη hzero

/-- **Cross-summand survival at `q = 6`.**  Suppose the full transported
`lamT`-residual vanishes and one `V`-geometric summand has nonzero source.
That summand has nonzero residual, so a different subgroup summand has
nonzero residual and source, with exactly one of the two residual colors.
The source-zero evaluation case is included: no ratio hypothesis is imposed
on either evaluation word. -/
theorem exists_different_source_term_of_residual_doubleCoset_eq_zero_of_vGeometry_qSix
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
    (B : Finset (Fin 12)) (σ τ ρ : Equiv.Perm (Fin 12))
    (η : blockSubgroup B τ)
    (hVsub : V ⊆ U.image ((ρ * (η : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹))
    (hsource : ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
      (ρ * (η : Equiv.Perm (Fin 12))⁻¹) ≠ 0)
    (hzero : (((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ) *
      blockSymmetrizer F B τ).coeff ρ = 0) :
    ∃ κ : blockSubgroup B τ, κ ≠ η ∧
      ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff
        (ρ * (κ : Equiv.Perm (Fin 12))⁻¹) ≠ 0 ∧
      (V ⊆ U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹) ∨
        (T ∪ V)ᶜ ⊆ U.image ((ρ * (κ : Equiv.Perm (Fin 12))⁻¹) * σ⁻¹)) := by
  have hres : ((toPermAlgebra (residual α β lamT)) * blockSymmetrizer F U σ).coeff
      (ρ * (η : Equiv.Perm (Fin 12))⁻¹) ≠ 0 :=
    (residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_otherColor_qSix
      hP hTmin hVmin hRmin hVcard hRcard hT hV hR hne hRneT hunique hU σ
        (ρ * (η : Equiv.Perm (Fin 12))⁻¹)).mpr ⟨hsource, Or.inl hVsub⟩
  obtain ⟨κ, hκne, hκres⟩ := exists_different_residual_term_of_doubleCoset_eq_zero
    σ τ ρ η hzero hres
  have hnormal :=
    (residual_coeff_mul_blockSymmetrizer_ne_zero_iff_source_and_otherColor_qSix
      hP hTmin hVmin hRmin hVcard hRcard hT hV hR hne hRneT hunique hU σ
        (ρ * (κ : Equiv.Perm (Fin 12))⁻¹)).mp hκres
  exact ⟨κ, hκne, hnormal⟩

end Zpd.PaperM2.Q6SourceZeroCrossColor
