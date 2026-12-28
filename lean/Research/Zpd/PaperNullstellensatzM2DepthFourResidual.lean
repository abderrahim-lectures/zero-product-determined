import Research.Zpd.PaperNullstellensatzM2DepthFourLower
import Research.Zpd.PaperNullstellensatzM2ResidualRunCover
import Research.Zpd.PaperNullstellensatzM2RunGap
import Research.Zpd.PaperNullstellensatzM2TranspositionSync

/-!
# The depth-four partition property at `q = 5`

A minimal detected four-set has a detecting block whose odd-gap count is at
least two.  The run-cover identity therefore gives an allowed isolating cover
for a support word in that block.  Subtracting the corresponding local scalar
kills that support word and gives a residual with strictly smaller support.
This is a support-reduction theorem; no reversed partition-proportionality or
full depth-four property is asserted here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourLower

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

variable {F : Type*} [Field F]

/-- A minimal detected four-set on ten labels has a support word in one of its
detecting blocks with an allowed run-cover bound. -/
lemma exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
    {α : Equiv.Perm (Fin 10) → F} {A : Finset (Fin 10)}
    (hAcard : A.card = 4) (hAmin : MinimalDetected α A) :
    ∃ τ : Equiv.Perm (Fin 10), α τ ≠ 0 ∧ runCoverBound τ A < 7 := by
  have hminErase : ∀ a ∈ A, ¬ Detected α (A.erase a) :=
    Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hAmin
  obtain ⟨σ, hsum, _hsucc, hmass⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_detectingBlock_succ_ne_zero
      hAmin.1 hminErase
  have hsum' : (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock A σ τ), α τ) ≠ 0 := by
    simpa only [partSum] using hsum
  obtain ⟨τ, hτmem, hτne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum'
  have hτsame : SameBlock A σ τ := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hτmem
  have hoddEq : oddGapCount A σ = oddGapCount A τ := by
    unfold oddGapCount
    rw [Zpd.PaperM2.ComplementBoundary.gapVector_congr_of_sameBlock hτsame]
  have hoddLarge : 2 ≤ oddGapCount A τ := by
    rw [← hoddEq]
    rw [hAcard] at hmass
    exact by omega
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ A
  rw [hAcard] at hid
  have hbound : runCoverBound τ A < 7 := by omega
  exact ⟨τ, hτne, hbound⟩


/-- Residual support is contained in source support, and a source support word
where the residual vanishes witnesses strict containment. -/
lemma coeffSupport_residual_ssubset_of_apply_eq_zero
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {lam : F} {τ : Equiv.Perm (Fin 10)} (hτ : α τ ≠ 0)
    (hzero : residual α β lam τ = 0) :
    coeffSupport (residual α β lam) ⊂ coeffSupport α := by
  have hsub : coeffSupport (residual α β lam) ⊆ coeffSupport α := by
    intro σ hσ
    have hγne : residual α β lam σ ≠ 0 :=
      (Finset.mem_filter.mp hσ).2
    have hαne : α σ ≠ 0 := by
      intro hαzero
      have hβzero : β σ = 0 :=
        Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
          (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hαzero
      apply hγne
      change β σ - lam * α σ = 0
      rw [hαzero, hβzero, mul_zero, sub_zero]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hαne⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, ?_⟩
  intro heq
  have hτγ : τ ∈ coeffSupport (residual α β lam) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩
  exact (Finset.mem_filter.mp hτγ).2 hzero

/-- The local scalar at a minimal detected four-set kills a genuine source
support word in the residual. -/
lemma exists_support_residual_eq_zero_of_minimalDetected_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {A : Finset (Fin 10)} (hAcard : A.card = 4)
    (hAmin : MinimalDetected α A) {lam : F}
    (hA : ∀ σ, partSum β A σ = lam * partSum α A σ) :
    ∃ τ : Equiv.Perm (Fin 10), α τ ≠ 0 ∧ residual α β lam τ = 0 := by
  obtain ⟨τ, hτne, hτbound⟩ :=
    exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four hAcard hAmin
  have hzero : residual α β lam τ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hAmin.1 hA hτbound
  exact ⟨τ, hτne, hzero⟩

/-- Subtracting the local scalar at a minimal detected four-set strictly
reduces the coefficient support. -/
theorem coeffSupport_residual_ssubset_of_minimalDetected_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {A : Finset (Fin 10)} (hAcard : A.card = 4)
    (hAmin : MinimalDetected α A) {lam : F}
    (hA : ∀ σ, partSum β A σ = lam * partSum α A σ) :
    coeffSupport (residual α β lam) ⊂ coeffSupport α := by
  obtain ⟨τ, hτne, hzero⟩ :=
    exists_support_residual_eq_zero_of_minimalDetected_card_four
      hP hAcard hAmin hA
  exact coeffSupport_residual_ssubset_of_apply_eq_zero hP hτne hzero

end Zpd.PaperM2.DepthFourLower
