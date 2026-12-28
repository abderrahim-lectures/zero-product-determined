import Research.Zpd.PaperNullstellensatzM2MixedDisconnection
import Research.Zpd.PaperNullstellensatzM2ScalarCocycle
import Research.Zpd.PaperNullstellensatzM2TopExpansion

/-!
# Cross-support consequences of the uniform-target branch

The target and residual cannot detect the same allowed partition.  Moreover,
a target-support word and a residual-support word have no common allowed
isolating partition.  Both statements are unconditional consequences of the
normalized configuration and the absence of target-minimal four-sets.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.UniformTarget

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.TargetIncidence
open Zpd.PaperM2.CubeFiltration

universe u

variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- In the uniform-target branch, no allowed partition is detected by both
the target and the residual at the nonzero target scalar. -/
theorem not_detected_target_and_residual
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {U : Finset (Fin 10)} (hU : U.card < 7) :
    ¬ (Detected β U ∧ Detected (residual α β mu) U) := by
  obtain ⟨_hAmin, _hAcard, hTmin, hTcard, _hAzero, hT, hmu, _hinter⟩ :=
    hconfig
  have hKβ : LowMarginKernel β 4 := lowMarginKernel_target_of_partitionProp hP hK
  have hxor := detected_source_iff_target_xor_residual
    hP hKβ hno hTmin hTcard hT hmu hU
  rintro ⟨hβdet, hγdet⟩
  have hαdet : Detected α U := detected_source_of_detected_target hP hU hβdet
  rcases hxor.mp hαdet with ⟨_, hnotγ⟩ | ⟨_, hnotβ⟩
  · exact hnotγ hγdet
  · exact hnotβ hβdet

/-- A target-support word and a residual-support word cannot be simultaneously
isolated by an allowed partition.  Such a partition would transport the
nonzero target ratio to the residual-support word, forcing its residual
coefficient to vanish. -/
theorem not_common_isolates_of_target_residual_support
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {σ τ : Equiv.Perm (Fin 10)} (hσ : β σ ≠ 0)
    (hτ : residual α β mu τ ≠ 0)
    {U : Finset (Fin 10)} (hU : U.card < 7) :
    ¬ (Isolates U σ ∧ Isolates U τ) := by
  obtain ⟨_hAmin, _hAcard, hTmin, hTcard, _hAzero, hT, hmu, _hinter⟩ :=
    hconfig
  have hKβ : LowMarginKernel β 4 := lowMarginKernel_target_of_partitionProp hP hK
  have hβσ : β σ = mu * α σ :=
    apply_eq_of_target_apply_ne_zero_of_no_target_four
      hP hKβ hno hTmin hTcard hT hmu hσ
  have hασ : α σ ≠ 0 := by
    intro hzero
    have hβzero := Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hzero
    exact hσ hβzero
  intro hcommon
  have hβτ : β τ = mu * α τ :=
    Zpd.PaperM2.ScalarCocycle.coeff_eq_of_common_isolates
      hP hU hcommon.1 hcommon.2 hασ hβσ
  apply hτ
  exact sub_eq_zero.mpr hβτ

/-- At a nonzero support word of one cube in a top expansion, all other
cube indices with different slot keys vanish. -/
lemma apply_topExpansion_of_topCube_ne_zero {q : ℕ}
    {γ : Equiv.Perm (Fin (2 * q)) → F}
    {B : Finset (Equiv.Perm (Fin (2 * q)))}
    {a : {w // w ∈ B} → F}
    (hγ : γ = ∑ w, a w • topCube (F := F) w.val)
    (hunique : ∀ w ∈ B, ∀ v ∈ B, slotKey w = slotKey v → w = v)
    (w : {w // w ∈ B}) (σ : Equiv.Perm (Fin (2 * q)))
    (hσ : topCube (F := F) w.val σ ≠ 0) :
    γ σ = a w * topCube (F := F) w.val σ := by
  rw [hγ, Finset.sum_apply]
  rw [Finset.sum_eq_single w]
  · rfl
  · intro v _hv hne
    have hzero : topCube (F := F) v.val σ = 0 := by
      by_contra hvne
      apply hne
      apply Subtype.ext
      exact hunique v.val v.property w.val w.property
        ((slotKey_eq_of_topCube_ne_zero (F := F) v.val σ hvne).symm.trans
          (slotKey_eq_of_topCube_ne_zero (F := F) w.val σ hσ))
    simp only [Pi.smul_apply, smul_eq_mul, hzero, mul_zero]
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

/-- A nonzero top-low-margin vector contains the full support of one standard
cube from its canonical triangular expansion. -/
theorem exists_topCube_support_of_ne_zero {q : ℕ}
    {γ : Equiv.Perm (Fin (2 * q)) → F}
    (hker : LowMarginalKernel γ) (hγ : γ ≠ 0) :
    ∃ w : TopBase q, ∀ σ, topCube (F := F) w.val σ ≠ 0 → γ σ ≠ 0 := by
  obtain ⟨a, hγexp⟩ := exists_topExpansion_of_lowMarginalKernel hker
  have ha : ∃ w, a w ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hγ
    rw [hγexp]
    simp only [hno, zero_smul, Finset.sum_const_zero]
  obtain ⟨w, haw⟩ := ha
  refine ⟨w, ?_⟩
  intro σ hσ
  rw [apply_topExpansion_of_topCube_ne_zero hγexp
    (fun x hx y hy hxy => eq_of_mem_topBases_of_slotKey_eq hx hy hxy) w σ hσ]
  exact mul_ne_zero haw hσ

/-- The finite combinatorial input needed to close the uniform-target branch.
Every standard depth-five cube contained in the target run class must have a
word sharing an allowed isolating partition with each residual-pattern word. -/
def TopCubeSeparatorCertificate (F : Type u) [Field F] (A T : Finset (Fin 10)) : Prop :=
  ∀ w : TopBase 5,
    (∀ σ, topCube (F := F) w.val σ ≠ 0 →
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0) →
    ∀ τ : Equiv.Perm (Fin 10),
      runCoverBound τ T = 7 → oddGapCount T τ = 1 →
      runCoverBound τ Tᶜ = 7 → oddGapCount Tᶜ τ = 1 →
      ∃ (σ : Equiv.Perm (Fin 10)) (U : Finset (Fin 10)),
        topCube (F := F) w.val σ ≠ 0 ∧ U.card < 7 ∧
          Isolates U σ ∧ Isolates U τ

/-- Every target-support word has the maximal run-cover cost and no odd
staircase gap on the normalized zero-scalar four-set. -/
theorem target_support_run_pattern
    (hP : PartitionProp α β 7)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    {σ : Equiv.Perm (Fin 10)} (hσ : β σ ≠ 0) :
    runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 := by
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ :=
    hconfig
  have hA : ∀ ρ, partSum β A ρ = 0 * partSum α A ρ := by
    intro ρ
    rw [hAzero ρ, zero_mul]
  have hres : residual α β 0 σ ≠ 0 := by
    change β σ - 0 * α σ ≠ 0
    simpa only [zero_mul, sub_zero] using hσ
  have hge : 7 ≤ runCoverBound σ A :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hAmin.1 hA hres
  have hle := runCoverBound_le_parity σ A
  rw [hAcard] at hle
  have hbound : runCoverBound σ A = 7 := by omega
  refine ⟨hbound, ?_⟩
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount σ A
  rw [hbound, hAcard] at hid
  have hodd : oddGapCount A σ = 0 := by omega
  exact hodd

/-- Every residual-support word has maximal run-cover cost and exactly one
odd staircase gap on both the balanced set and its complement. -/
theorem residual_support_run_pattern
    (hP : PartitionProp α β 7)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    {τ : Equiv.Perm (Fin 10)} (hτ : residual α β mu τ ≠ 0) :
    runCoverBound τ T = 7 ∧ oddGapCount T τ = 1 ∧
      runCoverBound τ Tᶜ = 7 ∧ oddGapCount Tᶜ τ = 1 := by
  obtain ⟨_hAmin, _hAcard, hTmin, hTcard, _hAzero, hT, _hmu, _hinter⟩ :=
    hconfig
  have hge : 7 ≤ runCoverBound τ T :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTmin.1 hT hτ
  have hle := runCoverBound_le_parity τ T
  rw [hTcard] at hle
  have hbound : runCoverBound τ T = 7 := by omega
  have hodd : oddGapCount T τ = 1 := by
    have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ T
    rw [hbound, hTcard] at hid
    have hfinal : oddGapCount T τ = 1 := by omega
    exact hfinal
  have hCdet : Detected α Tᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
  have hCcard : Tᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  obtain ⟨lamC, hC⟩ := hP Tᶜ (by rw [hCcard]; exact of_decide_eq_true rfl)
  have hTCscalar : mu = lamC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected_balanced
      (q := 5) hTcard hTmin.1
        (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
        hT hC
  have hτC : residual α β lamC τ ≠ 0 := by
    rw [← hTCscalar]
    exact hτ
  have hCge : 7 ≤ runCoverBound τ Tᶜ :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hCdet hC hτC
  have hCle := runCoverBound_le_parity τ Tᶜ
  rw [hCcard] at hCle
  have hCbound : runCoverBound τ Tᶜ = 7 := by omega
  refine ⟨hbound, hodd, hCbound, ?_⟩
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ Tᶜ
  rw [hCbound, hCcard] at hid
  have hfinal : oddGapCount Tᶜ τ = 1 := by omega
  exact hfinal

/-- The cube-separator certificate rules out the entire uniform-target branch.
The finite certificate is independent of the coefficient field. -/
theorem false_of_uniform_target_of_topCubeSeparatorCertificate
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    (hcert : TopCubeSeparatorCertificate F A T) : False := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ := hconfig
  have hKβ : LowMarginKernel β 4 := lowMarginKernel_target_of_partitionProp hP hK
  have hKβfive : LowMarginKernel β 5 :=
    lowMarginKernel_target_five_of_no_target_four hKβ hno
  obtain ⟨hβne, hγne⟩ := target_and_residual_ne_zero_of_zeroFourFiveConfigurationAt
    ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩
  obtain ⟨w, hw⟩ := exists_topCube_support_of_ne_zero (q := 5) hKβfive hβne
  obtain ⟨τ, hτ⟩ : ∃ τ, residual α β mu τ ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hγne
    funext τ
    exact hn τ
  have htarget : ∀ σ, topCube (F := F) w.val σ ≠ 0 →
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 := by
    intro σ hσ
    exact target_support_run_pattern hP
      ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ (hw σ hσ)
  obtain ⟨hTbound, hTodd, hTCbound, hTCodd⟩ := residual_support_run_pattern hP
    ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ hτ
  obtain ⟨σ, U, hσcube, hU, hσisol, hτisol⟩ :=
    hcert w htarget τ hTbound hTodd hTCbound hTCodd
  exact not_common_isolates_of_target_residual_support hP hK
    ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩
    hno (hw σ hσcube) hτ hU ⟨hσisol, hτisol⟩


end Zpd.PaperM2.UniformTarget
