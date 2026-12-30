import Research.Zpd.PaperNullstellensatzM2BalancedZeroTotalInduction
import Research.Zpd.PaperNullstellensatzM2TwoColorResidual
import Research.Zpd.PaperNullstellensatzM2RatioFiberCoherence
import Research.Zpd.PaperNullstellensatzM2Q6EqualityGeometry

/- Arithmetic certificates are named and have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Proper-support scalars and balanced split-two geometry

This module isolates three general tools for the large proper-support branch
of `BalancedZeroTotalInduction`.

* A source-support word omitted by the target gives an inclusion-minimal
  detected set of scalar zero.  A nonzero target coefficient likewise gives an
  inclusion-minimal detected set of nonzero scalar.  Unlike the older
  ten-label versions, the proofs here work throughout the source range.
* At an arbitrary even boundary, unequal scalars on a detected four-set `A`
  and a minimal balanced set `T` force `A` to meet both `T` and its complement
  in exactly two labels.  The second intersection is essential: using only
  the first inequality would leave intersection zero, one, or two.
* At exact sixteen-word target support, sharp endpoint isolation gives a
  four-set which is minimal detected in both vectors and has nonzero local
  scalar.  This strengthens the strict `< 16` base case to an explicit normal
  form at the first remaining endpoint; it is not a proof of that case.

The canonical detection convention is used literally:
`Detected α U := ∃ σ, partSum α U σ ≠ 0`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.BalancedProperSupport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- General source-range form of the zero-scalar proper-support witness.
An omitted target-support word is isolated by an allowed partition, whose
scalar must be zero; minimal refinement preserves that scalar. -/
theorem exists_minimalDetected_scalar_eq_zero_of_proper_support_general
    {m d : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hproper : wordSupport β ⊂ wordSupport α) :
    ∃ (T : Finset (Fin m)) (lam : F), MinimalDetected α T ∧ T.card < d ∧
      (∀ σ, partSum β T σ = lam * partSum α T σ) ∧ lam = 0 := by
  have hnotSubset : ¬ wordSupport α ⊆ wordSupport β := hproper.2
  obtain ⟨σ, hσα, hσβ⟩ := Finset.not_subset.mp hnotSubset
  have hασ : α σ ≠ 0 := mem_wordSupport.mp hσα
  have hβσ : β σ = 0 := by
    by_contra hne
    exact hσβ (mem_wordSupport.mpr hne)
  obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
  have hUallowed : U.card < d := by
    rw [hUcard]
    omega; done
  have hUdet : Detected α U := detected_of_isolates hUisol hασ
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hlamU : lamU = 0 := by
    have hcoeff := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol,
      hβσ] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_right hασ
  obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
  have hTallowed : T.card < d :=
    lt_of_le_of_lt (Finset.card_le_card hTU) hUallowed
  obtain ⟨lamT, hT⟩ := hP T hTallowed
  obtain ⟨τ, hτ⟩ := hTmin.1
  have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU τ hτ
  exact ⟨T, lamT, hTmin, hTallowed, hT, hlam.trans hlamU⟩

/-- A nonzero target supplies an inclusion-minimal source-detected set whose
local partition scalar is nonzero, throughout the source range. -/
theorem exists_minimalDetected_scalar_ne_zero_of_target_ne_zero_general
    {m d : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hβ : β ≠ 0) :
    ∃ (T : Finset (Fin m)) (lam : F), MinimalDetected α T ∧ T.card < d ∧
      (∀ σ, partSum β T σ = lam * partSum α T σ) ∧ lam ≠ 0 := by
  have hex : ∃ σ, β σ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hβ
    funext σ
    exact hno σ
  obtain ⟨σ, hβσ⟩ := hex
  have hασ : α σ ≠ 0 := by
    intro hzero
    exact hβσ (Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      hd hsource hP hzero)
  obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
  have hUallowed : U.card < d := by
    rw [hUcard]
    omega; done
  have hUdet : Detected α U := detected_of_isolates hUisol hασ
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hlamU : lamU ≠ 0 := by
    intro hzero
    have hcoeff := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol,
      hzero, zero_mul] at hcoeff
    exact hβσ hcoeff
  obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
  have hTallowed : T.card < d :=
    lt_of_le_of_lt (Finset.card_le_card hTU) hUallowed
  obtain ⟨lamT, hT⟩ := hP T hTallowed
  obtain ⟨τ, hτ⟩ := hTmin.1
  have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU τ hτ
  exact ⟨T, lamT, hTmin, hTallowed, hT, hlam ▸ hlamU⟩

/-- **Arbitrary-boundary balanced split-two theorem.**  Unequal scalars on a
detected four-set `A` and a minimal balanced set `T` force split-two incidence
with both `T` and `Tᶜ`.  Applying the scalar-gap inequality only to `T` gives
`|A ∩ T| ≤ 2`; applying it also to `Tᶜ` gives the reverse inequality through
`|A ∩ T| + |A ∩ Tᶜ| = 4`. -/
theorem card_inter_eq_two_of_scalar_ne_of_minimalDetected_balanced
    {q : ℕ} (hq : 3 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A T : Finset (Fin (2 * q))}
    (hAdet : Detected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = q) {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    (A ∩ T).card = 2 ∧ (A ∩ Tᶜ).card = 2 := by
  have hCdet : Detected α Tᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
  have hCcard : Tᶜ.card = q := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
    omega; done
  have hCallowed : Tᶜ.card < q + 2 := by omega; done
  obtain ⟨lamC, hC⟩ := hP Tᶜ hCallowed
  have hTC : lamT = lamC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected_balanced
      hTcard hTmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
      hT hC
  have hneC : lamA ≠ lamC := by
    intro heq
    exact hne (heq.trans hTC.symm)
  have hgapT := Zpd.PaperM2.EvenBoundary.inter_card_add_two_le_of_scalars_ne_even
    hP hAdet hTmin.1 hA hT hne hTcard
  have hgapC := Zpd.PaperM2.EvenBoundary.inter_card_add_two_le_of_scalars_ne_even
    hP hAdet hCdet hA hC hneC hCcard
  rw [hAcard] at hgapT hgapC
  have hsplit := Finset.card_sdiff_add_card_inter A T
  rw [Finset.sdiff_eq_inter_compl, hAcard] at hsplit
  have hfinal : (A ∩ T).card = 2 ∧ (A ∩ Tᶜ).card = 2 := by
    omega; done
  exact hfinal

/-- **Sharp sixteen-word target endpoint.**  A depth-four partition target
with exactly sixteen support words has a four-set which is minimal detected
in both target and source.  Its local scalar is nonzero, and sharp isolation
gives an actual target coefficient as the block sum. -/
theorem exists_twoSided_minimal_four_of_target_support_eq_sixteen
    {m d : ℕ} (hd : 4 < d) {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport β).card = 16) :
    ∃ (U : Finset (Fin m)) (τ : Equiv.Perm (Fin m)) (lam : F),
      MinimalDetected α U ∧ MinimalDetected β U ∧ U.card = 4 ∧
      (∀ σ, partSum β U σ = lam * partSum α U σ) ∧ lam ≠ 0 ∧
      τ ∈ wordSupport β ∧ IsolatesIn (wordSupport β) U τ ∧
      partSum β U τ = β τ := by
  have hnonempty : (wordSupport β).Nonempty := by
    apply Finset.card_pos.mp
    omega; done
  obtain ⟨σ, hσ⟩ := hnonempty
  have hβ : β ≠ 0 := by
    intro hzero
    have hσzero : β σ = 0 := by
      rw [hzero]
      rfl
    exact (mem_wordSupport.mp hσ) hσzero
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperSupportBase.lowMarginKernel_target_of_partitionProp
      (Nat.le_of_lt hd) hP hK
  obtain ⟨U, τ, hUcard, hτmem, hisol, hpart, hUminβ⟩ :=
    Zpd.PaperM2.RatioFiberCoherence.exists_sharp_minimalDetected_of_support_card_eq_sixteen
      hKβ hcard
  have hUallowed : U.card < d := by omega; done
  obtain ⟨lam, hU⟩ := hP U hUallowed
  have hUdetα : Detected α U := by
    obtain ⟨ρ, hρ⟩ := hUminβ.1
    refine ⟨ρ, ?_⟩
    intro hzero
    apply hρ
    rw [hU ρ, hzero, mul_zero]
  have hUminα : MinimalDetected α U := by
    refine ⟨hUdetα, ?_⟩
    intro V hVU hVdet
    obtain ⟨ρ, hρ⟩ := hVdet
    have hVcard : V.card < 4 := by
      rw [← hUcard]
      exact Finset.card_lt_card hVU
    exact hρ (hK V hVcard ρ)
  have hlam : lam ≠ 0 := by
    intro hzero
    obtain ⟨ρ, hρ⟩ := hUminβ.1
    apply hρ
    rw [hU ρ, hzero, zero_mul]
  exact ⟨U, τ, lam, hUminα, hUminβ, hUcard, hU, hlam,
    hτmem, hisol, hpart⟩

/-- At the sixteen-word target endpoint, the isolated two-sided minimal
four-set either has the balanced scalar or satisfies the arbitrary-boundary
split-two alternative. -/
theorem scalar_eq_or_splitTwo_of_target_support_eq_sixteen
    {q : ℕ} (hq : 3 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport β).card = 16) {T : Finset (Fin (2 * q))}
    (hTmin : MinimalDetected α T) (hTcard : T.card = q) {lamT : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) :
    ∃ (A : Finset (Fin (2 * q))) (lamA : F),
      MinimalDetected α A ∧ MinimalDetected β A ∧ A.card = 4 ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧ lamA ≠ 0 ∧
      (lamA = lamT ∨ ((A ∩ T).card = 2 ∧ (A ∩ Tᶜ).card = 2)) := by
  have hd : 4 < q + 2 := by omega; done
  obtain ⟨A, τ, lamA, hAmin, hAminβ, hAcard, hA, hlamA,
    _hτ, _hisol, _hpart⟩ :=
    exists_twoSided_minimal_four_of_target_support_eq_sixteen hd hP hK hcard
  by_cases heq : lamA = lamT
  · exact ⟨A, lamA, hAmin, hAminβ, hAcard, hA, hlamA, Or.inl heq⟩
  · have hsplit := card_inter_eq_two_of_scalar_ne_of_minimalDetected_balanced
      hq hP hAmin.1 hTmin hAcard hTcard hA hT heq
    exact ⟨A, lamA, hAmin, hAminβ, hAcard, hA, hlamA, Or.inr hsplit⟩

end Zpd.PaperM2.BalancedProperSupport


namespace Zpd.PaperM2.BalancedProperSupport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- Scalar multiplication commutes with a staircase block sum. -/
lemma partSum_smul_local {m : ℕ} (c : F) (δ : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (c • δ) U σ = c * partSum δ U σ := by
  unfold partSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _hτ
  rfl

/-- Minimality descends along a nonzero scalar multiple.  This small interface
avoids repeating the same block-sum calculation for the two color residuals. -/
theorem minimalDetected_of_eq_smul {m : ℕ}
    {γ δ : Equiv.Perm (Fin m) → F} {c : F} (hc : c ≠ 0)
    (hγ : γ = c • δ) {T : Finset (Fin m)}
    (hmin : MinimalDetected γ T) : MinimalDetected δ T := by
  constructor
  · obtain ⟨σ, hσ⟩ := hmin.1
    refine ⟨σ, ?_⟩
    intro hzero
    apply hσ
    rw [hγ, partSum_smul_local, hzero, mul_zero]
  · intro S hST hSdet
    apply hmin.2 S hST
    obtain ⟨σ, hσ⟩ := hSdet
    refine ⟨σ, ?_⟩
    rw [hγ, partSum_smul_local]
    exact mul_ne_zero hc hσ

/-- **Two-color proper-support normal form.**  With pointwise ratios only
`0` and `μ`, both color vectors are nonzero zero-total residuals.  Their
supports are disjoint, and exponential isolation therefore forces at least
thirty-two source-support words. -/
theorem thirtyTwo_le_wordSupport_source_of_twoColor_zero_total_proper
    {m d : ℕ} (hd : 2 ≤ d) (_hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (ht : 4 ≤ d) {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) (hK : LowMarginKernel α 4)
    (lam : Equiv.Perm (Fin m) → F) {mu : F}
    (hpoint : ∀ σ, β σ = lam σ * α σ)
    (hcolors : ∀ σ, lam σ = 0 ∨ lam σ = mu) (hmu : mu ≠ 0)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hproper : wordSupport β ⊂ wordSupport α) (hβ : β ≠ 0) :
    (∑ σ, colorVector α lam 0 σ) = 0 ∧
      (∑ σ, colorVector α lam mu σ) = 0 ∧
      32 ≤ (wordSupport α).card := by
  have hzeroMu : (0 : F) ≠ mu := Ne.symm hmu
  obtain ⟨hsum0, hsumMu, hres0, hresMu, hP0, hPMu⟩ :=
    twoColor_residual_decomposition lam hP hpoint hcolors hzeroMu hsumα hsumβ
  have hnotSubset : ¬ wordSupport α ⊆ wordSupport β := hproper.2
  obtain ⟨σ, hσα, hσβ⟩ := Finset.not_subset.mp hnotSubset
  have hασ : α σ ≠ 0 := mem_wordSupport.mp hσα
  have hβσ : β σ = 0 := by
    by_contra hne
    exact hσβ (mem_wordSupport.mpr hne)
  have hlσ : lam σ = 0 := by
    have heq := hpoint σ
    rw [hβσ] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right hασ
  have hC0σ : colorVector α lam 0 σ ≠ 0 := by
    simp only [colorVector, hlσ, ↓reduceIte]
    exact hασ
  have hC0 : colorVector α lam 0 ≠ 0 := by
    intro hzero
    exact hC0σ (congrFun hzero σ)
  have hβex : ∃ τ, β τ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hβ
    funext τ
    exact hno τ
  obtain ⟨τ, hβτ⟩ := hβex
  have hατ : α τ ≠ 0 := by
    intro hzero
    exact hβτ (Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      hd hsource hP hzero)
  have hlτ : lam τ = mu := by
    rcases hcolors τ with hzero | hmuτ
    · have hβzero : β τ = 0 := by
        rw [hpoint τ, hzero, zero_mul]
      exact (hβτ hβzero).elim
    · exact hmuτ
  have hCMuτ : colorVector α lam mu τ ≠ 0 := by
    simp only [colorVector, hlτ, ↓reduceIte]
    exact hατ
  have hCMu : colorVector α lam mu ≠ 0 := by
    intro hzero
    exact hCMuτ (congrFun hzero τ)
  have hKres0 : LowMarginKernel (residual α β mu) 4 :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK mu
  have hKresMu : LowMarginKernel (residual α β 0) 4 :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK 0
  have hKC0 : LowMarginKernel (colorVector α lam 0) 4 := by
    intro U hU ρ
    have hz := hKres0 U hU ρ
    rw [hres0, partSum_smul_local] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hzeroMu)
  have hKCMu : LowMarginKernel (colorVector α lam mu) 4 := by
    intro U hU ρ
    have hz := hKresMu U hU ρ
    rw [hresMu, partSum_smul_local] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmu)
  have hcard0 : 16 ≤ (wordSupport (colorVector α lam 0)).card := by
    have hb := two_pow_le_support_card_of_partSum_eq_zero hC0 4 hKC0
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rwa [hpow] at hb
  have hcardMu : 16 ≤ (wordSupport (colorVector α lam mu)).card := by
    have hb := two_pow_le_support_card_of_partSum_eq_zero hCMu 4 hKCMu
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rwa [hpow] at hb
  have hdisj : Disjoint (wordSupport (colorVector α lam 0))
      (wordSupport (colorVector α lam mu)) := by
    rw [Finset.disjoint_left]
    intro ρ hρ0 hρMu
    have hne0 := mem_wordSupport.mp hρ0
    have hneMu := mem_wordSupport.mp hρMu
    have hl0 : lam ρ = 0 := by
      by_contra hne
      apply hne0
      simp only [colorVector, hne, ↓reduceIte]
    have hlMu : lam ρ = mu := by
      by_contra hne
      apply hneMu
      simp only [colorVector, hne, ↓reduceIte]
    exact hzeroMu (hl0.symm.trans hlMu)
  have hsub0 : wordSupport (colorVector α lam 0) ⊆ wordSupport α := by
    intro ρ hρ
    apply mem_wordSupport.mpr
    intro hzero
    apply (mem_wordSupport.mp hρ)
    simp only [colorVector, hzero, ite_self]
  have hsubMu : wordSupport (colorVector α lam mu) ⊆ wordSupport α := by
    intro ρ hρ
    apply mem_wordSupport.mpr
    intro hzero
    apply (mem_wordSupport.mp hρ)
    simp only [colorVector, hzero, ite_self]
  have hunion : wordSupport (colorVector α lam 0) ∪
      wordSupport (colorVector α lam mu) ⊆ wordSupport α :=
    Finset.union_subset hsub0 hsubMu
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hfinal : 32 ≤ (wordSupport α).card := by
    omega; done
  exact ⟨hsum0, hsumMu, hfinal⟩

/-- At a balanced minimal witness in the two-color case, the local scalar is
one of the two colors.  The corresponding color vector is itself minimal
balanced and zero-total. -/
theorem exists_minimal_balanced_colorVector_of_twoColor
    {q : ℕ} (_hq : 3 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (lam : Equiv.Perm (Fin (2 * q)) → F) {mu : F}
    (hpoint : ∀ σ, β σ = lam σ * α σ)
    (hcolors : ∀ σ, lam σ = 0 ∨ lam σ = mu) (hmu : mu ≠ 0)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    {T : Finset (Fin (2 * q))} (hTmin : MinimalDetected α T)
    (hTcard : T.card = q) {lamT : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) :
    ∃ a : F, (a = 0 ∨ a = mu) ∧
      MinimalDetected (colorVector α lam a) T ∧
      (∑ σ, colorVector α lam a σ) = 0 := by
  have hzeroMu : (0 : F) ≠ mu := Ne.symm hmu
  obtain ⟨hsum0, hsumMu, hres0, hresMu, _hP0, _hPMu⟩ :=
    twoColor_residual_decomposition lam hP hpoint hcolors hzeroMu hsumα hsumβ
  obtain ⟨σ, hTisol, _hCisol, hTne, _hCne⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_isolates_compl_of_minimalDetected_balanced
      hTcard hTmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
  have hασ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTne
    exact hTne
  have hβσ : β σ = lamT * α σ := by
    have heq := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at heq
    exact heq
  have hlσ : lam σ = lamT := by
    apply mul_right_cancel₀ hασ
    rw [← hβσ, hpoint σ]
  have hTcolors : lamT = 0 ∨ lamT = mu := by
    rw [← hlσ]
    exact hcolors σ
  have hTallowed : T.card < q + 2 := by omega; done
  rcases hTcolors with hTzero | hTmu
  · have hresMin : MinimalDetected (residual α β mu) T :=
      Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
        hP hTmin hTallowed hT (by rw [hTzero]; exact hzeroMu)
    have hCmin : MinimalDetected (colorVector α lam 0) T := by
      apply minimalDetected_of_eq_smul (sub_ne_zero.mpr hzeroMu) hres0 hresMin
    exact ⟨0, Or.inl rfl, hCmin, hsum0⟩
  · have hresMin : MinimalDetected (residual α β 0) T :=
      Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
        hP hTmin hTallowed hT (by rw [hTmu]; exact hmu)
    have hCmin : MinimalDetected (colorVector α lam mu) T := by
      apply minimalDetected_of_eq_smul (sub_ne_zero.mpr hmu) hresMu hresMin
    exact ⟨mu, Or.inr rfl, hCmin, hsumMu⟩

end Zpd.PaperM2.BalancedProperSupport
