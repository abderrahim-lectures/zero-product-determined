import Research.Zpd.PaperNullstellensatzM2Q6RatioFibers
import Research.Zpd.PaperNullstellensatzM2GenericCombination
import Research.Zpd.PaperNullstellensatzM2MinimalFourEquality

set_option linter.unusedTactic false

/-!
# Generic two-way normalization of a partition pair

Over an infinite field, a scalar combination `β + c • α` can avoid the
finite set of ratios at which a nonzero source block sum cancels.  The same
choice avoids every pointwise cancellation.  Consequently the combination
has exactly the source support and detected sets, and partition
proportionality holds in both directions.

At the `(d,m) = (8,12)` boundary this preserves the low-margin and uniform
minimal-four hypotheses.  Thus a counterexample in the tripartite branch can
be normalized to a two-way partition pair without changing its support or
minimal detected geometry.  This is a normal form, not an exclusion theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6GenericNormalization

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeFiltration

universe u
variable {F : Type u} [Field F]

/-- The finite set of scalar coefficients which can cancel a nonzero source
block sum in `β + c • α`.  Including every partition also covers single-word
blocks, hence all pointwise cancellations. -/
noncomputable def blockRatioScalars {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) : Finset F :=
  Finset.univ.image (fun z : Finset (Fin m) × Equiv.Perm (Fin m) =>
    -partSum β z.1 z.2 / partSum α z.1 z.2)

/-- A nonexceptional coefficient cannot cancel a nonzero source block sum. -/
lemma partSum_add_smul_ne_zero_of_notMem_blockRatioScalars {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) {c : F}
    (hc : c ∉ blockRatioScalars α β) {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} (hα : partSum α U σ ≠ 0) :
    partSum (β + c • α) U σ ≠ 0 := by
  rw [partSum_add, partSum_smul]
  intro hzero
  have hceq : c = -partSum β U σ / partSum α U σ := by
    apply (eq_div_iff hα).mpr
    linear_combination hzero
  apply hc
  apply Finset.mem_image.mpr
  exact ⟨(U, σ), Finset.mem_univ (U, σ), hceq.symm⟩

/-- The empty-block formula is not needed for pointwise cancellation: the
full partition isolates each word, so block avoidance applies directly. -/
lemma apply_add_smul_ne_zero_of_notMem_blockRatioScalars {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) {c : F}
    (hc : c ∉ blockRatioScalars α β) {σ : Equiv.Perm (Fin m)}
    (hα : α σ ≠ 0) : β σ + c * α σ ≠ 0 := by
  have hαblock : partSum α Finset.univ σ ≠ 0 := by
    rw [partSum_of_singleton α (fun τ hτ => (sameBlock_univ_eq hτ).symm)]
    exact hα
  have hblock := partSum_add_smul_ne_zero_of_notMem_blockRatioScalars
    α β hc hαblock
  rw [partSum_of_singleton (β + c • α)
    (fun τ hτ => (sameBlock_univ_eq hτ).symm)] at hblock
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hblock

/-- Forward partition proportionality is preserved by adding a scalar
multiple of the source to the target. -/
lemma partitionProp_add_smul_right {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) (c : F) :
    PartitionProp α (β + c • α) d := by
  intro U hU
  obtain ⟨lam, hlam⟩ := hP U hU
  refine ⟨lam + c, ?_⟩
  intro σ
  rw [partSum_add, partSum_smul, hlam σ]
  ring

/-- A nonexceptional combination has exactly the source's allowed detected
sets.  Forward detection comes from block avoidance and reverse detection
from forward partition proportionality. -/
lemma detected_add_smul_iff_of_notMem_blockRatioScalars {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {c : F}
    (hc : c ∉ blockRatioScalars α β)
    (hforward : PartitionProp α (β + c • α) d)
    {U : Finset (Fin m)} (hU : U.card < d) :
    Detected (β + c • α) U ↔ Detected α U := by
  constructor
  · intro hdet
    exact Zpd.PaperM2.ScalarCocycle.detected_source_of_detected_target
      hforward hU hdet
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, partSum_add_smul_ne_zero_of_notMem_blockRatioScalars α β hc hσ⟩

/-- Nonexceptional block avoidance makes the local scalar of the combination
nonzero at every detected source block.  It can therefore be inverted,
proving partition proportionality in the reverse direction. -/
lemma partitionProp_reverse_of_notMem_blockRatioScalars {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {c : F}
    (hc : c ∉ blockRatioScalars α β)
    (hforward : PartitionProp α (β + c • α) d) :
    PartitionProp (β + c • α) α d := by
  intro U hU
  obtain ⟨nu, hnu⟩ := hforward U hU
  by_cases hex : ∃ σ : Equiv.Perm (Fin m), partSum α U σ ≠ 0
  · obtain ⟨σ, hσ⟩ := hex
    have hδσ : partSum (β + c • α) U σ ≠ 0 :=
      partSum_add_smul_ne_zero_of_notMem_blockRatioScalars α β hc hσ
    have hnune : nu ≠ 0 := by
      intro hzero
      apply hδσ
      rw [hnu σ, hzero, zero_mul]
    refine ⟨nu⁻¹, ?_⟩
    intro τ
    rw [hnu τ, ← mul_assoc, inv_mul_cancel₀ hnune, one_mul]
  · push Not at hex
    refine ⟨0, ?_⟩
    intro τ
    have hα : partSum α U τ = 0 := hex τ
    have hδ : partSum (β + c • α) U τ = 0 := by
      rw [hnu τ, hα, mul_zero]
    rw [hδ, hα, mul_zero]

/-- Source-range support inclusion and pointwise block avoidance give exact
support preservation for a nonexceptional combination. -/
lemma wordSupport_add_smul_eq_of_notMem_blockRatioScalars {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) {c : F}
    (hc : c ∉ blockRatioScalars α β) :
    wordSupport (β + c • α) = wordSupport α := by
  ext σ
  constructor
  · intro hδ
    have hδne := mem_wordSupport.mp hδ
    apply mem_wordSupport.mpr
    intro hαzero
    have hβzero : β σ = 0 :=
      Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
        hd hsource hP hαzero
    apply hδne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hαzero, hβzero, mul_zero, add_zero]
  · intro hα
    have hαne := mem_wordSupport.mp hα
    have hpoint : β σ + c * α σ ≠ 0 :=
      apply_add_smul_ne_zero_of_notMem_blockRatioScalars α β hc hαne
    apply mem_wordSupport.mpr
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpoint

/-- Non-proportionality is unchanged by adding a source multiple to the
target. -/
lemma not_exists_smul_add_smul_right {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    (hnot : ¬ ∃ lam : F, β = lam • α) (c : F) :
    ¬ ∃ mu : F, β + c • α = mu • α := by
  rintro ⟨mu, hmu⟩
  apply hnot
  refine ⟨mu - c, ?_⟩
  funext σ
  have hσ := congrFun hmu σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hσ ⊢
  linear_combination hσ

/-- **Generic two-way normal form.**  One scalar choice preserves forward and
reverse partition proportionality, every allowed detected set, the exact
source support, and non-proportionality. -/
theorem exists_twoWay_normalization [Infinite F] {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ c : F,
      PartitionProp α (β + c • α) d ∧
      PartitionProp (β + c • α) α d ∧
      (∀ U : Finset (Fin m), U.card < d →
        (Detected (β + c • α) U ↔ Detected α U)) ∧
      wordSupport (β + c • α) = wordSupport α ∧
      ¬ ∃ mu : F, β + c • α = mu • α := by
  obtain ⟨c, _hcuniv, hc⟩ :=
    Set.infinite_univ.exists_notMem_finset (blockRatioScalars α β)
  have hforward : PartitionProp α (β + c • α) d :=
    partitionProp_add_smul_right hP c
  have hreverse : PartitionProp (β + c • α) α d :=
    partitionProp_reverse_of_notMem_blockRatioScalars hc hforward
  have hdetect : ∀ U : Finset (Fin m), U.card < d →
      (Detected (β + c • α) U ↔ Detected α U) := by
    intro U hU
    exact detected_add_smul_iff_of_notMem_blockRatioScalars hc hforward hU
  have hsupport : wordSupport (β + c • α) = wordSupport α :=
    wordSupport_add_smul_eq_of_notMem_blockRatioScalars hd hsource hP hc
  have hnonsm : ¬ ∃ mu : F, β + c • α = mu • α :=
    not_exists_smul_add_smul_right hnot c
  exact ⟨c, hforward, hreverse, hdetect, hsupport, hnonsm⟩

/-- **q=6 uniform-four normal form.**  A non-proportional low-margin pair
whose minimal detected sets all have four labels can be replaced by a
nonexceptional scalar combination for which the partition relation is
symmetric.  The new source has the same support, inherits the low-margin
kernel, and still has only minimal detected four-sets. -/
theorem exists_twoWay_uniform_four_qSix [Infinite F]
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (hK : LowMarginKernel α 4)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ c : F,
      PartitionProp α (β + c • α) 8 ∧
      PartitionProp (β + c • α) α 8 ∧
      LowMarginKernel (β + c • α) 4 ∧
      (∀ E : Finset (Fin 12), MinimalDetected (β + c • α) E → E.card = 4) ∧
      wordSupport (β + c • α) = wordSupport α ∧
      ¬ ∃ mu : F, β + c • α = mu • α := by
  have hd : 2 ≤ 8 := of_decide_eq_true rfl
  have hsource : 12 < 2 * 8 - 3 := of_decide_eq_true rfl
  obtain ⟨c, hforward, hreverse, hdetect, hsupport, hnonsm⟩ :=
    exists_twoWay_normalization hd hsource hP hnot
  refine ⟨c, hforward, hreverse, ?_, ?_, hsupport, hnonsm⟩
  · intro U hU σ
    by_contra hne
    have hδdet : Detected (β + c • α) U := ⟨σ, hne⟩
    have hαdet : Detected α U := (hdetect U (by omega; done)).mp hδdet
    obtain ⟨τ, hτ⟩ := hαdet
    exact hτ (hK U hU τ)
  · intro E hEmin
    have hle : E.card ≤ 6 :=
      Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
        (q := 6) hEmin
    have hallowed : E.card < 8 := by
      omega; done
    exact honly E (Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hforward hallowed hEmin)


/-- The disjoint uniform-four q=6 residual with a symmetric partition
relation.  Both directions are explicit premises; no reverse relation is
being asserted for an arbitrary pair. -/
def TwoWayDisjointUniformFourDepthFourPartitionProperty (F : Type*) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 12) → F,
    PartitionProp α β 8 → PartitionProp β α 8 →
      LowMarginKernel α 4 →
        (∀ T : Finset (Fin 12), MinimalDetected α T → T.card = 4) →
          (∃ T V : Finset (Fin 12), MinimalDetected α T ∧ MinimalDetected α V ∧
            Disjoint T V) →
            ∃ lam : F, β = lam • α

/-- Over an infinite field, the ordinary disjoint uniform-four branch reduces
to its two-way version.  The normalization keeps the original source and
all of its minimal-detected hypotheses, and changes only the target. -/
theorem disjointUniformFour_of_twoWay_qSix [Infinite F]
    (hTwo : TwoWayDisjointUniformFourDepthFourPartitionProperty F) :
    Zpd.PaperM2.MinimalFourEquality.DisjointUniformFourDepthFourPartitionProperty F := by
  intro α β hP hK honly hdisj
  by_cases hsm : ∃ lam : F, β = lam • α
  · exact hsm
  · obtain ⟨c, hforward, hreverse, _hKδ, _honlyδ, _hsupport, hnonsm⟩ :=
      exists_twoWay_uniform_four_qSix hP hK honly hsm
    have hfalse : ∃ mu : F, β + c • α = mu • α :=
      hTwo α (β + c • α) hforward hreverse hK honly hdisj
    exact (hnonsm hfalse).elim

/-- **Exact q=6 reduction over infinite fields.**  The full depth-four
property is equivalent to its higher-minimal branch together with the
disjoint uniform-four branch for two-way partition pairs. -/
theorem depthFourPartitionProperty_six_iff_higher_and_twoWay [Infinite F] :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 6 ↔
      Zpd.PaperM2.MinimalUnionClosure.HigherMinimalDepthFourPartitionProperty F 6 ∧
        TwoWayDisjointUniformFourDepthFourPartitionProperty F := by
  constructor
  · intro h
    have hparts :=
      (Zpd.PaperM2.MinimalFourEquality.depthFourPartitionProperty_six_iff_higher_and_disjointUniform).mp h
    refine ⟨hparts.1, ?_⟩
    intro α β hP _hreverse hK _honly _hdisj
    exact h α β hP hK
  · rintro ⟨hHigher, hTwo⟩
    apply (Zpd.PaperM2.MinimalFourEquality.depthFourPartitionProperty_six_iff_higher_and_disjointUniform).mpr
    exact ⟨hHigher, disjointUniformFour_of_twoWay_qSix hTwo⟩


/-- All-field wrapper.  It suffices to prove the higher-minimal and two-way
disjoint uniform-four branches over infinite fields.  The algebraic closure
supplies such an extension of every field, and canonical depth-four scalarity
descends back to the base field. -/
theorem depthFourPartitionProperty_six_of_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      Zpd.PaperM2.MinimalUnionClosure.HigherMinimalDepthFourPartitionProperty L 6 ∧
        TwoWayDisjointUniformFourDepthFourPartitionProperty L) :
    ∀ (L : Type u) [Field L],
      Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty L 6 := by
  intro L _instL
  let K := AlgebraicClosure L
  apply Zpd.PaperM2.StatementAudit.depthFourPartitionProperty_of_fieldExtension
    (K := K)
  exact depthFourPartitionProperty_six_iff_higher_and_twoWay.mpr (h K)

end Zpd.PaperM2.Q6GenericNormalization
