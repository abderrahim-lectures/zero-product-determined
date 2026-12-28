import Research.Zpd.PaperNullstellensatzM2ProperSupportBase
import Research.Zpd.PaperNullstellensatzM2IsolatingSpan

/-!
# Minimum-support closure for staircase partition pairs

If `α` is annihilated by all staircase marginals of size below `t`, then every
nonzero residual of a partition pair has at least `2^t` support words. On the
other hand, choosing the residual scalar at one source support word makes its
support strictly smaller than that of `α`. Consequently no non-proportional
pair exists when `α` itself has at most `2^t` support words.

This is independent of cube expansions and does not require zero total sums.
At depth four it closes the exact sixteen-word case at every even boundary.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MinimalSupportAudit

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- A residual supported strictly inside a set of cardinality at most `2^t`
cannot be a nonzero vector in the low-margin kernel of depth `t`. -/
theorem exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
    {m d t : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (ht : t ≤ d) {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) (hK : LowMarginKernel α t)
    (hcard : (wordSupport α).card ≤ 2 ^ t) :
    ∃ lam : F, β = lam • α := by
  by_cases hα : α = 0
  · have hβ : β = 0 :=
      Zpd.PaperM2.IsolatingSpan.right_eq_zero_of_left_eq_zero
        hd hm hsource hP hα
    refine ⟨0, ?_⟩
    rw [hβ, hα, zero_smul]
  · obtain ⟨σ, hσ⟩ : ∃ σ, α σ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hα
      funext τ
      exact hnone τ
    let lam : F := β σ / α σ
    let γ : Equiv.Perm (Fin m) → F := residual α β lam
    by_cases hγ : γ = 0
    · refine ⟨lam, ?_⟩
      funext τ
      have hzero := congrFun hγ τ
      change β τ - lam * α τ = 0 at hzero
      change β τ = lam * α τ
      exact sub_eq_zero.mp hzero
    · have hKγ : LowMarginKernel γ t := by
        dsimp only [γ]
        exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
          ht hP hK lam
      have hlarge : 2 ^ t ≤ (wordSupport γ).card :=
        two_pow_le_support_card_of_partSum_eq_zero hγ t hKγ
      have hsub : wordSupport γ ⊆ wordSupport α := by
        intro τ hτ
        have hγτ : γ τ ≠ 0 := mem_wordSupport.mp hτ
        apply mem_wordSupport.mpr
        intro hατ
        have hβτ : β τ = 0 :=
          Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
            hd hsource hP hατ
        apply hγτ
        change β τ - lam * α τ = 0
        rw [hατ, hβτ, mul_zero, sub_zero]
      have hlamσ : lam * α σ = β σ := by
        dsimp only [lam]
        exact div_mul_cancel₀ (β σ) hσ
      have hγσ : γ σ = 0 := by
        change β σ - lam * α σ = 0
        rw [hlamσ, sub_self]
      have hssub : wordSupport γ ⊂ wordSupport α := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hsub, ?_⟩
        intro heq
        have hσγ : σ ∈ wordSupport γ := by
          rw [heq]
          exact mem_wordSupport.mpr hσ
        exact (mem_wordSupport.mp hσγ) hγσ
      have hsmall : (wordSupport γ).card < 2 ^ t :=
        lt_of_lt_of_le (Finset.card_lt_card hssub) hcard
      exact ((Nat.not_le_of_gt hsmall) hlarge).elim

/-- The exact minimum-support depth-four case is closed at every even source
boundary with `q ≥ 2`. -/
theorem exists_smul_of_depthFour_of_support_card_le_sixteen
    {q : ℕ} (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport α).card ≤ 16) :
    ∃ lam : F, β = lam • α := by
  apply exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
    (t := 4) (by omega) (by omega) (by omega) (by omega) hP hK
  have hpow : 2 ^ 4 = 16 := by norm_num
  rw [hpow]
  exact hcard

/-- At every even source boundary, all sources with at most sixteen support
words are closed, including sources outside the depth-four kernel. -/
theorem exists_smul_of_evenBoundary_of_support_card_le_sixteen
    {q : ℕ} (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hcard : (wordSupport α).card ≤ 16) :
    ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin (2 * q)), Detected α H ∧ H.card ≤ 3
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_even_boundary_of_card_le_three hP hHdet hHcard
  · have hK : LowMarginKernel α 4 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 3 := by omega
      exact hsmall ⟨U, hdet, hUle⟩
    exact exists_smul_of_depthFour_of_support_card_le_sixteen hq hP hK hcard

/-- At every odd source boundary, all sources with at most thirty-two support
words are closed. This includes the exact endpoint `32`, which is not covered
by the strict exponential isolation theorem. -/
theorem exists_smul_of_oddBoundary_of_support_card_le_thirtyTwo
    {q : ℕ} (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q + 1)) → F}
    (hP : PartitionProp α β (q + 3))
    (hcard : (wordSupport α).card ≤ 32) :
    ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin (2 * q + 1)), Detected α H ∧ H.card ≤ 4
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_odd_boundary_of_card_le_four hP hHdet hHcard
  · have hK : LowMarginKernel α 5 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 4 := by omega
      exact hsmall ⟨U, hdet, hUle⟩
    apply exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
      (t := 5) (by omega) (by omega) (by omega) (by omega) hP hK
    have hpow : 2 ^ 5 = 32 := by norm_num
    rw [hpow]
    exact hcard

/-- Sparse case of the first listed frontier pair `(d,m) = (7,10)`. -/
theorem exists_smul_of_seven_ten_of_support_card_le_sixteen
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hcard : (wordSupport α).card ≤ 16) :
    ∃ lam : F, β = lam • α :=
  exists_smul_of_evenBoundary_of_support_card_le_sixteen
    (q := 5) (of_decide_eq_true rfl) hP hcard

/-- Sparse case of the listed odd frontier pair `(d,m) = (8,11)`. -/
theorem exists_smul_of_eight_eleven_of_support_card_le_thirtyTwo
    {α β : Equiv.Perm (Fin 11) → F} (hP : PartitionProp α β 8)
    (hcard : (wordSupport α).card ≤ 32) :
    ∃ lam : F, β = lam • α :=
  exists_smul_of_oddBoundary_of_support_card_le_thirtyTwo
    (q := 5) (of_decide_eq_true rfl) hP hcard

/-- Sparse case of the listed even frontier pair `(d,m) = (8,12)`. -/
theorem exists_smul_of_eight_twelve_of_support_card_le_sixteen
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (hcard : (wordSupport α).card ≤ 16) :
    ∃ lam : F, β = lam • α :=
  exists_smul_of_evenBoundary_of_support_card_le_sixteen
    (q := 6) (of_decide_eq_true rfl) hP hcard

/-- The remaining depth-four case after the minimum-support theorem. -/
def LargeSupportDepthFourPartitionProperty (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      17 ≤ (wordSupport α).card → ∃ lam : F, β = lam • α

/-- Depth-four scalarity is exactly its source-support-at-least-seventeen
case; the complementary support range is unconditional. -/
theorem depthFourPartitionProperty_iff_largeSupport {q : ℕ} (hq : 2 ≤ q) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F q ↔
      LargeSupportDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP hK _hlarge
    exact h α β hP hK
  · intro h α β hP hK
    by_cases hlarge : 17 ≤ (wordSupport α).card
    · exact h α β hP hK hlarge
    · apply exists_smul_of_depthFour_of_support_card_le_sixteen hq hP hK
      have hfinal : (wordSupport α).card ≤ 16 := by omega
      exact hfinal


end Zpd.PaperM2.MinimalSupportAudit
