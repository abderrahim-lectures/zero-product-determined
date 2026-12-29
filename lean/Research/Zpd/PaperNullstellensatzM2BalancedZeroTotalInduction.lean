import Research.Zpd.PaperNullstellensatzM2BalancedZeroTotalDescent
import Research.Zpd.PaperNullstellensatzM2ProperSupportBase

/- Arithmetic certificates are named and have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Well-founded balanced zero-total residual induction

P150 deletes a source-support word at a balanced minimal detected set.  This
module turns that one-step theorem into an induction on the support of the
**second** vector, with the source vector kept fixed.  If the current target
support is proper, the remaining proper-support premise applies.  Otherwise
its support equals the source support, and balanced residual deletion makes
its cardinality strictly smaller.  The induction hypothesis then applies to
the forward residual pair; no reverse partition relation or residual
nondegeneracy is needed.

Both coefficient totals are preserved by every residual step.  The existing
small-target base case disposes of fewer than sixteen support words, leaving
only large proper-support zero-total pairs with a balanced source witness as
an explicit unresolved premise.  The final equivalence is an exact scoped
reduction, not a proof of the unrestricted depth-four or source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.BalancedZeroTotalInduction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- The unresolved large proper-support case at the even boundary.  The
balanced source witness and both zero-total hypotheses are retained explicitly;
small target supports are deliberately excluded because they are already
unconditional. -/
def LargeProperSupportBalancedZeroTotalDepthFourPartitionProperty
    (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      (∃ T : Finset (Fin (2 * q)), MinimalDetected α T ∧ T.card = q) →
        (∑ σ, α σ) = 0 → (∑ σ, β σ) = 0 →
          wordSupport β ⊂ wordSupport α → 16 ≤ (wordSupport β).card →
            ∃ lam : F, β = lam • α

/-- The zero-total depth-four property restricted to sources having a balanced
minimal detected set.  This is a scoped interface, not an assertion that every
source has such a witness. -/
def BalancedZeroTotalDepthFourPartitionProperty
    (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) → LowMarginKernel α 4 →
      (∑ σ, α σ) = 0 → (∑ σ, β σ) = 0 →
        (∃ T : Finset (Fin (2 * q)), MinimalDetected α T ∧ T.card = q) →
          ∃ lam : F, β = lam • α

/-- **Well-founded balanced residual induction.**  The measure is the current
second-vector support cardinality.  In the equal-support branch, P150's
balanced deletion gives a strictly smaller residual support; in the proper
branch, either the supplied large-support premise or the unconditional
small-target base case closes the goal. -/
theorem exists_smul_of_largeProperSupport_of_minimalDetected_balanced
    {q : ℕ} (hq : 2 ≤ q)
    (hlarge : LargeProperSupportBalancedZeroTotalDepthFourPartitionProperty F q)
    {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q)
    (hTmin : MinimalDetected α T)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0) :
    ∃ lam : F, β = lam • α := by
  have hd : 2 ≤ q + 2 := by omega; done
  have ht : 4 ≤ q + 2 := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hTallowed : T.card < q + 2 := by omega; done
  have hmain : ∀ n : ℕ, ∀ δ : Equiv.Perm (Fin (2 * q)) → F,
      (wordSupport δ).card = n → PartitionProp α δ (q + 2) →
        (∑ σ, δ σ) = 0 → ∃ lam : F, δ = lam • α := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro δ hδcard hPδ hsumδ
        have hδsub : wordSupport δ ⊆ wordSupport α :=
          Zpd.PaperM2.ForwardResidualInduction.coeffSupport_subset_of_partitionProp_source
            hd hsource hPδ
        by_cases hcardlt : (wordSupport δ).card < (wordSupport α).card
        · have hδproper : wordSupport δ ⊂ wordSupport α := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hδsub, ?_⟩
            intro heq
            rw [heq] at hcardlt
            exact (lt_irrefl _ hcardlt)
          by_cases hδlarge : 16 ≤ (wordSupport δ).card
          · exact hlarge α δ hPδ hK ⟨T, hTmin, hTcard⟩
              hsumα hsumδ hδproper hδlarge
          · have hδsmall : (wordSupport δ).card < 16 :=
              Nat.lt_of_not_ge hδlarge
            exact Zpd.PaperM2.ProperSupportBase.exists_smul_of_target_support_card_lt_sixteen
              ht hPδ hK hδsmall
        · have hδeq : wordSupport δ = wordSupport α :=
            Finset.eq_of_subset_of_card_le hδsub (Nat.le_of_not_gt hcardlt)
          obtain ⟨lam, hT⟩ := hPδ T hTallowed
          let γ : Equiv.Perm (Fin (2 * q)) → F := residual α δ lam
          have hγproper : wordSupport γ ⊂ wordSupport α := by
            dsimp only [γ]
            exact Zpd.PaperM2.BalancedZeroTotalDescent.wordSupport_residual_ssubset_of_minimalDetected_balanced
              hq hPδ hTcard hTmin hT
          have hγcardlt : (wordSupport γ).card < n := by
            rw [← hδcard, hδeq]
            exact Finset.card_lt_card hγproper
          have hPγ : PartitionProp α γ (q + 2) := by
            dsimp only [γ]
            exact partitionProp_residual hPδ lam
          have hsumγ : (∑ σ, γ σ) = 0 := by
            dsimp only [γ]
            rw [PartitionKernel.sum_residual, hsumα, hsumδ]
            ring
          obtain ⟨mu, hmu⟩ := ih (wordSupport γ).card hγcardlt γ rfl hPγ hsumγ
          refine ⟨lam + mu, ?_⟩
          funext σ
          have hμσ := congrFun hmu σ
          simp only [Pi.smul_apply, smul_eq_mul] at hμσ
          change δ σ = (lam + mu) * α σ
          calc
            δ σ = γ σ + lam * α σ := by
              dsimp only [γ]
              change δ σ = (δ σ - lam * α σ) + lam * α σ
              exact (sub_add_cancel _ _).symm
            _ = mu * α σ + lam * α σ := by rw [hμσ]
            _ = (lam + mu) * α σ := by ring
  exact hmain (wordSupport β).card β rfl hP hsumβ

/-- **Exact scoped reduction.**  The balanced zero-total depth-four property
is equivalent to its large proper-support specialization.  Thus termination
is fully proved; only the displayed large proper-support premise remains open. -/
theorem balancedZeroTotalDepthFourPartitionProperty_iff_largeProperSupport
    {q : ℕ} (hq : 2 ≤ q) :
    BalancedZeroTotalDepthFourPartitionProperty F q ↔
      LargeProperSupportBalancedZeroTotalDepthFourPartitionProperty F q := by
  constructor
  · intro h α β hP hK hbalanced hsumα hsumβ _hproper _hlarge
    exact h α β hP hK hsumα hsumβ hbalanced
  · intro h α β hP hK hsumα hsumβ hbalanced
    obtain ⟨T, hTmin, hTcard⟩ := hbalanced
    exact exists_smul_of_largeProperSupport_of_minimalDetected_balanced
      hq h hP hK hTcard hTmin hsumα hsumβ

end Zpd.PaperM2.BalancedZeroTotalInduction
