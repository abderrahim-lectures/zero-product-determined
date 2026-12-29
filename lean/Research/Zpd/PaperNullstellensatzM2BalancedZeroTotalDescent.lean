import Research.Zpd.PaperNullstellensatzM2NondegenerateZeroTotalBoundary
import Research.Zpd.PaperNullstellensatzM2NearHalfMinimalAssembly
import Research.Zpd.PaperNullstellensatzM2ResidualRunCover
import Research.Zpd.PaperNullstellensatzM2SupportFiberAudit

/- Arithmetic certificates are named and have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Strict zero-total residual descent at a balanced minimal set

At the even boundary `(m,d) = (2*q,q+2)`, a balanced inclusion-minimal
detected set has a detecting word which is isolated for both the set and its
complement.  The local partition scalar therefore determines the actual
coefficient at that word.  Subtracting this scalar kills a genuine source
support word, not merely a staircase block sum.

We combine this geometric fact with the canonical residual support formula,
zero-total sum identity, and low-margin inheritance.  A non-proportional pair
with a balanced minimal detected set consequently has a nonzero zero-total
residual supported strictly inside the original source.  In a nondegenerate
pair the same residual is strictly supported inside both original vectors.
The residual is not asserted to be nondegenerate: the reverse partition
relation can fail on the balanced set whose scalar was subtracted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.BalancedZeroTotalDescent

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}

/-- A balanced minimal detected set supplies a source support word which is
isolated for the set and its complement and is killed by the local residual. -/
theorem exists_isolates_residual_eq_zero_of_minimalDetected_balanced
    {T : Finset (Fin (2 * q))} (hP : PartitionProp α β (q + 2))
    (hTcard : T.card = q) (hTmin : MinimalDetected α T) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ) :
    ∃ σ : Equiv.Perm (Fin (2 * q)),
      Isolates T σ ∧ Isolates Tᶜ σ ∧ α σ ≠ 0 ∧ residual α β lam σ = 0 := by
  obtain ⟨σ, hTisol, hCisol, hTne, hCne⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_isolates_compl_of_minimalDetected_balanced
      hTcard hTmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin)
  have hTallowed : T.card < q + 2 := by omega; done
  have hzero : residual α β lam σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_isolating_superset
      hP hTmin.1 hT (Finset.Subset.refl T) hTisol hTallowed
  have hα : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTne
    exact hTne
  exact ⟨σ, hTisol, hCisol, hα, hzero⟩

/-- The residual at a balanced minimal detected set is supported strictly
inside the source.  The proof identifies the killed word explicitly rather
than only comparing support cardinalities. -/
theorem wordSupport_residual_ssubset_of_minimalDetected_balanced
    (hq : 2 ≤ q) (hP : PartitionProp α β (q + 2))
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q)
    (hTmin : MinimalDetected α T) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ) :
    wordSupport (residual α β lam) ⊂ wordSupport α := by
  obtain ⟨σ, _hTisol, _hCisol, hα, hzero⟩ :=
    exists_isolates_residual_eq_zero_of_minimalDetected_balanced
      hP hTcard hTmin hT
  have hd : 2 ≤ q + 2 := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hsupport := Zpd.PaperM2.SupportFiberAudit.wordSupport_residual_eq_sdiff_sourceRatioFiber
    hd hsource hP lam
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · rw [hsupport]
    exact Finset.sdiff_subset
  · intro heq
    have hσres : σ ∈ wordSupport (residual α β lam) := by
      rw [heq]
      exact mem_wordSupport.mpr hα
    exact (mem_wordSupport.mp hσres) hzero

/-- **Balanced zero-total descent package.**  Non-proportionality makes the
residual nonzero and prevents it from being proportional to the source.  Its
support is strictly smaller, both totals remain zero, and the canonical
forward partition and depth-four kernel interfaces are retained. -/
theorem exists_zeroTotal_residual_descent_of_minimalDetected_balanced
    (hq : 2 ≤ q) (hP : PartitionProp α β (q + 2))
    (hK : LowMarginKernel α 4) {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hTmin : MinimalDetected α T) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ (∑ σ, γ σ) = 0 ∧
      LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α := by
  let γ : Equiv.Perm (Fin (2 * q)) → F := residual α β lam
  have hγne : γ ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨lam, ?_⟩
    funext σ
    have hσ := congrFun hzero σ
    change β σ - lam * α σ = 0 at hσ
    change β σ = (lam • α) σ
    change β σ = lam * α σ
    exact sub_eq_zero.mp hσ
  have hssub : wordSupport γ ⊂ wordSupport α := by
    dsimp only [γ]
    exact wordSupport_residual_ssubset_of_minimalDetected_balanced
      hq hP hTcard hTmin hT
  have hsumγ : (∑ σ, γ σ) = 0 := by
    dsimp only [γ]
    rw [PartitionKernel.sum_residual, hsumα, hsumβ]
    ring
  have ht : 4 ≤ q + 2 := by omega; done
  have hKγ : LowMarginKernel γ 4 := by
    dsimp only [γ]
    exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK lam
  have hPγ : PartitionProp α γ (q + 2) := by
    dsimp only [γ]
    exact partitionProp_residual hP lam
  have hγnot : ¬ ∃ mu : F, γ = mu • α := by
    rintro ⟨mu, hmu⟩
    apply hnot
    refine ⟨lam + mu, ?_⟩
    funext σ
    have hμσ := congrFun hmu σ
    simp only [Pi.smul_apply, smul_eq_mul] at hμσ
    change β σ = (lam + mu) * α σ
    calc
      β σ = γ σ + lam * α σ := by
        dsimp only [γ]
        change β σ = (β σ - lam * α σ) + lam * α σ
        exact (sub_add_cancel _ _).symm
      _ = mu * α σ + lam * α σ := by rw [hμσ]
      _ = (lam + mu) * α σ := by ring
  exact ⟨γ, hγne, hssub, hsumγ, hKγ, hPγ, hγnot⟩

/-- Nondegenerate sharpening of balanced zero-total descent.  The residual is
strictly supported inside both original vectors because nondegeneracy gives
their exact pointwise support equality.  No reverse residual partition
relation or residual nondegeneracy is included in the conclusion. -/
theorem exists_zeroTotal_residual_descent_of_nondegenerate_balanced
    (hq : 2 ≤ q) (hpair : NondegeneratePartitionPair α β (q + 2))
    (hK : LowMarginKernel α 4) {T : Finset (Fin (2 * q))}
    (hTcard : T.card = q) (hTmin : MinimalDetected α T) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ wordSupport γ ⊂ wordSupport β ∧
      (∑ σ, γ σ) = 0 ∧ LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α := by
  obtain ⟨γ, hγne, hssubα, hsumγ, hKγ, hPγ, hγnot⟩ :=
    exists_zeroTotal_residual_descent_of_minimalDetected_balanced
      hq hpair.1 hK hTcard hTmin hT hsumα hsumβ hnot
  have hd : 2 ≤ q + 2 := by omega; done
  have hm : 1 ≤ 2 * q := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hsupport : wordSupport β = wordSupport α :=
    wordSupport_eq_of_nondegeneratePartitionPair_source hd hm hsource hpair
  have hssubβ : wordSupport γ ⊂ wordSupport β := by
    rw [hsupport]
    exact hssubα
  exact ⟨γ, hγne, hssubα, hssubβ, hsumγ, hKγ, hPγ, hγnot⟩

end Zpd.PaperM2.BalancedZeroTotalDescent
