import Research.Zpd.PaperNullstellensatzM2LowBoundary
import Research.Zpd.PaperNullstellensatzM2DirectAlgebra
import Research.Zpd.PaperNullstellensatzM2TopStratumClosure

/-!
# Half-sized detected sets and an unconditional low-degree assembly

Canonical grid deletion gives every nonzero coefficient vector a detected set
of cardinality `m / 2`.  The parity synchronization criterion needs such a set
to satisfy `m + m / 2 < 2 * d`.  Under this single numerical hypothesis we
prove the pure partition lemma, including the zero-source case.  If the source
is zero and the target is nonzero, the same detected set in the target has a
block sum which is both nonzero and forced to be zero by `PartitionProp`.

This assembles existing canonical theorems only; it introduces no connectivity
or depth-four premise.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.HalfDetected

open Zpd.PaperM2.PartitionKernel

universe u

variable {F : Type u} [Field F]

/-- Every nonzero coefficient vector has a detected set of cardinality
`m / 2`, in both parities of `m`. -/
theorem exists_detected_card_half {m : ℕ} (α : Equiv.Perm (Fin m) → F)
    (hα : α ≠ 0) :
    ∃ T : Finset (Fin m), T.card = m / 2 ∧ Detected α T := by
  rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [← two_mul] at hq
    subst m
    have h := Zpd.PaperM2.LowBoundary.exists_detected_card_even α hα
    have hdiv : 2 * q / 2 = q := by omega
    simpa only [hdiv] using h
  · subst m
    have h := Zpd.PaperM2.LowBoundary.exists_detected_card_odd α hα
    have hdiv : (2 * q + 1) / 2 = q := by omega
    simpa only [hdiv] using h

/-- **Pure half-detected partition theorem.**  If
`m + m / 2 < 2 * d`, every staircase partition pair is proportional.  No
source-range hypothesis is needed. -/
theorem partitionLemma_of_half_detected_bound {d m : ℕ}
    (hbound : m + m / 2 < 2 * d) : PartitionLemma F d m := by
  intro α β hP
  by_cases hα : α = 0
  · subst α
    have hβ : β = 0 := by
      by_contra hβ
      obtain ⟨T, hTcard, hTdet⟩ := exists_detected_card_half β hβ
      have hTd : T.card < d := by omega
      obtain ⟨lam, hlam⟩ := hP T hTd
      obtain ⟨σ, hσ⟩ := hTdet
      have hzero := hlam σ
      rw [partSum_zero, mul_zero] at hzero
      exact hσ hzero
    refine ⟨0, ?_⟩
    rw [hβ, zero_smul]
  · obtain ⟨T, hTcard, hTdet⟩ := exists_detected_card_half α hα
    have hcard : m + T.card < 2 * d := by
      rw [hTcard]
      exact hbound
    exact exists_smul_of_detected_of_two_mul_bound hP hTdet hcard

/-- The corrected source theorem holds unconditionally whenever the
half-detected numerical bound holds. -/
theorem paper_thm_source_statement_of_half_detected_bound {d m : ℕ}
    (hbound : m + m / 2 < 2 * d) :
    Zpd.PaperM2.paper_thm_source_statement F d m :=
  Zpd.PaperM2.DirectAlgebra.paper_thm_source_of_partitionLemma
    (partitionLemma_of_half_detected_bound hbound)

/-- The complete currently assembled region in one statement: the canonical
`six`-dimensional closure or the new half-detected numerical bound. -/
theorem paper_thm_source_statement_of_le_six_or_half_detected_bound {d m : ℕ}
    (h : d ≤ 6 ∨ m + m / 2 < 2 * d) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  rcases h with hd | hbound
  · exact Zpd.PaperM2.Integration.paper_thm_source_of_le_six d m hd
  · exact paper_thm_source_statement_of_half_detected_bound hbound

/-- A concrete previously unwired instance beyond the first open minimal
boundary `(7, 10)`. -/
theorem paper_thm_source_statement_eight_ten :
    Zpd.PaperM2.paper_thm_source_statement F 8 10 :=
  paper_thm_source_statement_of_half_detected_bound (of_decide_eq_true rfl)

/-- The corresponding odd-degree concrete instance at `(9, 11)`. -/
theorem paper_thm_source_statement_nine_eleven :
    Zpd.PaperM2.paper_thm_source_statement F 9 11 :=
  paper_thm_source_statement_of_half_detected_bound (of_decide_eq_true rfl)

end Zpd.PaperM2.HalfDetected
