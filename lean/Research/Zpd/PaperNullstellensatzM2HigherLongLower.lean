import Research.Zpd.PaperNullstellensatzM2DepthThreeLower
import Research.Zpd.PaperNullstellensatzM2HalfDetected

/-!
# P134: source reduction to the higher long lower stratum

A detected set of size at most three closes the even boundary directly by the
canonical small-detected proportionality criterion.  Consequently the full
source theorem does not require middle connectivity in that case.  The only
remaining connectivity premise below is for a depth-three kernel vector with
no detected set of size at most three, with a lower minimal detected witness,
and with no expansion by fewer than three signed depth-three cubes.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.HigherLongLower

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower

universe u

variable {F : Type*} [Field F]

/-- The exact higher long lower-stratum connectivity predicate.  The second
hypothesis excludes all detected triples (and smaller detected sets), while
`HasLowerMinimalDetected` retains a minimal witness of cardinality below `q`.
This is an explicit remaining premise, not an asserted theorem. -/
def HigherLongLowerDepthThreeMiddleConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin (2 * q)) → F,
    LowMarginKernel α 3 →
      (∀ H : Finset (Fin (2 * q)), Detected α H → 3 < H.card) →
        HasLowerMinimalDetected (q := q) α →
          ¬ ShortDepthThreeExpansion α → MiddleConnected α q (q + 1)

/-- Pure even-boundary partition lemma from the higher long lower-stratum
premise.  Zero source, detected triples, the top-only stratum, and expansions
of length at most two are all discharged inside the proof. -/
theorem partitionLemma_evenBoundary_of_higherLongLower {q : ℕ} (hq : 5 ≤ q)
    (hhigher : HigherLongLowerDepthThreeMiddleConnected F q) :
    PartitionLemma F (q + 2) (2 * q) := by
  intro α β hP
  by_cases hαzero : α = 0
  · subst α
    have hβzero : β = 0 := by
      by_contra hβ
      obtain ⟨T, hTcard, hTdet⟩ :=
        Zpd.PaperM2.HalfDetected.exists_detected_card_half β hβ
      have hdiv : 2 * q / 2 = q := by omega
      have hlt : q < q + 2 := by omega
      have hTallowed : T.card < q + 2 := by
        rw [hTcard, hdiv]
        exact hlt
      obtain ⟨lam, hlam⟩ := hP T hTallowed
      obtain ⟨σ, hσ⟩ := hTdet
      have hzero := hlam σ
      rw [partSum_zero, mul_zero] at hzero
      exact hσ hzero
    refine ⟨0, ?_⟩
    rw [hβzero, zero_smul]
  by_cases htotal : (∑ σ : Equiv.Perm (Fin (2 * q)), α σ) = 0
  · have finish : MiddleConnected α q (q + 1) → ∃ lam : F, β = lam • α := by
      intro hmid
      have hdiv : 2 * q / 2 = q := by omega
      have hdel0 := Zpd.PaperM2.Integration.immediateDetectedDeletion_of_property_apply
        (Zpd.PaperM2.Integration.immediateDeletionProperty_of_gridDeletion
          F (2 * q)) α (q + 1)
      have hdel : ImmediateDetectedDeletion α q (q + 1) := by
        simpa only [hdiv] using hdel0
      have hconn : ActiveConnected α (q + 1) := by
        exact activeConnected_of_immediateDeletion_of_middleConnected
          (q := q) (u := q + 1) (m := 2 * q) (α := α)
          (by omega) (by omega) (by intro s hs; omega) hdel hmid
      have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
      have hcover : SingletonCover (2 * q) (q + 1) := by
        rw [← hmin]
        exact singletonCover_source (d := q + 2) (m := 2 * q)
          (by omega) (by omega) (by omega)
      exact exists_smul_of_activeConnected (by omega) hcover hconn hP
    by_cases hsmall : ∃ H : Finset (Fin (2 * q)), Detected α H ∧ H.card ≤ 3
    · obtain ⟨H, hHdet, hHcard⟩ := hsmall
      apply exists_smul_of_detected_of_two_mul_bound hP hHdet
      have hbound : 2 * q + H.card < 2 * (q + 2) := by omega
      exact hbound
    · have hno : ∀ H : Finset (Fin (2 * q)), Detected α H → 3 < H.card := by
        intro H hHdet
        by_contra hnot
        exact hsmall ⟨H, hHdet, Nat.le_of_not_gt hnot⟩
      have hK : LowMarginKernel α 3 := by
        intro U hUcard σ
        by_contra hne
        have hgt := hno U ⟨σ, hne⟩
        exact (Nat.lt_irrefl U.card (Nat.lt_trans hUcard hgt)).elim
      by_cases hshort : ShortDepthThreeExpansion α
      · exact finish (middleConnected_of_shortDepthThreeExpansion hshort)
      · by_cases hlower : HasLowerMinimalDetected (q := q) α
        · exact finish (hhigher α hK hno hlower hshort)
        · exact finish (middleConnected_of_not_hasLowerMinimalDetected hlower)
  · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
      α β (by omega) (by omega) (by omega) hP htotal

/-- Full corrected source statement from connectivity only in the higher long
lower stratum over infinite fields.  This is a conditional reduction; it does
not assert the remaining predicate. -/
theorem paper_thm_source_statement_of_higherLongLower_infiniteFields
    (hhigher : ∀ (L : Type u) [Field L] [Infinite L] (q : ℕ),
      5 ≤ q → HigherLongLowerDepthThreeMiddleConnected L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.DepthFourAudit.paper_thm_source_statement_of_evenBoundary
  intro L _instL q hq
  apply Zpd.PaperM2.DirectAlgebra.partitionLemma_of_infiniteFields
  intro M _instM _instInfinite
  exact partitionLemma_evenBoundary_of_higherLongLower hq (hhigher M q hq)

end Zpd.PaperM2.HigherLongLower
