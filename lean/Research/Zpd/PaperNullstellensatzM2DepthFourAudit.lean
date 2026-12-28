import Research.Zpd.PaperNullstellensatzM2DepthFourReduction
import Research.Zpd.PaperNullstellensatzM2DirectAlgebra
import Research.Zpd.PaperNullstellensatzM2TopStratumClosure
import Research.Zpd.PaperNullstellensatzM2PurePartition
import Research.Zpd.PaperNullstellensatzM2SupportSurgery

/-!
# Audited degree descent and final assembly for the depth-four reduction

Right suspension turns a partition pair on `S_m` into one on `S_{m+1}`.
Consequently the pure partition lemma at the even source boundary descends to
all smaller degrees.  This file makes that reduction explicit and records the
exact additional hypothesis needed to finish the corrected source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourAudit

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Suspension
open Zpd.PaperM2.DepthFourReduction

universe u

/-- The pure partition lemma descends by one under right suspension. -/
theorem partitionLemma_of_succ {F : Type*} [Field F] {d m : ℕ}
    (h : PartitionLemma F d (m + 1)) : PartitionLemma F d m := by
  intro f g hP
  obtain ⟨lam, hlam⟩ := h (suspendRight f) (suspendRight g)
    (partitionProp_suspendRight hP)
  refine ⟨lam, ?_⟩
  funext σ
  have hcoef := congrFun hlam (lastEmbed σ)
  simp only [Pi.smul_apply, smul_eq_mul] at hcoef
  rw [suspendRight_lastEmbed, suspendRight_lastEmbed] at hcoef
  exact hcoef

/-- The pure partition lemma at degree `n` implies it at every degree `m ≤ n`,
by iterating right-suspension descent. -/
theorem partitionLemma_of_le_of_succ {F : Type*} [Field F] {d m n : ℕ}
    (hmn : m ≤ n) (h : PartitionLemma F d n) : PartitionLemma F d m := by
  induction n generalizing m with
  | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst m
      exact h
  | succ n ih =>
      by_cases hm : m = n + 1
      · subst m
        exact h
      · have hle : m ≤ n := by omega
        have hprev : PartitionLemma F d n := partitionLemma_of_succ h
        exact ih hle hprev

/-- Reduced zero-total middle connectivity at level `q` proves the pure
partition lemma at the corresponding even boundary. -/
theorem partitionLemma_evenBoundary_of_reduced {F : Type*} [Field F] {q : ℕ}
    (hq : 1 ≤ q)
    (hred : Zpd.PaperM2.SupportSurgery.ReducedZeroTotalMiddleConnected F q) :
    PartitionLemma F (q + 2) (2 * q) := by
  have hmid := Zpd.PaperM2.SupportSurgery.evenBoundaryMiddleConnected_of_reduced hq hred
  have hd3 : 3 ≤ q + 2 := by omega
  have hPart := Zpd.PaperM2.Integration.partitionLemma_evenBoundary_of_middle hd3 hmid
  have hm : 2 * (q + 2) - 4 = 2 * q := by omega
  rw [hm] at hPart
  exact hPart

/-- If the pure partition lemma holds on every open even boundary `q ≥ 5`, then
the corrected source theorem holds over every field and in every source-range
degree.  Matrix sizes `d ≤ 6` use the existing unconditional closure. -/
theorem paper_thm_source_statement_of_evenBoundary
    (hEven : ∀ (L : Type u) [Field L] (q : ℕ),
      5 ≤ q → PartitionLemma L (q + 2) (2 * q)) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  intro L _instL d m
  by_cases hd6 : d ≤ 6
  · exact Zpd.PaperM2.Integration.paper_thm_source_of_le_six d m hd6
  · intro hd hsource
    have hd7 : 7 ≤ d := by omega
    let q : ℕ := d - 2
    have hq : 5 ≤ q := by dsimp only [q]; omega
    have hdq : q + 2 = d := by dsimp only [q]; omega
    have hEvenQ : PartitionLemma L (q + 2) (2 * q) := hEven L q hq
    rw [hdq] at hEvenQ
    have hm_le : m ≤ 2 * q := by dsimp only [q]; omega
    have hPart : PartitionLemma L d m := partitionLemma_of_le_of_succ hm_le hEvenQ
    exact Zpd.PaperM2.DirectAlgebra.paper_thm_source_of_partitionLemma hPart hd hsource

/-- The depth-four partition property in the open range yields the full
corrected source theorem. -/
theorem paper_thm_source_statement_of_depthFour
    (h4 : ∀ (L : Type u) [Field L] (q : ℕ),
      5 ≤ q → DepthFourPartitionProperty L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply paper_thm_source_statement_of_evenBoundary
  intro L _instL q hq
  exact partitionLemma_evenBoundary_of_depthFour (h4 L q hq)

/-- Reduced zero-total middle connectivity in the open range yields the full
corrected source theorem. -/
theorem paper_thm_source_statement_of_reducedZeroTotal
    (hred : ∀ (L : Type u) [Field L] (q : ℕ),
      5 ≤ q → Zpd.PaperM2.SupportSurgery.ReducedZeroTotalMiddleConnected L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply paper_thm_source_statement_of_evenBoundary
  intro L _instL q hq
  have hq1 : 1 ≤ q := by omega
  exact partitionLemma_evenBoundary_of_reduced hq1 (hred L q hq)

end Zpd.PaperM2.DepthFourAudit
