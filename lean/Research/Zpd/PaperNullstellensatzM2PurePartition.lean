import Research.Zpd.PaperNullstellensatzM2SourceReduction
import Research.Zpd.PaperNullstellensatzM2TopStratumClosure

/-!
# The pure staircase partition lemma at `(d,m) = (6,8)`

The canonical source proof at this boundary uses the zero-locus hypothesis only
to obtain `PartitionProp`.  This file records the resulting stronger pure
statement explicitly.  The proof splits into a detected set of cardinality at
most three and the top-stratum low-marginal kernel.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]

/-- Every staircase-`PartitionProp` pair at `(d,m) = (6,8)` is globally
proportional, without any matrix zero-locus hypothesis. -/
theorem partitionLemma_six_eight : PartitionLemma F 6 8 := by
  intro f g hP
  have hd : 2 ≤ 6 := of_decide_eq_true rfl
  have hm : 1 ≤ 8 := of_decide_eq_true rfl
  have hsource : 8 < 2 * 6 - 3 := of_decide_eq_true rfl
  have hu : 5 < 6 := of_decide_eq_true rfl
  by_cases hf0 : f = 0
  · subst f
    have hconn : ActiveConnected (0 : Equiv.Perm (Fin 8) → F) 5 := by
      intro W V _hWcard _hVcard hWdet _hVdet
      obtain ⟨σ, hσ⟩ := hWdet
      rw [partSum_zero] at hσ
      exact (hσ rfl).elim
    have hcover : SingletonCover 8 5 :=
      singletonCover_source hd hm hsource
    obtain ⟨lam, hlam⟩ := exists_smul_of_activeConnected hu hcover hconn hP
    refine ⟨0, ?_⟩
    rw [hlam, smul_zero, zero_smul]
  · by_cases hsmall : ∃ H : Finset (Fin 8), Detected f H ∧ H.card ≤ 3
    · obtain ⟨H, hHdet, hHcard⟩ := hsmall
      exact exists_smul_of_detected_even_boundary_of_card_le_three
        (q := 4) hP hHdet hHcard
    · have hK : Zpd.PaperM2.CubeFiltration.LowMarginalKernel (q := 4) f := by
        intro U hU σ
        by_contra hne
        have hdet : Detected f U := ⟨σ, hne⟩
        have hnotle : ¬ U.card ≤ 3 := by
          intro hle
          exact hsmall ⟨U, hdet, hle⟩
        have hgt : 3 < U.card := Nat.lt_of_not_ge hnotle
        exact (Nat.not_le_of_gt hgt) (Nat.le_of_lt_succ hU)
      have hmid : MiddleConnected f 4 5 :=
        Zpd.PaperM2.CubeFiltration.middleConnected_of_lowMarginalKernel hK
      have hdel : ImmediateDetectedDeletion f 4 5 :=
        immediateDetectedDeletion_of_property_apply
          (immediateDeletionProperty_of_gridDeletion F 8) f 5
      have hconn : ActiveConnected f 5 := by
        have hqu : 4 ≤ 5 := of_decide_eq_true rfl
        have hu8 : 5 ≤ 8 := of_decide_eq_true rfl
        have hq : ∀ s : ℕ, 4 < s → 8 < 2 * s := by
          intro s hs
          have hs5 : 5 ≤ s := hs
          have hmul : 2 * 5 ≤ 2 * s := Nat.mul_le_mul_left 2 hs5
          have h8 : 8 < 2 * 5 := of_decide_eq_true rfl
          exact lt_of_lt_of_le h8 hmul
        exact activeConnected_of_immediateDeletion_of_middleConnected
          (q := 4) (u := 5) (m := 8) (α := f) hqu hu8 hq hdel hmid
      have hcover : SingletonCover 8 5 :=
        singletonCover_source hd hm hsource
      exact exists_smul_of_activeConnected hu hcover hconn hP

/-- Canonical middle connectivity for zero-total vectors implies the full pure
partition lemma, including the nonzero-total case. -/
theorem partitionLemma_of_sourceMiddle {d m : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hmid : SourceZeroTotalMiddleConnected F d m) : PartitionLemma F d m := by
  intro f g hP
  by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
  · have hactiveSource : SourceZeroTotalActive F d m :=
      sourceZeroTotalActive_of_sourceMiddle hmid
        (immediateDeletionProperty_of_gridDeletion F m)
    have hactive : ActiveConnected f (min (d - 1) m) :=
      hactiveSource hd hm hsource f hf
    have hdpos : 0 < d := lt_of_lt_of_le (of_decide_eq_true rfl : 0 < 2) hd
    have hsub : d - 1 < d := Nat.sub_lt hdpos Nat.zero_lt_one
    have hu : min (d - 1) m < d :=
      lt_of_le_of_lt (min_le_left (d - 1) m) hsub
    exact exists_smul_of_activeConnected hu
      (singletonCover_source hd hm hsource) hactive hP
  · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
      f g hd hm hsource hP hf

/-- The small-detected-set criterion also proves the pure partition lemma;
no matrix zero-locus hypothesis is needed. -/
theorem partitionLemma_of_smallDetected {d m : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hsmall : SmallDetectedSourceProperty F d m) : PartitionLemma F d m := by
  intro f g hP
  have hdpos : 0 < d := lt_of_lt_of_le (of_decide_eq_true rfl : 0 < 2) hd
  have hsub : d - 1 < d := Nat.sub_lt hdpos Nat.zero_lt_one
  have hu : min (d - 1) m < d :=
    lt_of_le_of_lt (min_le_left (d - 1) m) hsub
  by_cases hfTotal : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
  · by_cases hf0 : f = 0
    · subst f
      have hconn : ActiveConnected (0 : Equiv.Perm (Fin m) → F) (min (d - 1) m) := by
        intro W V _hWcard _hVcard hWdet _hVdet
        obtain ⟨σ, hσ⟩ := hWdet
        rw [partSum_zero] at hσ
        exact (hσ rfl).elim
      obtain ⟨lam, hlam⟩ := exists_smul_of_activeConnected hu
        (singletonCover_source hd hm hsource) hconn hP
      refine ⟨0, ?_⟩
      rw [hlam, smul_zero, zero_smul]
    · obtain ⟨T, hTdet, hcard⟩ := hsmall f hfTotal hf0
      exact exists_smul_of_detected_of_two_mul_bound hP hTdet hcard
  · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
      f g hd hm hsource hP hfTotal

/-- The first nontrivial low even boundary is pure, not merely a source
zero-locus statement. -/
theorem partitionLemma_five_six : PartitionLemma F 5 6 := by
  exact partitionLemma_of_smallDetected (F := F) (d := 5) (m := 6)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (Zpd.PaperM2.LowBoundary.smallDetectedSourceProperty_even_of_q_le_three
      (q := 3) (of_decide_eq_true rfl))

/-- The low odd boundary at `(d,m) = (7,9)` is also pure. -/
theorem partitionLemma_seven_nine : PartitionLemma F 7 9 := by
  exact partitionLemma_of_smallDetected (F := F) (d := 7) (m := 9)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (Zpd.PaperM2.LowBoundary.smallDetectedSourceProperty_odd_of_q_le_four
      (q := 4) (of_decide_eq_true rfl))

/-- On every positive even source boundary, canonical middle connectivity
implies the stronger pure partition lemma. -/
theorem partitionLemma_evenBoundary_of_middle {d : ℕ} (hd : 3 ≤ d)
    (hmid : Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F d) :
    PartitionLemma F d (2 * d - 4) := by
  have hd2 : 2 ≤ d := le_trans (of_decide_eq_true rfl : 2 ≤ 3) hd
  have h6 : 2 * 3 ≤ 2 * d := Nat.mul_le_mul_left 2 hd
  have h3d : 3 < 2 * d :=
    lt_of_lt_of_le (of_decide_eq_true rfl : 3 < 2 * 3) h6
  have h5 : 1 + 4 ≤ 2 * d :=
    Nat.le_of_lt (lt_of_lt_of_le (of_decide_eq_true rfl : 1 + 4 < 2 * 3) h6)
  have hm : 1 ≤ 2 * d - 4 := Nat.le_sub_of_add_le h5
  have hsource : 2 * d - 4 < 2 * d - 3 :=
    Nat.sub_lt_sub_left h3d (of_decide_eq_true rfl : 3 < 4)
  exact partitionLemma_of_sourceMiddle (F := F) (d := d) (m := 2 * d - 4)
    hd2 hm hsource hmid

end Zpd.PaperM2.Integration
