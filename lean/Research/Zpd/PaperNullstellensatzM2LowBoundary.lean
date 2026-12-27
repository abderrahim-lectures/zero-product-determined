import Research.Zpd.PaperNullstellensatzM2SourceReduction
import Research.Zpd.PaperNullstellensatzM2BlockAscent
import Research.Zpd.PaperNullstellensatzM2Suspension

/-!
# Low even and odd boundaries from detected-set deletion

Every nonzero coefficient vector detects the universal label set, because
universal blocks are singletons.  Canonical immediate deletion lowers such a
detected set to the middle cardinality.  At the low even and odd boundaries
the resulting detected set satisfies the strict parity-cover bound, so the
source theorem follows directly without a middle-connectivity assertion.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.LowBoundary

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Integration

variable {F : Type*} [Field F]

universe u

/-- A nonzero coefficient vector detects `univ`: universal blocks are
singletons, so a nonzero coefficient is itself a nonzero universal block sum. -/
lemma detected_univ_of_ne_zero {m : ℕ} {α : Equiv.Perm (Fin m) → F}
    (hα : α ≠ 0) : Detected α (Finset.univ : Finset (Fin m)) := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hα
  refine ⟨σ, ?_⟩
  rw [partSum_of_singleton α (U := (Finset.univ : Finset (Fin m))) (σ := σ)
    (fun τ hτ => (sameBlock_univ_eq hτ).symm)]
  simpa only [Pi.zero_apply] using hσ

/-- At even length `2*q`, every nonzero coefficient vector has a detected
`q`-subset.  The cover theorem iterates immediate deletion from `univ`; the
inequality `2*q < 2*s` is exactly `q < s`. -/
lemma exists_detected_card_even {q : ℕ} (α : Equiv.Perm (Fin (2 * q)) → F)
    (hα : α ≠ 0) : ∃ T : Finset (Fin (2 * q)), T.card = q ∧ Detected α T := by
  have huniv : Detected α (Finset.univ : Finset (Fin (2 * q))) :=
    detected_univ_of_ne_zero hα
  have hdelete : ImmediateDetectedDeletion α q (2 * q) := by
    intro W _hWle _hqW hmW hWdet
    exact immediateDeletionProperty_of_gridDeletion F (2 * q) α W hmW hWdet
  have hcover : DetectedSubsetCover α q (2 * q) :=
    detectedSubsetCover_of_immediateDetectedDeletion (by omega)
      (fun s hs => by omega) hdelete
  obtain ⟨T, hTcard, hTdet, _hTsub⟩ := hcover Finset.univ (by simp) huniv
  exact ⟨T, hTcard, hTdet⟩

/-- At odd length `2*q+1`, every nonzero coefficient vector has a detected
`q`-subset.  Immediate deletion applies down to cardinality `q`, since
`2*q+1 < 2*(q+1)`; it need not apply at the following step. -/
lemma exists_detected_card_odd {q : ℕ} (α : Equiv.Perm (Fin (2 * q + 1)) → F)
    (hα : α ≠ 0) : ∃ T : Finset (Fin (2 * q + 1)), T.card = q ∧ Detected α T := by
  have huniv : Detected α (Finset.univ : Finset (Fin (2 * q + 1))) :=
    detected_univ_of_ne_zero hα
  have hdelete : ImmediateDetectedDeletion α q (2 * q + 1) := by
    intro W _hWle _hqW hmW hWdet
    exact immediateDeletionProperty_of_gridDeletion F (2 * q + 1) α W hmW hWdet
  have hcover : DetectedSubsetCover α q (2 * q + 1) :=
    detectedSubsetCover_of_immediateDetectedDeletion (by omega)
      (fun s hs => by omega) hdelete
  obtain ⟨T, hTcard, hTdet, _hTsub⟩ := hcover Finset.univ (by simp) huniv
  exact ⟨T, hTcard, hTdet⟩

/-- The low even boundary has the canonical small-detected source property.
The total-sum hypothesis is not needed for detected-set existence. -/
theorem smallDetectedSourceProperty_even_of_q_le_three {q : ℕ} (hq : q ≤ 3) :
    SmallDetectedSourceProperty F (q + 2) (2 * q) := by
  intro f _hfTotal hf
  obtain ⟨T, hTcard, hTdet⟩ := exists_detected_card_even f hf
  refine ⟨T, hTdet, ?_⟩
  rw [hTcard, Nat.mul_add]
  have hq4 : q < 4 := Nat.lt_succ_of_le hq
  exact Nat.add_lt_add_left hq4 (2 * q)

/-- Direct source theorem at even length `2*q` and matrix size `q+2`, for
`q ≤ 3`.  This uses parity synchronization, not `MiddleConnected`. -/
theorem paper_thm_source_even_of_q_le_three {q : ℕ} (hq : q ≤ 3) :
    Zpd.PaperM2.paper_thm_source_statement F (q + 2) (2 * q) := by
  exact paper_thm_source_of_smallDetected (smallDetectedSourceProperty_even_of_q_le_three hq)

/-- The low odd boundary has the canonical small-detected source property.
For a detected `q`-set, `2*q+1+q < 2*(q+3)` follows from `q ≤ 4`. -/
theorem smallDetectedSourceProperty_odd_of_q_le_four {q : ℕ} (hq : q ≤ 4) :
    SmallDetectedSourceProperty F (q + 3) (2 * q + 1) := by
  intro f _hfTotal hf
  obtain ⟨T, hTcard, hTdet⟩ := exists_detected_card_odd f hf
  refine ⟨T, hTdet, ?_⟩
  rw [hTcard, Nat.add_assoc, Nat.add_comm 1 q, Nat.mul_add]
  have hq5 : q + 1 < 6 := Nat.succ_lt_succ (Nat.lt_succ_of_le hq)
  exact Nat.add_lt_add_left hq5 (2 * q)

/-- Direct source theorem at odd length `2*q+1` and matrix size `q+3`, for
`q ≤ 4`.  This uses parity synchronization, not `MiddleConnected`. -/
theorem paper_thm_source_odd_of_q_le_four {q : ℕ} (hq : q ≤ 4) :
    Zpd.PaperM2.paper_thm_source_statement F (q + 3) (2 * q + 1) := by
  exact paper_thm_source_of_smallDetected (smallDetectedSourceProperty_odd_of_q_le_four hq)

/-- At middle cardinality zero there is only the empty vertex, so every
required path is reflexive. -/
theorem middleConnected_zero {m u : ℕ} (α : Equiv.Perm (Fin m) → F) :
    MiddleConnected α 0 u := by
  intro T V hTcard hVcard _hTdet _hVdet
  have hT : T = ∅ := Finset.card_eq_zero.mp hTcard
  have hV : V = ∅ := Finset.card_eq_zero.mp hVcard
  subst T
  subst V
  exact Relation.ReflTransGen.refl

/-- On two labels, any two detected singleton vertices form one middle step:
their union has cardinality at most two. -/
theorem middleConnected_one_fin_two (α : Equiv.Perm (Fin 2) → F) :
    MiddleConnected α 1 2 := by
  intro T V hTcard hVcard hTdet hVdet
  apply Relation.ReflTransGen.single
  refine ⟨hTcard, hVcard, hTdet, hVdet, ?_⟩
  have hcard := Finset.card_le_card
    (Finset.subset_univ (T ∪ V) : T ∪ V ⊆ (Finset.univ : Finset (Fin 2)))
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

/-- The canonical even-boundary predicate at `d=2` reduces to middle level
zero. -/
theorem evenBoundaryMiddleConnected_two :
    Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F 2 := by
  unfold Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected
    Integration.SourceZeroTotalMiddleConnected
  intro _hd _hm _hsource f _hfTotal
  convert middleConnected_zero (F := F) (m := 0) (u := 0) f using 1
  rfl

/-- The canonical even-boundary predicate at `d=3` reduces to singleton
middle vertices on two labels. -/
theorem evenBoundaryMiddleConnected_three :
    Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F 3 := by
  unfold Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected
    Integration.SourceZeroTotalMiddleConnected
  intro _hd _hm _hsource f _hfTotal
  convert middleConnected_one_fin_two (F := F) f using 1
  rfl

/-- Block ascent with boundary hypotheses restricted to matrix size at most
five.  This is the same parity split as the canonical unrestricted wrapper;
the upper bound is propagated to the smaller boundary dimension. -/
theorem paper_thm_source_of_boundary_le_five
    (hEven : ∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d → d ≤ 5 →
      Zpd.PaperM2.paper_thm_source_statement F d (2 * d - 4))
    (hOdd : ∀ (F : Type u) [Field F] (d : ℕ), 3 ≤ d → d ≤ 5 →
      Zpd.PaperM2.paper_thm_source_statement F d (2 * d - 5))
    (F : Type u) [Field F] (d m : ℕ) (hd5 : d ≤ 5) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource
  have hm_bound : m ≤ 2 * d - 4 := by omega
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hk2 : 2 ≤ r + 2 := by omega
    have hkd : r + 2 ≤ d := by omega
    have hsource_k : m < 2 * (r + 2) - 3 := by omega
    have hb : m = 2 * (r + 2) - 4 := by omega
    refine Zpd.PaperM2.BlockAscent.paper_thm_source_of_small_dim F hk2 hkd hsource_k ?_ hd hsource
    rw [hb]
    exact hEven F (r + 2) hk2 (hkd.trans hd5)
  · have hk2 : 2 ≤ r + 3 := by omega
    have hk3 : 3 ≤ r + 3 := by omega
    have hkd : r + 3 ≤ d := by omega
    have hsource_k : m < 2 * (r + 3) - 3 := by omega
    have hb : m = 2 * (r + 3) - 5 := by omega
    refine Zpd.PaperM2.BlockAscent.paper_thm_source_of_small_dim F hk2 hkd hsource_k ?_ hd hsource
    rw [hb]
    exact hOdd F (r + 3) hk3 (hkd.trans hd5)

/-- The corrected source theorem is proved unconditionally for every field,
 every source-range degree, and every matrix size `d ≤ 5`. -/
theorem paper_thm_source_of_le_five (F : Type u) [Field F] (d m : ℕ) (hd5 : d ≤ 5) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply paper_thm_source_of_boundary_le_five ?_ ?_ F d m hd5
  · intro F _inst d hd hd5
    have h := paper_thm_source_even_of_q_le_three (F := F) (q := d - 2) (by omega)
    rw [Nat.sub_add_cancel hd] at h
    convert h using 1
    have hdeg : 2 * d - 4 = 2 * (d - 2) := by omega
    exact hdeg
  · intro F _inst d hd hd5
    have h := paper_thm_source_odd_of_q_le_four (F := F) (q := d - 3) (by omega)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ d)] at h
    convert h using 1
    have hdeg : 2 * d - 5 = 2 * (d - 3) + 1 := by omega
    exact hdeg

end Zpd.PaperM2.LowBoundary
