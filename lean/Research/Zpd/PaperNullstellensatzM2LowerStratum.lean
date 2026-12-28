import Research.Zpd.PaperNullstellensatzM2MinimalComplement
import Research.Zpd.PaperNullstellensatzM2CubeFiltration
import Research.Zpd.PaperNullstellensatzM2EvenBoundaryEquivalence
import Research.Zpd.PaperNullstellensatzM2CubeSurvival
import Research.Zpd.PaperNullstellensatzM2MatchingCompletion

/-!
# A lower-detected-set reduction at the even boundary

At middle level `q`, suppose the smallest detected sets have size `q - 1`,
every detected `q`-set contains a detected `(q - 1)`-set, and those lower
sets are connected by the canonical union steps.  Then all inclusion-minimal
detected sets have size exactly `q - 1`, so the canonical minimal-detected
union reduction proves middle connectivity.

We also prove a cancellation-free combinatorial connector for minimum
transversals: two `(q - 1)`-matchings on `2*q` labels have minimum
transversals contained in one common `q`-set.  This controls the union of
constituent transversal families without asserting that those transversals
survive cancellation in a cube sum.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.LowerStratum

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]

/-- In the stated lower-stratum hypotheses, every inclusion-minimal detected
set has cardinality exactly `q - 1`.  The half-cardinality bound excludes
size `q + 1`, the no-minimal-middle hypothesis excludes size `q`, and the
small-set hypothesis excludes all smaller sizes. -/
lemma card_eq_pred_of_minimalDetected {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hsmall : ∀ U : Finset (Fin (2 * q)), U.card < q - 1 → ¬ Detected α U)
    (hmiddle : ∀ U : Finset (Fin (2 * q)), U.card = q → Detected α U →
      ∃ S : Finset (Fin (2 * q)), S ⊆ U ∧ S.card = q - 1 ∧ Detected α S)
    (hmin : MinimalDetected α T) : T.card = q - 1 := by
  -- The general minimal-detected mass bound gives `T.card ≤ q`.
  have hle : T.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hmin
  -- No minimal detected set can lie strictly below the lower stratum.
  have hnotSmall : ¬ T.card < q - 1 := by
    intro hcard
    exact hsmall T hcard hmin.1
  -- A detected `q`-set has a proper detected lower subset by assumption,
  -- contradicting inclusion-minimality.
  have hneMiddle : T.card ≠ q := by
    intro hcard
    obtain ⟨S, hST, hScard, hSdet⟩ := hmiddle T hcard hmin.1
    have hSproper : S ⊂ T := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hST, ?_⟩
      intro heq
      have hcontra : q - 1 = q := by
        calc
          q - 1 = S.card := hScard.symm
          _ = T.card := by rw [heq]
          _ = q := hcard
      have hlt : q - 1 < q :=
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hq) Nat.zero_lt_one
      exact (Nat.ne_of_lt hlt) hcontra
    exact hmin.2 S hSproper hSdet
  -- The three bounds leave only cardinality `q - 1`.
  have hge : q - 1 ≤ T.card := Nat.le_of_not_lt hnotSmall
  have hlt : T.card < q := lt_of_le_of_ne hle hneMiddle
  exact Nat.le_antisymm (Nat.le_sub_one_of_lt hlt) hge

/-- Lower-stratum union connectivity implies even-boundary middle
connectivity.  The lower connectivity relation uses the same `UnionStep`
budget as the canonical detected-union theorem, so no graph transport is
needed after identifying all minimal detected sets. -/
theorem middleConnected_of_lowerStratum {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (hsmall : ∀ U : Finset (Fin (2 * q)), U.card < q - 1 → ¬ Detected α U)
    (hmiddle : ∀ U : Finset (Fin (2 * q)), U.card = q → Detected α U →
      ∃ S : Finset (Fin (2 * q)), S ⊆ U ∧ S.card = q - 1 ∧ Detected α S)
    (hconn : ∀ T V : Finset (Fin (2 * q)),
      T.card = q - 1 → V.card = q - 1 → Detected α T → Detected α V →
      Relation.ReflTransGen (UnionStep α (q + 2)) T V) :
    MiddleConnected α q (q + 1) := by
  apply middleConnected_of_detectedUnionConnected_even
  apply detectedUnionConnected_iff_minimalDetectedUnionConnected.mpr
  intro T V hTmin hVmin _hTallowed _hVallowed
  have hTcard : T.card = q - 1 :=
    card_eq_pred_of_minimalDetected hq hsmall hmiddle hTmin
  have hVcard : V.card = q - 1 :=
    card_eq_pred_of_minimalDetected hq hsmall hmiddle hVmin
  exact hconn T V hTcard hVcard hTmin.1 hVmin.1

/-- Two `(q - 1)`-matchings on `2*q` labels have minimum transversals `T`
and `S` lying in a common `q`-set.  In particular `(T ∪ S).card ≤ q`, which
is stronger than the lower-stratum union budget `q + 2`. -/
theorem exists_near_transversals_pairMatching {q : ℕ}
    {P R : Finset (Finset (Fin (2 * q)))}
    (hP : PairMatching P) (hR : PairMatching R)
    (hPcard : P.card = q - 1) (hRcard : R.card = q - 1) :
    ∃ T S : Finset (Fin (2 * q)),
      T.card = q - 1 ∧ S.card = q - 1 ∧
      PairCover P T ∧ PairCover R S ∧ (T ∪ S).card ≤ q := by
  -- Start with a common middle cover supplied by matching completion.
  obtain ⟨W, hWcard, hWP, hWR⟩ := exists_common_cover_pairMatching hP hR
  -- Minimum transversals can be chosen inside any cover of a pair matching.
  obtain ⟨T, hTW, hTcardP, hTP⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hP hWP
  obtain ⟨S, hSW, hScardR, hSR⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hR hWR
  have hTcard : T.card = q - 1 := hTcardP.trans hPcard
  have hScard : S.card = q - 1 := hScardR.trans hRcard
  refine ⟨T, S, hTcard, hScard, hTP, hSR, ?_⟩
  -- Both chosen transversals remain inside the original common `q`-set.
  have hunionSub : T ∪ S ⊆ W := Finset.union_subset hTW hSW
  have hcardLe := Finset.card_le_card hunionSub
  rw [hWcard] at hcardLe
  exact hcardLe

open Zpd.PaperM2.CubeFiltration

/-- A detected middle cover of a top cube is inclusion-minimal detected:
every proper subset has fewer than `q` labels and therefore misses a cube
edge, so all of its staircase block sums vanish. -/
lemma minimalDetected_topCube_of_middle_cover {q : ℕ} (w : Equiv.Perm (Fin (2 * q)))
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q)
    (hTcover : PairCover (slotPairs w) T) :
    MinimalDetected (topCube (F := F) w) T := by
  have hTdet : Detected (topCube (F := F) w) T := by
    apply detected_cubeVec_of_edgeCover (topEdgeList q)
      (disjointEdges_topEdgeList q) w T
    exact edgeCover_top_of_pairCover_slotPairs w T hTcover
  refine ⟨hTdet, ?_⟩
  intro A hAT hAdet
  obtain ⟨σ, hσ⟩ := hAdet
  have hAcard : A.card < q := by
    calc
      A.card < T.card := Finset.card_lt_card hAT
      _ = q := hTcard
  have hlen : (topEdgeList q).length = q := by
    exact by simp only [topEdgeList, List.length_ofFn]
  have hzero :=
    Zpd.PaperM2.CubeFiltrationKernel.partSum_cubeVec_eq_zero_of_card_lt (F := F)
      (disjointEdges_topEdgeList q) hlen w hAcard σ
  exact hσ hzero

/-- Exact lower-depth cube expansions can have minimal detected middle sets.
Indeed every standard top `q`-cube belongs to the exact `(q - 1)`-cube span
for `q ≥ 2`, while its middle transversals are minimal detected.  This is a
certified limitation of `middleConnected_of_lowerStratum`: its no-minimal-
middle input does not follow from membership in the lower exact cube span. -/
theorem exists_pred_cubeSpan_minimalDetected_middle {q : ℕ} (hq : 2 ≤ q)
    (w : Equiv.Perm (Fin (2 * q))) :
    ∃ α : Equiv.Perm (Fin (2 * q)) → F,
      α ∈ Zpd.PaperM2.CubeFiltrationKernel.cubeSpan F (2 * q) (q - 1) ∧
      ∃ T : Finset (Fin (2 * q)), T.card = q ∧ MinimalDetected α T := by
  have hlen : (topEdgeList q).length = q := by
    exact by simp only [topEdgeList, List.length_ofFn]
  -- A top cube annihilates every staircase marginal of size below `q - 1`.
  have hkernel : Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel
      (topCube (F := F) w) (q - 1) := by
    intro U hU σ
    have hUq : U.card < q := lt_of_lt_of_le hU (Nat.sub_le q 1)
    exact Zpd.PaperM2.CubeFiltrationKernel.partSum_cubeVec_eq_zero_of_card_lt (F := F)
      (disjointEdges_topEdgeList q) hlen w hUq σ
  -- The cube-filtration equality then supplies an exact `(q - 1)`-cube
  -- expansion, without constructing its (possibly cancelling) coefficients.
  have hqpos : 1 ≤ q - 1 :=
    Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hq)
  have hmem : topCube (F := F) w ∈
      Zpd.PaperM2.CubeFiltrationKernel.cubeSpan F (2 * q) (q - 1) :=
    Zpd.PaperM2.CubeFiltrationKernel.lowMarginKernel_le_cubeSpan hqpos hkernel
  -- Matching completion supplies a middle transversal of the top matching.
  obtain ⟨T, hTcard, hTcover, _hTcover'⟩ := exists_common_cover_pairMatching
    (spanningPairMatching_slotPairs w).1 (spanningPairMatching_slotPairs w).1
  exact ⟨topCube (F := F) w, hmem, T, hTcard,
    minimalDetected_topCube_of_middle_cover w hTcard hTcover⟩

end Zpd.PaperM2.LowerStratum
