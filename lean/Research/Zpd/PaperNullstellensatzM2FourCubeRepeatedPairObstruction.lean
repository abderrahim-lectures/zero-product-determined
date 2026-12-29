import Research.Zpd.PaperNullstellensatzM2FourCubeUnpairedSeparator
import Research.Zpd.PaperNullstellensatzM2LongCubeRecursive

/-!
# A nonminimum-cover obstruction in the repeated-pair residual

The sharp two-pair branch cancels each mate pair on every minimum transversal
and has an unpaired base move.  It is tempting to strengthen this to detection
on every nonminimum cover.  This file gives an explicit all-field counterexample
to that strengthening.

The two cubes have the same three label pairs and opposite coefficients.  Their
bases differ by swapping the two labels on an external adjacent edge.  External
edge invariance makes every block sum cancel when both swapped labels are
unretained.  Consequently all minimum transversals are undetected, but so is a
nonminimum four-cover containing both endpoints of a cube pair.  In contrast,
the P146 separator theorem detects a four-cover containing a moved label.
Thus nonminimum-cover detection requires retained-label information; it does
not follow from minimum-transversal cancellation and an unpaired move alone.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeRepeatedPairObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeTwoPairCoefficient
open Zpd.PaperM2.FourCubeUnpairedSeparator

set_option maxRecDepth 4000

universe u
variable {F : Type u} [Field F]

/-- Three disjoint adjacent position edges on eight positions. -/
def sharpResidualEdges : List (Edge 8) :=
  [edgeOfIdx (m := 8) 0, edgeOfIdx (m := 8) 2, edgeOfIdx (m := 8) 4]

/-- The external adjacent edge whose two labels move between the two bases. -/
def sharpResidualFreeEdge : Edge 8 := edgeOfIdx (m := 8) 6

/-- The common label matching of the two explicit cubes. -/
def sharpResidualPairs : Finset (Finset (Fin 8)) :=
  {{0, 1}, {2, 3}, {4, 5}}

/-- A nonminimum four-cover: it contains both labels `0,1` of one pair and
neither moved label `6,7`. -/
def sharpResidualAvoidSet : Finset (Fin 8) := {0, 1, 2, 4}

/-- A four-cover containing the moved separator label `6`. -/
def sharpResidualDetectedSet : Finset (Fin 8) := {0, 2, 4, 6}

/-- The three displayed position edges are pairwise disjoint. -/
theorem sharpResidualEdges_disjoint : DisjointEdges sharpResidualEdges := by
  have h02 : EdgeDisjoint (edgeOfIdx (m := 8) 0) (edgeOfIdx (m := 8) 2) := by
    left
    have h : 0 + 1 < 2 := of_decide_eq_true rfl
    exact h
  have h04 : EdgeDisjoint (edgeOfIdx (m := 8) 0) (edgeOfIdx (m := 8) 4) := by
    left
    have h : 0 + 1 < 4 := of_decide_eq_true rfl
    exact h
  have h24 : EdgeDisjoint (edgeOfIdx (m := 8) 2) (edgeOfIdx (m := 8) 4) := by
    left
    have h : 2 + 1 < 4 := of_decide_eq_true rfl
    exact h
  unfold sharpResidualEdges DisjointEdges
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · intro f hf
    exact (List.not_mem_nil hf).elim
  · intro f hf
    have hfEq : f = edgeOfIdx (m := 8) 4 := List.mem_singleton.mp hf
    rw [hfEq]
    exact h24
  · intro f hf
    rcases List.mem_cons.mp hf with hf2 | hf4
    · rw [hf2]
      exact h02
    · have hfEq : f = edgeOfIdx (m := 8) 4 := List.mem_singleton.mp hf4
      rw [hfEq]
      exact h04

/-- The final adjacent edge is disjoint from every cube edge. -/
theorem sharpResidualFreeEdge_external :
    ∀ e ∈ sharpResidualEdges, EdgeDisjoint sharpResidualFreeEdge e := by
  intro e he
  simp only [sharpResidualEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · right
    have h : 0 + 1 < 6 := of_decide_eq_true rfl
    exact h
  · right
    have h : 2 + 1 < 6 := of_decide_eq_true rfl
    exact h
  · right
    have h : 4 + 1 < 6 := of_decide_eq_true rfl
    exact h

/-- The identity-base cube with coefficient one. -/
noncomputable def sharpResidualLeft (F : Type u) [Field F] : CubeTerm F 8 3 :=
  { coeff := 1
    edges := sharpResidualEdges
    base := 1
    disjoint := sharpResidualEdges_disjoint
    length_eq := rfl }

/-- The cube with the two free labels exchanged and the opposite coefficient. -/
noncomputable def sharpResidualRight (F : Type u) [Field F] : CubeTerm F 8 3 :=
  { coeff := -1
    edges := sharpResidualEdges
    base := edgePerm sharpResidualFreeEdge
    disjoint := sharpResidualEdges_disjoint
    length_eq := rfl }

/-- The common label matching has three pairs. -/
theorem card_sharpResidualPairs : sharpResidualPairs.card = 3 := by
  exact of_decide_eq_true rfl

/-- The common label matching is a pair matching. -/
theorem pairMatching_sharpResidualPairs : PairMatching sharpResidualPairs := by
  unfold PairMatching sharpResidualPairs
  exact of_decide_eq_true rfl

/-- The identity base realizes the displayed label matching. -/
theorem cubePairs_sharpResidualLeft :
    cubePairs (sharpResidualLeft F).edges (sharpResidualLeft F).base =
      sharpResidualPairs := by
  unfold cubePairs sharpResidualLeft sharpResidualPairs
  exact of_decide_eq_true rfl

/-- Exchanging the two free labels preserves the displayed label matching. -/
theorem cubePairs_sharpResidualRight :
    cubePairs (sharpResidualRight F).edges (sharpResidualRight F).base =
      sharpResidualPairs := by
  unfold cubePairs sharpResidualRight sharpResidualPairs sharpResidualFreeEdge
  exact of_decide_eq_true rfl

/-- The two explicit cubes have the same label matching. -/
theorem cubePairs_sharpResidual_eq :
    cubePairs (sharpResidualLeft F).edges (sharpResidualLeft F).base =
      cubePairs (sharpResidualRight F).edges (sharpResidualRight F).base := by
  rw [cubePairs_sharpResidualLeft, cubePairs_sharpResidualRight]

/-- The base word moves position six, which lies outside every cube edge. -/
theorem unpairedBaseMove_sharpResidual :
    UnpairedBaseMove (sharpResidualLeft F) (sharpResidualRight F) := by
  refine ⟨6, ?_, ?_⟩
  · intro e he
    change e ∈ sharpResidualEdges at he
    simp only [sharpResidualEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  · change (1 : Equiv.Perm (Fin 8)) 6 ≠ (edgePerm sharpResidualFreeEdge) 6
    exact of_decide_eq_true rfl

/-- A minimum transversal cannot contain a label belonging to none of the
matching pairs.  Erase such a label and refine the resulting cover; the
refinement has too many elements to fit. -/
theorem not_mem_of_minimum_pairCover_of_not_mem_pairs {m : ℕ}
    {P : Finset (Finset (Fin m))} (hP : PairMatching P)
    {T : Finset (Fin m)} {r : Fin m}
    (hTcard : T.card = P.card) (hTcover : PairCover P T)
    (hr : ∀ p ∈ P, r ∉ p) : r ∉ T := by
  intro hrT
  have hcoverErase : PairCover P (T.erase r) := by
    intro p hp
    obtain ⟨x, hx⟩ := hTcover p hp
    have hxP : x ∈ p := (Finset.mem_inter.mp hx).1
    have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
    have hxr : x ≠ r := by
      intro hxr
      subst x
      exact hr p hp hxP
    exact ⟨x, Finset.mem_inter.mpr ⟨hxP, Finset.mem_erase.mpr ⟨hxr, hxT⟩⟩⟩
  obtain ⟨S, hSsub, hScard, _hScover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card hP hcoverErase
  have hcardLe : S.card ≤ (T.erase r).card := Finset.card_le_card hSsub
  have herase : (T.erase r).card = P.card - 1 := by
    rw [Finset.card_erase_of_mem hrT, hTcard]
  have hcardBound : P.card ≤ P.card - 1 := by
    calc
      P.card = S.card := hScard.symm
      _ ≤ (T.erase r).card := hcardLe
      _ = P.card - 1 := herase
  have hTpositive : 0 < T.card := Finset.card_pos.mpr ⟨r, hrT⟩
  have hpositive : 0 < P.card := by
    rw [← hTcard]
    exact hTpositive
  have hsub : P.card - 1 < P.card := Nat.sub_lt hpositive Nat.zero_lt_one
  exact (Nat.not_le_of_gt hsub) hcardBound

/-- If both moved labels are unretained, external-edge block invariance makes
all corresponding block sums equal; the opposite coefficients therefore cancel. -/
theorem not_detected_sharpResidualPair_of_missing (F : Type u) [Field F]
    {U : Finset (Fin 8)} (h6 : (6 : Fin 8) ∉ U) (h7 : (7 : Fin 8) ∉ U) :
    ¬ Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F)) U := by
  intro hdet
  obtain ⟨σ, hσ⟩ := hdet
  apply hσ
  have hbase : partSum (cubeVec (F := F) sharpResidualEdges
      (edgePerm sharpResidualFreeEdge)) U σ =
      partSum (cubeVec (F := F) sharpResidualEdges 1) U σ := by
    have h6' : (1 : Equiv.Perm (Fin 8)) sharpResidualFreeEdge.pos ∉ U := by
      exact h6
    have h7' : (1 : Equiv.Perm (Fin 8)) sharpResidualFreeEdge.succ ∉ U := by
      change (7 : Fin 8) ∉ U
      exact h7
    have h := Zpd.PaperM2.LongCubeRecursive.partSum_cubeVec_base_mul_externalEdge
      (F := F) sharpResidualEdges_disjoint sharpResidualFreeEdge_external
      (1 : Equiv.Perm (Fin 8)) h6' h7' σ
    simpa only [one_mul] using h
  rw [partSum_add]
  unfold eval
  rw [partSum_smul, partSum_smul]
  change (1 : F) * partSum (cubeVec (F := F) sharpResidualEdges 1) U σ +
    (-1 : F) * partSum (cubeVec (F := F) sharpResidualEdges
      (edgePerm sharpResidualFreeEdge)) U σ = 0
  rw [one_mul, hbase, neg_one_mul, add_neg_cancel]

/-- Both moved labels are absent from every minimum transversal, so the mate
pair is undetected on every minimum transversal of its common matching. -/
theorem not_detected_sharpResidualPair_on_minimumTransversals (F : Type u) [Field F]
    {T : Finset (Fin 8)} (hTcard : T.card = 3)
    (hTcover : PairCover sharpResidualPairs T) :
    ¬ Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F)) T := by
  have hfree : ∀ p ∈ sharpResidualPairs, (6 : Fin 8) ∉ p ∧ (7 : Fin 8) ∉ p := by
    intro p hp
    simp only [sharpResidualPairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  have hTcard' : T.card = sharpResidualPairs.card := by
    rw [hTcard, card_sharpResidualPairs]
  have h6 : (6 : Fin 8) ∉ T :=
    not_mem_of_minimum_pairCover_of_not_mem_pairs pairMatching_sharpResidualPairs
      hTcard' hTcover (fun p hp => (hfree p hp).1)
  have h7 : (7 : Fin 8) ∉ T :=
    not_mem_of_minimum_pairCover_of_not_mem_pairs pairMatching_sharpResidualPairs
      hTcard' hTcover (fun p hp => (hfree p hp).2)
  exact not_detected_sharpResidualPair_of_missing F h6 h7

/-- The avoid set is a nonminimum four-cover on which the mate pair is still
undetected. -/
theorem not_detected_sharpResidualPair_avoidSet (F : Type u) [Field F] :
    sharpResidualAvoidSet.card = 4 ∧
      PairCover sharpResidualPairs sharpResidualAvoidSet ∧
      ¬ Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F))
        sharpResidualAvoidSet := by
  have hcard : sharpResidualAvoidSet.card = 4 := of_decide_eq_true rfl
  have hcover : PairCover sharpResidualPairs sharpResidualAvoidSet := by
    unfold PairCover sharpResidualPairs sharpResidualAvoidSet
    exact of_decide_eq_true rfl
  have h6 : (6 : Fin 8) ∉ sharpResidualAvoidSet := of_decide_eq_true rfl
  have h7 : (7 : Fin 8) ∉ sharpResidualAvoidSet := of_decide_eq_true rfl
  exact ⟨hcard, hcover, not_detected_sharpResidualPair_of_missing F h6 h7⟩

/-- Label six is a free-label separator between the two explicit bases. -/
theorem freeLabelSeparator_sharpResidual_six :
    FreeLabelSeparator (sharpResidualLeft F) (sharpResidualRight F) 6 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    change e ∈ sharpResidualEdges at he
    simp only [sharpResidualEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  · intro e he
    change e ∈ sharpResidualEdges at he
    simp only [sharpResidualEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    · exact ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
  · change (1 : Equiv.Perm (Fin 8)).symm 6 ≠ (edgePerm sharpResidualFreeEdge).symm 6
    exact of_decide_eq_true rfl

/-- The separator detects the same mate pair on the displayed four-cover. -/
theorem detected_sharpResidualPair_detectedSet (F : Type u) [Field F] :
    sharpResidualDetectedSet.card = 4 ∧
      PairCover sharpResidualPairs sharpResidualDetectedSet ∧
      Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F))
        sharpResidualDetectedSet := by
  have hcard : sharpResidualDetectedSet.card = 4 := of_decide_eq_true rfl
  have hcover : PairCover sharpResidualPairs sharpResidualDetectedSet := by
    unfold PairCover sharpResidualPairs sharpResidualDetectedSet
    exact of_decide_eq_true rfl
  have hcoverLeft : PairCover
      (cubePairs (sharpResidualLeft F).edges (sharpResidualLeft F).base)
      sharpResidualDetectedSet := by
    rw [cubePairs_sharpResidualLeft]
    exact hcover
  have h6 : (6 : Fin 8) ∈ sharpResidualDetectedSet := of_decide_eq_true rfl
  have hdet := detected_pair_of_freeLabelSeparator
    (sharpResidualLeft F) (sharpResidualRight F)
    freeLabelSeparator_sharpResidual_six one_ne_zero hcoverLeft h6
  exact ⟨hcard, hcover, hdet⟩

/-- **Sharp repeated-pair obstruction.**  Minimum-transversal cancellation and
an unpaired move coexist with an undetected nonminimum four-cover and a detected
four-cover.  Hence there is no general 'all nonminimum covers are detected'
continuation of the P146 separator argument. -/
theorem sharpResidual_nonminimum_detection_obstruction (F : Type u) [Field F] :
    sharpResidualPairs.card = 3 ∧
    cubePairs (sharpResidualLeft F).edges (sharpResidualLeft F).base =
      sharpResidualPairs ∧
    cubePairs (sharpResidualRight F).edges (sharpResidualRight F).base =
      sharpResidualPairs ∧
    (sharpResidualLeft F).coeff ≠ 0 ∧ (sharpResidualRight F).coeff ≠ 0 ∧
    UnpairedBaseMove (sharpResidualLeft F) (sharpResidualRight F) ∧
    (∀ T : Finset (Fin 8), T.card = 3 → PairCover sharpResidualPairs T →
      ¬ Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F)) T) ∧
    (sharpResidualAvoidSet.card = 4 ∧
      PairCover sharpResidualPairs sharpResidualAvoidSet ∧
      ¬ Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F))
        sharpResidualAvoidSet) ∧
    (sharpResidualDetectedSet.card = 4 ∧
      PairCover sharpResidualPairs sharpResidualDetectedSet ∧
      Detected (eval (sharpResidualLeft F) + eval (sharpResidualRight F))
        sharpResidualDetectedSet) := by
  have hrightCoeff : (sharpResidualRight F).coeff ≠ 0 := by
    change (-1 : F) ≠ 0
    exact neg_ne_zero.mpr one_ne_zero
  exact ⟨card_sharpResidualPairs, cubePairs_sharpResidualLeft,
    cubePairs_sharpResidualRight, one_ne_zero, hrightCoeff,
    unpairedBaseMove_sharpResidual,
    fun T hTcard hTcover =>
      not_detected_sharpResidualPair_on_minimumTransversals F hTcard hTcover,
    not_detected_sharpResidualPair_avoidSet F,
    detected_sharpResidualPair_detectedSet F⟩

end Zpd.PaperM2.FourCubeRepeatedPairObstruction
