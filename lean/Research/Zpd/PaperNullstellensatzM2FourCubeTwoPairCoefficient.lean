import Research.Zpd.PaperNullstellensatzM2FourCubeGeometry
import Research.Zpd.PaperNullstellensatzM2MinimumTransversal
import Research.Zpd.PaperNullstellensatzM2ThreeCubeHigher

/-!
# Coefficient cancellation in the four-cube two-pair alternative

Suppose four nonzero signed depth-three cubes split into two repeated
matching pairs, with different matchings `P` and `Q`.  A minimum transversal
of `P` which does not cover `Q` isolates the `P`-pair from the `Q`-pair.
Higher detection forces the `P`-pair to cancel there.  Uniform detection on
minimum transversals then makes the `P`-pair cancel on every minimum
transversal of `P`; the symmetric argument handles the `Q`-pair.

Cancellation on a common cover has an exact coefficient consequence.  Either
the two signed cubes cancel identically, or their base words differ at a
position outside every cube edge.  The latter possibility is genuine: minimum
transversals contain no unpaired label, so they cannot exclude this free-base
movement.  If either pair cancels identically, the four-cube sum is just a
two-cube sum and is therefore middle-connected.  Thus the only unresolved
two-pair case has an explicit unpaired base move in each pair.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeTwoPairCoefficient

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.TwoCubeCancellation
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.FourCubeGeometry
open Zpd.PaperM2.MinimumTransversal

universe u
variable {F : Type u} [Field F]

/-- The base word of `D` moves a position which is unpaired in the cube `C`.
This is a conclusion of cancellation, not an added genericity hypothesis. -/
def UnpairedBaseMove {m t : ℕ} (C D : CubeTerm F m t) : Prop :=
  ∃ i : Fin m, (∀ e ∈ C.edges, i ≠ e.pos ∧ i ≠ e.succ) ∧ C.base i ≠ D.base i

/-- If two nonzero signed cubes cancel on a common covered set, then either
they cancel identically or their base words move an unpaired position.  When
no unpaired position moves, cancellation identifies the edge lists and all
paired labels, so the unsigned cubes agree up to a nonzero sign.  A nonzero
resulting scalar would detect the common cover, forcing that scalar to be
zero. -/
theorem eq_zero_or_unpairedBaseMove_of_not_detected_eval_add_eval
    {m t : ℕ} (C D : CubeTerm F m t) (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0)
    {T : Finset (Fin m)} (hTC : PairCover (cubePairs C.edges C.base) T)
    (hTD : PairCover (cubePairs D.edges D.base) T)
    (hnot : ¬ Detected (eval C + eval D) T) :
    eval C + eval D = 0 ∨ UnpairedBaseMove C D := by
  let c : F := C.coeff⁻¹ * D.coeff
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hC) hD
  have hvec : eval C + eval D = C.coeff •
      (cubeVec (F := F) C.edges C.base + c • cubeVec (F := F) D.edges D.base) := by
    unfold eval c
    rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hC, one_mul]
  have hnorm : ¬ Detected (cubeVec (F := F) C.edges C.base +
      c • cubeVec (F := F) D.edges D.base) T := by
    intro hdet
    apply hnot
    rw [hvec]
    exact (detected_smul_iff_of_ne_zero hC T).mpr hdet
  obtain ⟨hEset, hpairs⟩ := edgeSet_and_pairs_eq_of_not_detected_add_smul
    C.disjoint D.disjoint C.base D.base hc
    (edgeCover_of_pairCover_cubePairs hTC) (edgeCover_of_pairCover_cubePairs hTD)
    hnorm
  by_cases hfreeFixed : ∀ i : Fin m,
      (∀ e ∈ C.edges, i ≠ e.pos ∧ i ≠ e.succ) → C.base i = D.base i
  · left
    have hpairD : ∀ e ∈ D.edges,
        ({C.base e.pos, C.base e.succ} : Finset (Fin m)) =
          {D.base e.pos, D.base e.succ} := by
      intro e heD
      have heC : e ∈ C.edges := by
        have hmem : e ∈ D.edges.toFinset := List.mem_toFinset.mpr heD
        rw [← hEset] at hmem
        exact List.mem_toFinset.mp hmem
      have hlabel := (hpairs e heC).1
      rw [edgeLabelPair_eq_pair, edgeLabelPair_eq_pair] at hlabel
      exact hlabel
    have hfreeD : ∀ i : Fin m,
        (∀ e ∈ D.edges, i ≠ e.pos ∧ i ≠ e.succ) → C.base i = D.base i := by
      intro i hiD
      apply hfreeFixed i
      intro e heC
      exact hiD e (hpairs e heC).2
    have hreconstruct := flipWord_reconstruct D.disjoint C.base D.base hfreeD hpairD
    let S : List (Edge m) := D.edges.filter (fun e => decide (D.base e.pos ≠ C.base e.pos))
    have hSsub : ∀ e ∈ S, e ∈ D.edges := by
      intro e he
      exact (List.mem_filter.mp he).1
    obtain ⟨s, hs, hcubeD⟩ := flipWord_cubeVec_eq_smul (F := F)
      D.disjoint C.base S hSsub
    have hcubeD' : cubeVec (F := F) D.edges D.base =
        s • cubeVec (F := F) D.edges C.base := by
      rw [← hreconstruct]
      exact hcubeD
    have hperm : List.Perm C.edges D.edges :=
      List.perm_of_nodup_nodup_toFinset_eq
        (nodup_of_disjointEdges C.disjoint) (nodup_of_disjointEdges D.disjoint) hEset
    have hcubeCD : cubeVec (F := F) D.edges C.base =
        cubeVec (F := F) C.edges C.base :=
      (cubeVec_eq_of_perm hperm C.disjoint D.disjoint C.base).symm
    have hDeval : eval D = (D.coeff * s) • cubeVec (F := F) C.edges C.base := by
      unfold eval
      rw [hcubeD', hcubeCD, smul_smul]
    let k : F := C.coeff + D.coeff * s
    have hsum : eval C + eval D = k • cubeVec (F := F) C.edges C.base := by
      rw [hDeval]
      unfold eval
      dsimp only [k]
      rw [add_smul]
    by_cases hk : k = 0
    · rw [hsum, hk, zero_smul]
    · have hcubeDet : Detected (cubeVec (F := F) C.edges C.base) T :=
        (matchingDetected_cubeVec C.disjoint C.base T).mpr hTC
      have hpairDet : Detected (eval C + eval D) T := by
        rw [hsum]
        exact (detected_smul_iff_of_ne_zero hk T).mpr hcubeDet
      exact (hnot hpairDet).elim
  · right
    push Not at hfreeFixed
    obtain ⟨i, hi, hne⟩ := hfreeFixed
    exact ⟨i, hi, hne⟩

/-- In a genuine two-pair configuration, the left pair is undetected on every
minimum transversal of its own matching.  One such transversal misses the
second matching; there, detection of the left pair would detect the whole
four-cube sum on a triple, contrary to higher detection.  The common-matching
edge-flip theorem transports cancellation to all the other minimum
transversals. -/
theorem not_detected_leftPair_on_minimumTransversals_of_twoPairs
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    ∀ T : Finset (Fin (2 * q)), T.card = (cubePairs C.edges C.base).card →
      PairCover (cubePairs C.edges C.base) T → ¬ Detected (eval C + eval D) T := by
  have hnotAll : ¬ (∀ T : Finset (Fin (2 * q)),
      T.card = (cubePairs C.edges C.base).card →
        PairCover (cubePairs C.edges C.base) T →
          PairCover (cubePairs E.edges E.base) T) := by
    intro hall
    apply hCE
    exact (pairMatching_eq_of_forall_minimumCover
      (pairMatching_cubePairs C.disjoint C.base)
      (pairMatching_cubePairs E.disjoint E.base)
      (by rw [card_cubePairs_three C, card_cubePairs_three E]) hall).symm
  push Not at hnotAll
  obtain ⟨T₀, hT₀card, hT₀C, hT₀E⟩ := hnotAll
  have hT₀three : T₀.card = 3 := hT₀card.trans (card_cubePairs_three C)
  have hEnot : ¬ Detected (eval E) T₀ :=
    not_detected_eval_of_not_pairCover E hE hT₀E
  have hTGnot : ¬ PairCover (cubePairs G.edges G.base) T₀ := by
    intro hTG
    apply hT₀E
    rw [hEG]
    exact hTG
  have hGnot : ¬ Detected (eval G) T₀ :=
    not_detected_eval_of_not_pairCover G hG hTGnot
  have hEGnot : ¬ Detected (eval E + eval G) T₀ :=
    not_detected_add_pair hEnot hGnot
  have hCDnot₀ : ¬ Detected (eval C + eval D) T₀ := by
    intro hCDdet
    have hsum := detected_add_left_of_not_detected_right hCDdet hEGnot
    have hdet : Detected (eval C + eval D + eval E + eval G) T₀ := by
      simpa only [add_assoc] using hsum
    have hgt := hhigher T₀ hdet
    rw [hT₀three] at hgt
    exact (Nat.lt_irrefl 3) hgt
  intro T hTcard hTC
  have hmatch : ∀ X ∈ [C, D], cubePairs X.edges X.base = cubePairs C.edges C.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rfl
    · exact hCD.symm
  have hiff := detected_evalList_iff_of_common_matching_of_minimalCover
    [C, D] hmatch (pairMatching_cubePairs C.disjoint C.base)
    hT₀card hTcard hT₀C hTC
  have hlistNot₀ : ¬ Detected (evalList [C, D]) T₀ := by
    simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hCDnot₀
  have hlistNot : ¬ Detected (evalList [C, D]) T := by
    intro hdet
    exact hlistNot₀ (hiff.mpr hdet)
  simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hlistNot

/-- Both repeated pairs cancel on all minimum transversals of their respective
matchings.  The second conclusion is the first-pair theorem applied after
exchanging the two pairs. -/
theorem not_detected_pairs_on_minimumTransversals_of_twoPairs
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (∀ T : Finset (Fin (2 * q)), T.card = (cubePairs C.edges C.base).card →
      PairCover (cubePairs C.edges C.base) T → ¬ Detected (eval C + eval D) T) ∧
    (∀ T : Finset (Fin (2 * q)), T.card = (cubePairs E.edges E.base).card →
      PairCover (cubePairs E.edges E.base) T → ¬ Detected (eval E + eval G) T) := by
  have hleft := not_detected_leftPair_on_minimumTransversals_of_twoPairs
    C D E G hhigher hCD hEG hCE hC hD hE hG
  have hhigherSwap : ∀ T : Finset (Fin (2 * q)),
      Detected (eval E + eval G + eval C + eval D) T → 3 < T.card := by
    intro T hdet
    apply hhigher T
    have heq : eval E + eval G + eval C + eval D =
        eval C + eval D + eval E + eval G := by
      abel
    rwa [heq] at hdet
  have hright := not_detected_leftPair_on_minimumTransversals_of_twoPairs
    E G C D hhigherSwap hEG hCD (Ne.symm hCE) hE hG hC hD
  exact ⟨hleft, hright⟩

/-- Each repeated pair in the genuine two-pair branch either cancels
identically or exhibits an unpaired base move.  This is the coefficient-level
sharpening of the set-level two-pair matching classification. -/
theorem pair_eq_zero_or_unpairedBaseMove_of_twoPairs
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (eval C + eval D = 0 ∨ UnpairedBaseMove C D) ∧
      (eval E + eval G = 0 ∨ UnpairedBaseMove E G) := by
  have hnotAll : ¬ (∀ T : Finset (Fin (2 * q)),
      T.card = (cubePairs C.edges C.base).card →
        PairCover (cubePairs C.edges C.base) T →
          PairCover (cubePairs E.edges E.base) T) := by
    intro hall
    apply hCE
    exact (pairMatching_eq_of_forall_minimumCover
      (pairMatching_cubePairs C.disjoint C.base)
      (pairMatching_cubePairs E.disjoint E.base)
      (by rw [card_cubePairs_three C, card_cubePairs_three E]) hall).symm
  push Not at hnotAll
  obtain ⟨T₀, hT₀card, hT₀C, hT₀E⟩ := hnotAll
  have hTD₀ : PairCover (cubePairs D.edges D.base) T₀ := by
    rw [← hCD]
    exact hT₀C
  have hleftCancel := not_detected_leftPair_on_minimumTransversals_of_twoPairs
    C D E G hhigher hCD hEG hCE hC hD hE hG T₀ hT₀card hT₀C
  have hleft := eq_zero_or_unpairedBaseMove_of_not_detected_eval_add_eval
    C D hC hD hT₀C hTD₀ hleftCancel
  have hnotAllRight : ¬ (∀ T : Finset (Fin (2 * q)),
      T.card = (cubePairs E.edges E.base).card →
        PairCover (cubePairs E.edges E.base) T →
          PairCover (cubePairs C.edges C.base) T) := by
    intro hall
    apply Ne.symm hCE
    exact (pairMatching_eq_of_forall_minimumCover
      (pairMatching_cubePairs E.disjoint E.base)
      (pairMatching_cubePairs C.disjoint C.base)
      (by rw [card_cubePairs_three E, card_cubePairs_three C]) hall).symm
  push Not at hnotAllRight
  obtain ⟨V₀, hV₀card, hV₀E, hV₀C⟩ := hnotAllRight
  have hVG₀ : PairCover (cubePairs G.edges G.base) V₀ := by
    rw [← hEG]
    exact hV₀E
  have hrightCancelAll := not_detected_pairs_on_minimumTransversals_of_twoPairs
    C D E G hhigher hCD hEG hCE hC hD hE hG
  have hrightCancel := hrightCancelAll.2 V₀ hV₀card hV₀E
  have hright := eq_zero_or_unpairedBaseMove_of_not_detected_eval_add_eval
    E G hE hG hV₀E hVG₀ hrightCancel
  exact ⟨hleft, hright⟩

/-- Unconditional coefficient reduction of the genuine two-pair branch.  If
one repeated pair cancels identically, the total is middle-connected by the
all-field two-cube theorem.  Otherwise both repeated pairs have the displayed
unpaired base movement; this is the precise remaining coefficient case. -/
theorem middleConnected_or_unpairedBaseMoves_of_twoPairs
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hEG : cubePairs E.edges E.base = cubePairs G.edges G.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      (UnpairedBaseMove C D ∧ UnpairedBaseMove E G) := by
  obtain ⟨hleft, hright⟩ := pair_eq_zero_or_unpairedBaseMove_of_twoPairs
    C D E G hhigher hCD hEG hCE hC hD hE hG
  rcases hleft with hzero | hmoveLeft
  · left
    have hconn := Zpd.PaperM2.ThreeCubeHigher.middleConnected_eval_pair_general E G
    have heq : eval C + eval D + eval E + eval G = eval E + eval G := by
      calc
        eval C + eval D + eval E + eval G = (eval C + eval D) + (eval E + eval G) := by
          abel
        _ = 0 + (eval E + eval G) := by rw [hzero]
        _ = eval E + eval G := zero_add _
    rw [heq]
    exact hconn
  · rcases hright with hzero | hmoveRight
    · left
      have hconn := Zpd.PaperM2.ThreeCubeHigher.middleConnected_eval_pair_general C D
      have heq : eval C + eval D + eval E + eval G = eval C + eval D := by
        calc
          eval C + eval D + eval E + eval G = (eval C + eval D) + (eval E + eval G) := by
            abel
          _ = (eval C + eval D) + 0 := by rw [hzero]
          _ = eval C + eval D := add_zero _
      rw [heq]
      exact hconn
    · exact Or.inr ⟨hmoveLeft, hmoveRight⟩

end Zpd.PaperM2.FourCubeTwoPairCoefficient
