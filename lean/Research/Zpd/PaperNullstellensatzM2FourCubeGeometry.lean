import Research.Zpd.PaperNullstellensatzM2FourCubePairMatchingTransport

/-!
# Matching classification for higher-detected four-cube sums

On a triple, a signed cube is detected exactly when its label matching is
covered. Two detected cubes with different matchings cannot cancel. The finite
transversal bound in `PairMatchingTransport` shows that the first of four cubes
has a minimum transversal covered by at most one of the other three whenever
its matching differs from all of them. Such a transversal would detect the
whole sum on a triple. Consequently higher detection forces a repeated
matching; one further transversal argument gives the common-or-two-pairs
classification below.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.ThreeCubeCombination

universe u
variable {F : Type u} [Field F]

/-- The label matching of a depth-three cube has three pairs. -/
lemma card_cubePairs_three {m : ℕ} (C : CubeTerm F m 3) :
    (cubePairs C.edges C.base).card = 3 := by
  rw [card_cubePairs C.disjoint C.base, C.length_eq]

/-- A nonzero signed cube is detected on every cover of its matching. -/
lemma detected_eval_of_pairCover {m t : ℕ} (C : CubeTerm F m t)
    (hC : C.coeff ≠ 0) {T : Finset (Fin m)}
    (hT : PairCover (cubePairs C.edges C.base) T) : Detected (eval C) T := by
  apply (detected_smul_iff_of_ne_zero hC T).mpr
  exact (matchingDetected_cubeVec C.disjoint C.base T).mpr hT

/-- A nonzero signed cube is undetected off its matching covers. -/
lemma not_detected_eval_of_not_pairCover {m t : ℕ} (C : CubeTerm F m t)
    (hC : C.coeff ≠ 0) {T : Finset (Fin m)}
    (hT : ¬ PairCover (cubePairs C.edges C.base) T) : ¬ Detected (eval C) T := by
  intro hdet
  apply hT
  exact (matchingDetected_cubeVec C.disjoint C.base T).mp
    (detected_cubeVec_of_detected_eval C hC hdet)

/-- Two individually undetected summands have an undetected sum. -/
lemma not_detected_add_pair {m : ℕ} {a b : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (ha : ¬ Detected a T) (hb : ¬ Detected b T) :
    ¬ Detected (a + b) T := by
  intro hdet
  rcases Zpd.PaperM2.SupportSurgery.detected_add_cases hdet with ha' | hb'
  · exact ha ha'
  · exact hb hb'

/-- Three individually undetected summands have an undetected sum. -/
lemma not_detected_add_triple {m : ℕ} {a b c : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} (ha : ¬ Detected a T) (hb : ¬ Detected b T)
    (hc : ¬ Detected c T) : ¬ Detected (a + b + c) T := by
  intro hdet
  rcases Zpd.PaperM2.SupportSurgery.detected_add_cases hdet with hab | hc'
  · exact not_detected_add_pair ha hb hab
  · exact hc hc'

/-- If the first matching differs from the other three, higher detection of a
four-cube sum is impossible. -/
theorem false_of_higherDetected_fourCube_of_first_cubePairs_ne {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base ≠ cubePairs G.edges G.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) : False := by
  obtain ⟨T,hTcard,hTC,hmult⟩ := exists_minTransversal_multiplicity_lt_two
    (cubePairs C.edges C.base) (cubePairs D.edges D.base)
    (cubePairs E.edges E.base) (cubePairs G.edges G.base)
    (pairMatching_cubePairs C.disjoint C.base)
    (pairMatching_cubePairs D.disjoint D.base)
    (pairMatching_cubePairs E.disjoint E.base)
    (pairMatching_cubePairs G.disjoint G.base)
    (card_cubePairs_three C) (card_cubePairs_three D)
    (card_cubePairs_three E) (card_cubePairs_three G) hCD hCE hCG
  have hCdet := detected_eval_of_pairCover C hC hTC
  have hnotDE : ¬ (PairCover (cubePairs D.edges D.base) T ∧
      PairCover (cubePairs E.edges E.base) T) := by
    intro hpair
    have hge : 2 ≤ matchingMultiplicity (cubePairs C.edges C.base)
        (cubePairs D.edges D.base) (cubePairs E.edges E.base)
        (cubePairs G.edges G.base) T := by
      simp [matchingMultiplicity, hpair.1, hpair.2]
    exact (Nat.not_le_of_gt hmult) hge
  have hnotDG : ¬ (PairCover (cubePairs D.edges D.base) T ∧
      PairCover (cubePairs G.edges G.base) T) := by
    intro hpair
    have hge : 2 ≤ matchingMultiplicity (cubePairs C.edges C.base)
        (cubePairs D.edges D.base) (cubePairs E.edges E.base)
        (cubePairs G.edges G.base) T := by
      simp [matchingMultiplicity, hpair.1, hpair.2]
    exact (Nat.not_le_of_gt hmult) hge
  have hnotEG : ¬ (PairCover (cubePairs E.edges E.base) T ∧
      PairCover (cubePairs G.edges G.base) T) := by
    intro hpair
    have hge : 2 ≤ matchingMultiplicity (cubePairs C.edges C.base)
        (cubePairs D.edges D.base) (cubePairs E.edges E.base)
        (cubePairs G.edges G.base) T := by
      simp [matchingMultiplicity, hpair.1, hpair.2]
    exact (Nat.not_le_of_gt hmult) hge
  by_cases hTD : PairCover (cubePairs D.edges D.base) T
  · have hTEnot : ¬ PairCover (cubePairs E.edges E.base) T :=
      fun hTE => hnotDE ⟨hTD,hTE⟩
    have hTGnot : ¬ PairCover (cubePairs G.edges G.base) T :=
      fun hTG => hnotDG ⟨hTD,hTG⟩
    have hDdet := detected_eval_of_pairCover D hD hTD
    have hEnot := not_detected_eval_of_not_pairCover E hE hTEnot
    have hGnot := not_detected_eval_of_not_pairCover G hG hTGnot
    have hpair := detected_eval_pair_of_cubePairs_ne C D hC hD hCD hCdet hDdet
    have hsum := detected_add_left_of_not_detected_right hpair
      (not_detected_add_pair hEnot hGnot)
    have hdet : Detected (eval C + eval D + eval E + eval G) T := by
      simpa only [add_assoc] using hsum
    have hgt := hhigher T hdet
    rw [hTcard] at hgt
    exact (Nat.lt_irrefl 3) hgt
  · by_cases hTE : PairCover (cubePairs E.edges E.base) T
    · have hTGnot : ¬ PairCover (cubePairs G.edges G.base) T :=
        fun hTG => hnotEG ⟨hTE,hTG⟩
      have hEdet := detected_eval_of_pairCover E hE hTE
      have hDnot := not_detected_eval_of_not_pairCover D hD hTD
      have hGnot := not_detected_eval_of_not_pairCover G hG hTGnot
      have hpair := detected_eval_pair_of_cubePairs_ne C E hC hE hCE hCdet hEdet
      have hsum := detected_add_left_of_not_detected_right hpair
        (not_detected_add_pair hDnot hGnot)
      have heq : (eval C + eval E) + (eval D + eval G) =
          eval C + eval D + eval E + eval G := by
        abel
      have hdet : Detected (eval C + eval D + eval E + eval G) T := by
        rw [← heq]
        exact hsum
      have hgt := hhigher T hdet
      rw [hTcard] at hgt
      exact (Nat.lt_irrefl 3) hgt
    · by_cases hTG : PairCover (cubePairs G.edges G.base) T
      · have hGdet := detected_eval_of_pairCover G hG hTG
        have hDnot := not_detected_eval_of_not_pairCover D hD hTD
        have hEnot := not_detected_eval_of_not_pairCover E hE hTE
        have hpair := detected_eval_pair_of_cubePairs_ne C G hC hG hCG hCdet hGdet
        have hsum := detected_add_left_of_not_detected_right hpair
          (not_detected_add_pair hDnot hEnot)
        have heq : (eval C + eval G) + (eval D + eval E) =
            eval C + eval D + eval E + eval G := by
          abel
        have hdet : Detected (eval C + eval D + eval E + eval G) T := by
          rw [← heq]
          exact hsum
        have hgt := hhigher T hdet
        rw [hTcard] at hgt
        exact (Nat.lt_irrefl 3) hgt
      · have hDnot := not_detected_eval_of_not_pairCover D hD hTD
        have hEnot := not_detected_eval_of_not_pairCover E hE hTE
        have hGnot := not_detected_eval_of_not_pairCover G hG hTG
        have hsum := detected_add_left_of_not_detected_right hCdet
          (not_detected_add_triple hDnot hEnot hGnot)
        have hdet : Detected (eval C + eval D + eval E + eval G) T := by
          simpa only [add_assoc] using hsum
        have hgt := hhigher T hdet
        rw [hTcard] at hgt
        exact (Nat.lt_irrefl 3) hgt

/-- With one repeated matching pair, a third cube outside that matching must
have the same matching as the fourth cube. -/
lemma cubePairs_eq_of_higherDetected_fourCube_of_pair_eq_of_ne {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) : cubePairs E.edges E.base = cubePairs G.edges G.base := by
  by_contra hEG
  have hnotAll : ¬ (∀ T : Finset (Fin (2 * q)),
      T.card = (cubePairs E.edges E.base).card →
        PairCover (cubePairs E.edges E.base) T →
          PairCover (cubePairs C.edges C.base) T) := by
    intro hall
    have hEC : cubePairs C.edges C.base = cubePairs E.edges E.base :=
      pairMatching_eq_of_forall_minimumCover
        (pairMatching_cubePairs E.disjoint E.base)
        (pairMatching_cubePairs C.disjoint C.base)
        (by rw [card_cubePairs_three E,card_cubePairs_three C]) hall
    exact hCE hEC
  push Not at hnotAll
  obtain ⟨T,hTcard,hTE,hTCnot⟩ := hnotAll
  have hTthree : T.card = 3 := hTcard.trans (card_cubePairs_three E)
  have hTDnot : ¬ PairCover (cubePairs D.edges D.base) T := by
    intro hTD
    apply hTCnot
    rw [hCD]
    exact hTD
  have hCnot := not_detected_eval_of_not_pairCover C hC hTCnot
  have hDnot := not_detected_eval_of_not_pairCover D hD hTDnot
  have hEdet := detected_eval_of_pairCover E hE hTE
  by_cases hTG : PairCover (cubePairs G.edges G.base) T
  · have hGdet := detected_eval_of_pairCover G hG hTG
    have hpair := detected_eval_pair_of_cubePairs_ne E G hE hG hEG hEdet hGdet
    have hsum := detected_add_right_of_not_detected_left
      (not_detected_add_pair hCnot hDnot) hpair
    have hdet : Detected (eval C + eval D + eval E + eval G) T := by
      simpa only [add_assoc] using hsum
    have hgt := hhigher T hdet
    rw [hTthree] at hgt
    exact (Nat.lt_irrefl 3) hgt
  · have hGnot := not_detected_eval_of_not_pairCover G hG hTG
    have hsum := detected_add_right_of_not_detected_left
      (not_detected_add_triple hCnot hDnot hGnot) hEdet
    have heq : (eval C + eval D + eval G) + eval E =
        eval C + eval D + eval E + eval G := by
      abel
    have hdet : Detected (eval C + eval D + eval E + eval G) T := by
      rw [← heq]
      exact hsum
    have hgt := hhigher T hdet
    rw [hTthree] at hgt
    exact (Nat.lt_irrefl 3) hgt

/-- After fixing one repeated matching pair, either every cube shares that
matching or the remaining two cubes repeat a second matching. -/
lemma cubePairs_common_or_remaining_eq_of_higherDetected_fourCube {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) ∨
        cubePairs E.edges E.base = cubePairs G.edges G.base := by
  by_cases hCE : cubePairs C.edges C.base = cubePairs E.edges E.base
  · by_cases hCG : cubePairs C.edges C.base = cubePairs G.edges G.base
    · exact Or.inl ⟨hCE,hCG⟩
    · have hhigherDG : ∀ T : Finset (Fin (2 * q)),
          Detected (eval C + eval D + eval G + eval E) T → 3 < T.card := by
        intro T hdet
        apply hhigher T
        have heq : eval C + eval D + eval G + eval E =
            eval C + eval D + eval E + eval G := by
          abel
        rwa [heq] at hdet
      have hGE := cubePairs_eq_of_higherDetected_fourCube_of_pair_eq_of_ne
        C D G E hhigherDG hCD hCG hC hD hG hE
      exact Or.inr hGE.symm
  · have hEG := cubePairs_eq_of_higherDetected_fourCube_of_pair_eq_of_ne
      C D E G hhigher hCD hCE hC hD hE hG
    exact Or.inr hEG

/-- **Four-cube matching classification.** Every higher-detected sum of four
nonzero signed depth-three cubes either has one common label matching, or its
four cubes split into two repeated matching pairs. -/
theorem cubePairs_common_or_twoPairs_of_higherDetected_fourCube {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    (cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) ∨
    (cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs E.edges E.base = cubePairs G.edges G.base) ∨
    (cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs D.edges D.base = cubePairs G.edges G.base) ∨
    (cubePairs C.edges C.base = cubePairs G.edges G.base ∧
      cubePairs D.edges D.base = cubePairs E.edges E.base) := by
  by_cases hCD : cubePairs C.edges C.base = cubePairs D.edges D.base
  · rcases cubePairs_common_or_remaining_eq_of_higherDetected_fourCube
      C D E G hhigher hCD hC hD hE hG with hcommon | hEG
    · exact Or.inl ⟨hCD,hcommon.1,hcommon.2⟩
    · exact Or.inr (Or.inl ⟨hCD,hEG⟩)
  by_cases hCE : cubePairs C.edges C.base = cubePairs E.edges E.base
  · have hhigherCE : ∀ T : Finset (Fin (2 * q)),
        Detected (eval C + eval E + eval D + eval G) T → 3 < T.card := by
      intro T hdet
      apply hhigher T
      have heq : eval C + eval E + eval D + eval G =
          eval C + eval D + eval E + eval G := by
        abel
      rwa [heq] at hdet
    rcases cubePairs_common_or_remaining_eq_of_higherDetected_fourCube
      C E D G hhigherCE hCE hC hE hD hG with hcommon | hDG
    · exact Or.inl ⟨hcommon.1,hCE,hcommon.2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hCE,hDG⟩))
  by_cases hCG : cubePairs C.edges C.base = cubePairs G.edges G.base
  · have hhigherCG : ∀ T : Finset (Fin (2 * q)),
        Detected (eval C + eval G + eval D + eval E) T → 3 < T.card := by
      intro T hdet
      apply hhigher T
      have heq : eval C + eval G + eval D + eval E =
          eval C + eval D + eval E + eval G := by
        abel
      rwa [heq] at hdet
    rcases cubePairs_common_or_remaining_eq_of_higherDetected_fourCube
      C G D E hhigherCG hCG hC hG hD hE with hcommon | hDE
    · exact Or.inl ⟨hcommon.1,hcommon.2,hCG⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hCG,hDE⟩))
  exact (false_of_higherDetected_fourCube_of_first_cubePairs_ne
    C D E G hhigher hCD hCE hCG hC hD hE hG).elim

end Zpd.PaperM2.FourCubeGeometry
