import Research.Zpd.PaperNullstellensatzM2ThreeCubeCombination

/-!
# Common matching forced by the absence of detected triples

If two of three signed depth-three cubes have the same label matching, then
absence of detected triples forces the third matching to be that same matching.
Otherwise a minimum transversal of the third matching which is not a cover of
the common matching isolates the third cube on a detected triple.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ThreeCubeCombination

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower

variable {F : Type*} [Field F]

/-- If the first two matchings agree and there is no detected set of size at
most three, then the third matching agrees with them as well. -/
theorem cubePairs_eq_of_not_detected_threeCube_of_cubePairs_eq {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hno : ∀ T : Finset (Fin m), T.card ≤ 3 →
      ¬ Detected (eval C + eval D + eval E) T)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    cubePairs C.edges C.base = cubePairs E.edges E.base := by
  by_contra hCE
  have hcommon : ∀ T : Finset (Fin m),
      T.card = (cubePairs E.edges E.base).card →
      PairCover (cubePairs E.edges E.base) T →
      PairCover (cubePairs C.edges C.base) T := by
    intro T hTcard hTE
    by_contra hTC
    have hTcard3 : T.card = 3 := by
      calc
        T.card = (cubePairs E.edges E.base).card := hTcard
        _ = E.edges.length := card_cubePairs E.disjoint E.base
        _ = 3 := E.length_eq
    have hEdet : Detected (eval E) T :=
      (detected_smul_iff_of_ne_zero hE T).mpr
        ((matchingDetected_cubeVec E.disjoint E.base T).mpr hTE)
    have hCnot : ¬ Detected (eval C) T := by
      intro hCdet
      apply hTC
      exact (matchingDetected_cubeVec C.disjoint C.base T).mp
        (detected_cubeVec_of_detected_eval C hC hCdet)
    have hDnot : ¬ Detected (eval D) T := by
      intro hDdet
      apply hTC
      rw [hCD]
      exact (matchingDetected_cubeVec D.disjoint D.base T).mp
        (detected_cubeVec_of_detected_eval D hD hDdet)
    obtain ⟨σ, hσ⟩ := hEdet
    apply hno T hTcard3.le
    refine ⟨σ, ?_⟩
    rw [partSum_add, partSum_add]
    have hCzero : partSum (eval C) T σ = 0 := by
      by_contra hne
      exact hCnot ⟨σ, hne⟩
    have hDzero : partSum (eval D) T σ = 0 := by
      by_contra hne
      exact hDnot ⟨σ, hne⟩
    simp only [hCzero, hDzero, add_zero, zero_add]
    exact hσ
  exact hCE (pairMatching_eq_of_forall_minimumCover
    (pairMatching_cubePairs E.disjoint E.base)
    (pairMatching_cubePairs C.disjoint C.base)
    (by rw [card_cubePairs E.disjoint E.base, card_cubePairs C.disjoint C.base,
      E.length_eq, C.length_eq]) hcommon)

/-- **Common-matching classification.**  If every detected set of a sum of
three nonzero signed depth-three cubes has more than three labels, then all
three label matchings coincide. -/
theorem cubePairs_eq_and_eq_of_higherDetected_threeCube {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hhigher : ∀ T : Finset (Fin m), Detected (eval C + eval D + eval E) T →
      3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base := by
  have hno : ∀ T : Finset (Fin m), T.card ≤ 3 →
      ¬ Detected (eval C + eval D + eval E) T := by
    intro T hTcard hdet
    exact (Nat.not_lt_of_ge hTcard) (hhigher T hdet)
  rcases cubePairs_eq_or_eq_or_eq_of_higherDetected_threeCube
      C D E hhigher hC hD hE with hCD | hCE | hDE
  · exact ⟨hCD, cubePairs_eq_of_not_detected_threeCube_of_cubePairs_eq
      C D E hCD hno hC hD hE⟩
  · refine ⟨?_, hCE⟩
    have hcomm : (eval C + eval E) + eval D = eval C + eval D + eval E := by
      abel
    have hno' : ∀ T : Finset (Fin m), T.card ≤ 3 →
        ¬ Detected (eval C + eval E + eval D) T := by
      intro T hTcard hdet
      apply hno T hTcard
      rwa [← hcomm]
    exact cubePairs_eq_of_not_detected_threeCube_of_cubePairs_eq
      C E D hCE hno' hC hE hD
  · have hcomm : (eval D + eval E) + eval C = eval C + eval D + eval E := by
      abel
    have hno' : ∀ T : Finset (Fin m), T.card ≤ 3 →
        ¬ Detected (eval D + eval E + eval C) T := by
      intro T hTcard hdet
      apply hno T hTcard
      rwa [← hcomm]
    have hDC : cubePairs D.edges D.base = cubePairs C.edges C.base :=
      cubePairs_eq_of_not_detected_threeCube_of_cubePairs_eq
        D E C hDE hno' hD hE hC
    exact ⟨hDC.symm, hDC.symm.trans hDE⟩

/-- In the higher-detected three-cube case, every detected set covers the
common label matching supplied by the classification theorem. -/
theorem pairCover_of_higherDetected_threeCube {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hhigher : ∀ T : Finset (Fin m), Detected (eval C + eval D + eval E) T →
      3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    {U : Finset (Fin m)} (hU : Detected (eval C + eval D + eval E) U) :
    PairCover (cubePairs C.edges C.base) U := by
  obtain ⟨hCD, hCE⟩ := cubePairs_eq_and_eq_of_higherDetected_threeCube
    C D E hhigher hC hD hE
  rcases Zpd.PaperM2.SupportSurgery.detected_add_cases hU with hCDdet | hEdet
  · rcases Zpd.PaperM2.SupportSurgery.detected_add_cases hCDdet with hCdet | hDdet
    · exact (matchingDetected_cubeVec C.disjoint C.base U).mp
        (detected_cubeVec_of_detected_eval C hC hCdet)
    · rw [hCD]
      exact (matchingDetected_cubeVec D.disjoint D.base U).mp
        (detected_cubeVec_of_detected_eval D hD hDdet)
  · rw [hCE]
    exact (matchingDetected_cubeVec E.disjoint E.base U).mp
      (detected_cubeVec_of_detected_eval E hE hEdet)

/-- **Common-triple-cover cancellation inside every detected set.**  In the
higher-detected three-cube case, every detected `U` has a three-element subset
which each constituent detects separately but whose total block sums all
cancel. -/
theorem exists_commonDetected_undetected_subset_of_higherDetected_threeCube {m : ℕ}
    (C D E : CubeTerm F m 3)
    (hhigher : ∀ T : Finset (Fin m), Detected (eval C + eval D + eval E) T →
      3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    {U : Finset (Fin m)} (hU : Detected (eval C + eval D + eval E) U) :
    ∃ S : Finset (Fin m), S ⊆ U ∧ S.card = 3 ∧
      Detected (eval C) S ∧ Detected (eval D) S ∧ Detected (eval E) S ∧
        ¬ Detected (eval C + eval D + eval E) S := by
  obtain ⟨hCD, hCE⟩ := cubePairs_eq_and_eq_of_higherDetected_threeCube
    C D E hhigher hC hD hE
  have hUcover := pairCover_of_higherDetected_threeCube
    C D E hhigher hC hD hE hU
  obtain ⟨S, hSU, hScard, hScover⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card
      (pairMatching_cubePairs C.disjoint C.base) hUcover
  have hScard3 : S.card = 3 := by
    calc
      S.card = (cubePairs C.edges C.base).card := hScard
      _ = C.edges.length := card_cubePairs C.disjoint C.base
      _ = 3 := C.length_eq
  have hSD : PairCover (cubePairs D.edges D.base) S := by
    rw [← hCD]
    exact hScover
  have hSE : PairCover (cubePairs E.edges E.base) S := by
    rw [← hCE]
    exact hScover
  have hSundet : ¬ Detected (eval C + eval D + eval E) S := by
    intro hdet
    have hgt := hhigher S hdet
    rw [hScard3] at hgt
    exact (Nat.lt_irrefl 3) hgt
  refine ⟨S, hSU, hScard3, ?_, ?_, ?_, hSundet⟩
  · exact (detected_smul_iff_of_ne_zero hC S).mpr
      ((matchingDetected_cubeVec C.disjoint C.base S).mpr hScover)
  · exact (detected_smul_iff_of_ne_zero hD S).mpr
      ((matchingDetected_cubeVec D.disjoint D.base S).mpr hSD)
  · exact (detected_smul_iff_of_ne_zero hE S).mpr
      ((matchingDetected_cubeVec E.disjoint E.base S).mpr hSE)

/-- **One-label residual for common-matching connectivity.**  Once a label is
shown to force detection on every middle cover of the common matching, the
higher-detected three-cube sum is middle-connected. -/
theorem middleConnected_of_higherDetected_threeCube_of_forcing_label {q : ℕ}
    (C D E : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected (eval C + eval D + eval E) T →
      3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (r : Fin (2 * q))
    (hforce : ∀ U : Finset (Fin (2 * q)), U.card = q →
      PairCover (cubePairs C.edges C.base) U → r ∈ U →
        Detected (eval C + eval D + eval E) U) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  apply Zpd.PaperM2.TwoCubeHub.middleConnected_of_pairCover_forcing_label
    (pairMatching_cubePairs C.disjoint C.base) ?_ r hforce
  intro U _hUcard hU
  exact pairCover_of_higherDetected_threeCube C D E hhigher hC hD hE hU

end Zpd.PaperM2.ThreeCubeCombination
