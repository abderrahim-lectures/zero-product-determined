import Research.Zpd.PaperNullstellensatzM2ThreeCubeCombination

/-!
# Three signed cubes of arbitrary equal depth

The minimum-transversal argument in `ThreeCubeCombination` is independent of
the depth.  We generalize its detected-triple theorem to every depth `t`.
When `m + t < 2*d`, the resulting detected set also satisfies the canonical
parity criterion, giving pure partition and matrix zero-locus proportionality.
In particular, three pairwise-distinct depth-four matchings are covered at
`(d,m) = (8,11)`.  At `(7,10)` the numerical hypothesis `10 + 4 < 14` is
false, so no even-boundary depth-four closure is claimed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ThreeCubeGeneral

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.SupportSurgery
open Zpd.PaperM2.ThreeCubeCombination

universe u

variable {F : Type u} [Field F]

/-- If a sum of three signed depth-`t` cubes has no detected set of size at
most `t`, then two of its three label matchings coincide. -/
theorem cubePairs_eq_or_eq_or_eq_of_not_detected_le {m t : ℕ}
    (C D E : CubeTerm F m t)
    (hno : ∀ T : Finset (Fin m), T.card ≤ t →
      ¬ Detected (eval C + eval D + eval E) T)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    cubePairs C.edges C.base = cubePairs D.edges D.base ∨
      cubePairs C.edges C.base = cubePairs E.edges E.base ∨
      cubePairs D.edges D.base = cubePairs E.edges E.base := by
  by_contra hne
  push Not at hne
  have hcommon : ∀ T : Finset (Fin m),
      T.card = (cubePairs C.edges C.base).card →
      PairCover (cubePairs C.edges C.base) T →
      PairCover (cubePairs D.edges D.base) T := by
    intro T hTcard hTC
    have hTdet : Detected (eval C) T :=
      (detected_smul_iff_of_ne_zero hC T).mpr
        ((matchingDetected_cubeVec C.disjoint C.base T).mpr hTC)
    have hTcardt : T.card = t := by
      calc
        T.card = (cubePairs C.edges C.base).card := hTcard
        _ = C.edges.length := card_cubePairs C.disjoint C.base
        _ = t := C.length_eq
    have htotal : ¬ Detected (eval C + eval D + eval E) T := hno T hTcardt.le
    by_contra hTD
    have hDnot : ¬ Detected (eval D) T := by
      intro hDdet
      have hDu := detected_cubeVec_of_detected_eval D hD hDdet
      exact hTD ((matchingDetected_cubeVec D.disjoint D.base T).mp hDu)
    by_cases hTE : PairCover (cubePairs E.edges E.base) T
    · have hEdet : Detected (eval E) T :=
        (detected_smul_iff_of_ne_zero hE T).mpr
          ((matchingDetected_cubeVec E.disjoint E.base T).mpr hTE)
      have hpair := detected_eval_pair_of_cubePairs_ne
        C E hC hE hne.2.1 hTdet hEdet
      have hsum : Detected ((eval C + eval E) + eval D) T :=
        detected_add_left_of_not_detected_right hpair hDnot
      have heq : (eval C + eval E) + eval D = eval C + eval D + eval E := by
        abel
      exact htotal (heq ▸ hsum)
    · have hEnot : ¬ Detected (eval E) T := by
        intro hEdet
        have hEu := detected_cubeVec_of_detected_eval E hE hEdet
        exact hTE ((matchingDetected_cubeVec E.disjoint E.base T).mp hEu)
      have hpair : Detected (eval C + eval D) T :=
        detected_add_left_of_not_detected_right hTdet hDnot
      exact htotal (detected_add_left_of_not_detected_right hpair hEnot)
  have hDC : cubePairs D.edges D.base = cubePairs C.edges C.base := by
    apply pairMatching_eq_of_forall_minimumCover
      (pairMatching_cubePairs C.disjoint C.base)
      (pairMatching_cubePairs D.disjoint D.base)
    · rw [card_cubePairs C.disjoint C.base, card_cubePairs D.disjoint D.base,
        C.length_eq, D.length_eq]
    · exact hcommon
  exact hne.1 hDC.symm

/-- In the exactly-two-matchings case, the unmatched cube has a minimum
transversal on which it survives alone. -/
lemma cubePairs_eq_of_not_detected_le_of_cubePairs_eq {m t : ℕ}
    (C D E : CubeTerm F m t)
    (hno : ∀ T : Finset (Fin m), T.card ≤ t →
      ¬ Detected (eval C + eval D + eval E) T)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    False := by
  by_cases hall : ∀ T : Finset (Fin m),
      T.card = (cubePairs E.edges E.base).card →
      PairCover (cubePairs E.edges E.base) T →
      PairCover (cubePairs C.edges C.base) T
  · apply hCE
    apply pairMatching_eq_of_forall_minimumCover
      (pairMatching_cubePairs E.disjoint E.base)
      (pairMatching_cubePairs C.disjoint C.base)
    · rw [card_cubePairs E.disjoint E.base, card_cubePairs C.disjoint C.base,
        E.length_eq, C.length_eq]
    · exact hall
  · push Not at hall
    obtain ⟨T, hTcard, hTE, hTC⟩ := hall
    have hTD : ¬ PairCover (cubePairs D.edges D.base) T := by
      rwa [← hCD]
    have hTcardt : T.card = t := by
      calc
        T.card = (cubePairs E.edges E.base).card := hTcard
        _ = E.edges.length := card_cubePairs E.disjoint E.base
        _ = t := E.length_eq
    have hEdet : Detected (eval E) T :=
      (detected_smul_iff_of_ne_zero hE T).mpr
        ((matchingDetected_cubeVec E.disjoint E.base T).mpr hTE)
    have hCnot : ¬ Detected (eval C) T := by
      intro hdet
      have hCu := detected_cubeVec_of_detected_eval C hC hdet
      exact hTC ((matchingDetected_cubeVec C.disjoint C.base T).mp hCu)
    have hDnot : ¬ Detected (eval D) T := by
      intro hdet
      have hDu := detected_cubeVec_of_detected_eval D hD hdet
      exact hTD ((matchingDetected_cubeVec D.disjoint D.base T).mp hDu)
    have hCDnot : ¬ Detected (eval C + eval D) T := by
      intro hdet
      rcases detected_add_cases hdet with hCdet | hDdet
      · exact hCnot hCdet
      · exact hDnot hDdet
    have hsum : Detected (eval E + (eval C + eval D)) T :=
      detected_add_left_of_not_detected_right hEdet hCDnot
    have heq : eval E + (eval C + eval D) = eval C + eval D + eval E := by
      abel
    exact hno T hTcardt.le (heq ▸ hsum)

/-- If a sum of three signed depth-`t` cubes has no detected set of size at
most `t`, then all three label matchings coincide. -/
theorem cubePairs_eq_and_eq_of_not_detected_le {m t : ℕ}
    (C D E : CubeTerm F m t)
    (hno : ∀ T : Finset (Fin m), T.card ≤ t →
      ¬ Detected (eval C + eval D + eval E) T)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base := by
  rcases cubePairs_eq_or_eq_or_eq_of_not_detected_le C D E hno hC hD hE with
    hCD | hCE | hDE
  · exact ⟨hCD, by
      by_contra hne
      exact cubePairs_eq_of_not_detected_le_of_cubePairs_eq
        C D E hno hCD hne hC hD hE⟩
  · have hnoCED : ∀ T : Finset (Fin m), T.card ≤ t →
        ¬ Detected (eval C + eval E + eval D) T := by
      intro T hTcard hdet
      apply hno T hTcard
      have heq : eval C + eval E + eval D = eval C + eval D + eval E := by
        abel
      rwa [heq] at hdet
    exact ⟨by
      by_contra hne
      exact cubePairs_eq_of_not_detected_le_of_cubePairs_eq
        C E D hnoCED hCE hne hC hE hD, hCE⟩
  · have hnoDEC : ∀ T : Finset (Fin m), T.card ≤ t →
        ¬ Detected (eval D + eval E + eval C) T := by
      intro T hTcard hdet
      apply hno T hTcard
      have heq : eval D + eval E + eval C = eval C + eval D + eval E := by
        abel
      rwa [heq] at hdet
    have hDC : cubePairs D.edges D.base = cubePairs C.edges C.base := by
      by_contra hneDC
      exact cubePairs_eq_of_not_detected_le_of_cubePairs_eq
        D E C hnoDEC hDE hneDC hD hE hC
    exact ⟨hDC.symm, hDC.symm.trans hDE⟩

/-- Three nonzero signed cubes of any fixed depth whose matchings are
pairwise distinct have a detected set of cardinality at most that depth. -/
theorem exists_detected_card_le_of_pairwise_cubePairs_ne {m t : ℕ}
    (C D E : CubeTerm F m t)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ T : Finset (Fin m), Detected (eval C + eval D + eval E) T ∧ T.card ≤ t := by
  by_contra hnone
  push Not at hnone
  have hno : ∀ T : Finset (Fin m), T.card ≤ t →
      ¬ Detected (eval C + eval D + eval E) T := by
    intro T hTcard hdet
    exact (Nat.not_lt_of_ge hTcard) (hnone T hdet)
  rcases cubePairs_eq_or_eq_or_eq_of_not_detected_le C D E hno hC hD hE with
    h | h | h
  · exact hCD h
  · exact hCE h
  · exact hDE h

/-- Pure partition proportionality for three pairwise-distinct equal-depth
matchings whenever the depth satisfies the source parity bound. -/
theorem exists_smul_of_partitionProp_of_threeCube_pairwise_ne {m d t : ℕ}
    (C D E : CubeTerm F m t) (β : Equiv.Perm (Fin m) → F)
    (hP : PartitionProp (eval C + eval D + eval E) β d)
    (hbound : m + t < 2 * d)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ lam : F, β = lam • (eval C + eval D + eval E) := by
  obtain ⟨T, hTdet, hTcard⟩ := exists_detected_card_le_of_pairwise_cubePairs_ne
    C D E hCD hCE hDE hC hD hE
  apply exists_smul_of_detected_of_two_mul_bound hP hTdet
  have hfinal : m + T.card < 2 * d := by omega
  exact hfinal

/-- Matrix zero-locus form of the arbitrary-depth three-cube theorem. -/
theorem exists_smul_of_zeroLocus_of_threeCube_pairwise_ne {m d t : ℕ}
    (C D E : CubeTerm F m t) (β : Equiv.Perm (Fin m) → F)
    (hZ : ZPm F m d (eval C + eval D + eval E) ⊆ ZPm F m d β)
    (hbound : m + t < 2 * d)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ lam : F, β = lam • (eval C + eval D + eval E) := by
  apply exists_smul_of_partitionProp_of_threeCube_pairwise_ne
    C D E β _ hbound hCD hCE hDE hC hD hE
  exact Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus
    (eval C + eval D + eval E) β hZ

/-- Pure partition form at the first previously open odd boundary. -/
theorem exists_smul_of_partitionProp_eight_eleven_of_threeCube_pairwise_ne
    (C D E : CubeTerm F 11 4) (β : Equiv.Perm (Fin 11) → F)
    (hP : PartitionProp (eval C + eval D + eval E) β 8)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ lam : F, β = lam • (eval C + eval D + eval E) :=
  exists_smul_of_partitionProp_of_threeCube_pairwise_ne C D E β hP
    (of_decide_eq_true rfl) hCD hCE hDE hC hD hE

/-- The first previously open odd boundary is covered for every sum of three
nonzero depth-four cubes with pairwise-distinct label matchings. -/
theorem exists_smul_of_zeroLocus_eight_eleven_of_threeCube_pairwise_ne
    (C D E : CubeTerm F 11 4) (β : Equiv.Perm (Fin 11) → F)
    (hZ : ZPm F 11 8 (eval C + eval D + eval E) ⊆ ZPm F 11 8 β)
    (hCD : cubePairs C.edges C.base ≠ cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base ≠ cubePairs E.edges E.base)
    (hDE : cubePairs D.edges D.base ≠ cubePairs E.edges E.base)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0) :
    ∃ lam : F, β = lam • (eval C + eval D + eval E) :=
  exists_smul_of_zeroLocus_of_threeCube_pairwise_ne C D E β hZ
    (of_decide_eq_true rfl) hCD hCE hDE hC hD hE

end Zpd.PaperM2.ThreeCubeGeneral
