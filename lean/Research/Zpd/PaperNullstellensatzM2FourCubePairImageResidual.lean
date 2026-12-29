import Research.Zpd.PaperNullstellensatzM2FourCubeCoefficientResidual

/-!
# A pairwise-distinct position-image residual for four common-matching cubes

The common-support theorem aggregates any number of cubes having one fixed
position-image geometry.  For four cubes there is a stronger elementary use of
the same rigidity theorem: if just one pair has equal position images,
aggregate that pair.  Three signed cubes remain, still with one common label
matching, and the three-cube theorem proves middle connectivity even if the
new aggregate coefficient is zero.

Consequently the unresolved common-matching geometry can be strengthened from
"no equal triple" to "no equal pair".  The final definition packages this
strengthening inside the previously exact four-cube coefficient residual.  No
connectivity assertion is made for the pairwise-distinct geometry itself.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubePairImageResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.ThreeCubePrivate
open Zpd.PaperM2.FourCubeGeometry
open Zpd.PaperM2.FourCubeCommonSupport
open Zpd.PaperM2.FourCubeResidual

universe u
variable {F : Type u} [Field F]

/-- All six pairs of the four cubes have different global position-image
geometries.  Each inequality is at the whole function of labels, not merely at
one distinguished label. -/
def PairwiseDistinctPosImage {m t : ℕ} (C D E G : CubeTerm F m t) : Prop :=
  (¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) ∧
  (¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) E.edges E.base r) ∧
  (¬ ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) G.edges G.base r) ∧
  (¬ ∀ r, posImage (F := F) D.edges D.base r =
      posImage (F := F) E.edges E.base r) ∧
  (¬ ∀ r, posImage (F := F) D.edges D.base r =
      posImage (F := F) G.edges G.base r) ∧
  (¬ ∀ r, posImage (F := F) E.edges E.base r =
      posImage (F := F) G.edges G.base r)

/-- Pairwise-distinct position images imply the previously isolated
`NoTripleCommonPosImage` condition. -/
theorem noTripleCommonPosImage_of_pairwiseDistinctPosImage {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (h : PairwiseDistinctPosImage C D E G) : NoTripleCommonPosImage C D E G := by
  obtain ⟨hCD, hCE, hCG, hDE, hDG, hEG⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hCDimg, hCEimg⟩
    exact hCD hCDimg
  · rintro ⟨hCDimg, hCGimg⟩
    exact hCD hCDimg
  · rintro ⟨hCEimg, hCGimg⟩
    exact hCE hCEimg
  · rintro ⟨hDEimg, hDGimg⟩
    exact hDE hDEimg

/-- Three common-matching signed cubes are middle-connected without any
nonzero-coefficient hypothesis.  A zero term is erased and the arbitrary-depth
one/two-cube wrappers handle the resulting shorter sum. -/
theorem middleConnected_threeCube_of_commonMatching_general {q t : ℕ}
    (C D E : CubeTerm F (2 * q) t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  by_cases hC : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hC, zero_smul]
    rw [hzero, zero_add]
    exact Zpd.PaperM2.ThreeCubeHigher.middleConnected_eval_pair_general D E
  by_cases hD : D.coeff = 0
  · have hzero : eval D = 0 := by
      unfold eval
      rw [hD, zero_smul]
    rw [hzero, add_zero]
    exact Zpd.PaperM2.ThreeCubeHigher.middleConnected_eval_pair_general C E
  by_cases hE : E.coeff = 0
  · have hzero : eval E = 0 := by
      unfold eval
      rw [hE, zero_smul]
    rw [hzero, add_zero]
    exact Zpd.PaperM2.ThreeCubeHigher.middleConnected_eval_pair_general C D
  exact middleConnected_threeCube_of_commonMatching C D E hCD hCE hC hD hE

/-- If the first two cubes have equal position images, aggregate them and
apply the three-cube common-matching theorem.  The fourth-cube sum is thus
middle-connected at arbitrary depth, including when the pair aggregate is
zero. -/
theorem middleConnected_fourCube_of_pair_posImage_eq {q t : ℕ}
    (C D E G : CubeTerm F (2 * q) t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base = cubePairs G.edges G.base)
    (himg : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) := by
  have hmatch : ∀ X ∈ [C, D], cubePairs C.edges C.base = cubePairs X.edges X.base := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · rfl
    · exact hCD
  have himages : ∀ X ∈ [C, D], ∀ r,
      posImage (F := F) C.edges C.base r = posImage (F := F) X.edges X.base r := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · intro r
      rfl
    · exact himg
  obtain ⟨k, hk⟩ := exists_smul_evalList_of_commonMatching_of_posImage_eq
    C [C, D] hmatch himages
  let K : CubeTerm F (2 * q) t := { C with coeff := k }
  have hKeval : eval K = k • cubeVec (F := F) C.edges C.base := rfl
  have hpair : eval C + eval D = eval K := by
    have hlist : evalList [C, D] = eval C + eval D := by
      rw [evalList_cons, evalList_cons, evalList_nil, add_zero]
    rw [← hlist, hk, hKeval]
  have hsum : eval C + eval D + eval E + eval G = eval K + eval E + eval G := by
    rw [hpair]
  rw [hsum]
  apply middleConnected_threeCube_of_commonMatching_general K E G
  · exact hCE
  · exact hCG

/-- **Pairwise-distinct common-matching residual.**  Four common-matching
signed cubes are middle-connected unless every pair has a different global
position-image geometry.  Higher detection and nonzero coefficients are not
needed for this geometric reduction. -/
theorem middleConnected_or_pairwiseDistinctPosImage_of_commonMatching {q t : ℕ}
    (C D E G : CubeTerm F (2 * q) t)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base = cubePairs G.edges G.base) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      PairwiseDistinctPosImage C D E G := by
  by_cases hCDimg : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r
  · exact Or.inl (middleConnected_fourCube_of_pair_posImage_eq
      C D E G hCD hCE hCG hCDimg)
  by_cases hCEimg : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) E.edges E.base r
  · have hconn := middleConnected_fourCube_of_pair_posImage_eq
      C E D G hCE hCD hCG hCEimg
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  by_cases hCGimg : ∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) G.edges G.base r
  · have hconn := middleConnected_fourCube_of_pair_posImage_eq
      C G D E hCG hCD hCE hCGimg
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  by_cases hDEimg : ∀ r, posImage (F := F) D.edges D.base r =
      posImage (F := F) E.edges E.base r
  · have hDE : cubePairs D.edges D.base = cubePairs E.edges E.base :=
      hCD.symm.trans hCE
    have hDG : cubePairs D.edges D.base = cubePairs G.edges G.base :=
      hCD.symm.trans hCG
    have hconn := middleConnected_fourCube_of_pair_posImage_eq
      D E C G hDE hCD.symm hDG hDEimg
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  by_cases hDGimg : ∀ r, posImage (F := F) D.edges D.base r =
      posImage (F := F) G.edges G.base r
  · have hDE : cubePairs D.edges D.base = cubePairs E.edges E.base :=
      hCD.symm.trans hCE
    have hDG : cubePairs D.edges D.base = cubePairs G.edges G.base :=
      hCD.symm.trans hCG
    have hconn := middleConnected_fourCube_of_pair_posImage_eq
      D G C E hDG hCD.symm hDE hDGimg
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  by_cases hEGimg : ∀ r, posImage (F := F) E.edges E.base r =
      posImage (F := F) G.edges G.base r
  · have hED : cubePairs E.edges E.base = cubePairs D.edges D.base :=
      hCE.symm.trans hCD
    have hEG : cubePairs E.edges E.base = cubePairs G.edges G.base :=
      hCE.symm.trans hCG
    have hconn := middleConnected_fourCube_of_pair_posImage_eq
      E G C D hEG hCE.symm hED hEGimg
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  exact Or.inr ⟨hCDimg, hCEimg, hCGimg, hDEimg, hDGimg, hEGimg⟩

/-- The exact previous coefficient residual, strengthened only in its
common-matching branch: that branch must now have pairwise-distinct position
images.  Repeated-pair alternatives are unchanged. -/
def FourCubePairImageResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  FourCubeCoefficientResidual C D E G ∧
    ((cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) →
      PairwiseDistinctPosImage C D E G)

/-- **Strengthened exact four-cube residual.**  Higher detection proves middle
connectivity or the previous residual with every common-matching equal-pair
geometry eliminated.  This is an intermediate residual theorem, not a proof of
`TargetMinimalFourExclusion` or of unrestricted four-cube connectivity. -/
theorem middleConnected_or_pairImageResidual_of_higherDetected_fourCube {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      FourCubePairImageResidual C D E G := by
  by_cases hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base
  · rcases middleConnected_or_pairwiseDistinctPosImage_of_commonMatching
      C D E G hcommon.1 hcommon.2.1 hcommon.2.2 with hconn | hdistinct
    · exact Or.inl hconn
    · have hnoTriple := noTripleCommonPosImage_of_pairwiseDistinctPosImage
        C D E G hdistinct
      exact Or.inr ⟨Or.inl ⟨hcommon, hnoTriple⟩, fun _ => hdistinct⟩
  · rcases middleConnected_or_coefficientResidual_of_higherDetected_fourCube
      C D E G hhigher hC hD hE hG with hconn | hres
    · exact Or.inl hconn
    · exact Or.inr ⟨hres, fun h => (hcommon h).elim⟩

end Zpd.PaperM2.FourCubePairImageResidual
