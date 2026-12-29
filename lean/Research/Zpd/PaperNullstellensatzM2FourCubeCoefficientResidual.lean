import Research.Zpd.PaperNullstellensatzM2FourCubeCommonSupport
import Research.Zpd.PaperNullstellensatzM2FourCubeTwoPairCoefficient

/-!
# The exact coefficient residual after the four-cube classification

The four-cube matching theorem has a common-matching branch and three
repeated-pair branches.  In the common branch, three cubes with the same
position images collapse to one signed cube, so the whole sum is
middle-connected.  Thus the remaining common geometry has no three cubes
with a common position-image geometry.

In a genuine repeated-pair branch, higher detection proves middle
connectivity unless each pair has an unpaired base move.  This file packages
exactly those unresolved geometries.  It does not assert four-cube
connectivity in general, and it adds no noncancellation or existence premise.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.FourCubeGeometry
open Zpd.PaperM2.FourCubeCommonSupport
open Zpd.PaperM2.FourCubeTwoPairCoefficient

universe u
variable {F : Type u} [Field F]

/-- No three of the four cubes have one common position-image geometry.  The
four displayed negations range over the four triples of cubes. -/
def NoTripleCommonPosImage {q : ℕ} (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  ¬ ((∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) D.edges D.base r) ∧
      (∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) E.edges E.base r)) ∧
  ¬ ((∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) D.edges D.base r) ∧
      (∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) G.edges G.base r)) ∧
  ¬ ((∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) E.edges E.base r) ∧
      (∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) G.edges G.base r)) ∧
  ¬ ((∀ r, posImage (F := F) D.edges D.base r =
        posImage (F := F) E.edges E.base r) ∧
      (∀ r, posImage (F := F) D.edges D.base r =
        posImage (F := F) G.edges G.base r))

/-- The exact unresolved coefficient geometry after the four-cube matching and
cancellation theorems.  Either all cubes share one matching but no three
share position images, or one of the three genuine repeated-pair alternatives
holds with an unpaired base move on each side. -/
def FourCubeCoefficientResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  ((cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) ∧
    NoTripleCommonPosImage C D E G) ∨
  (cubePairs C.edges C.base = cubePairs D.edges D.base ∧
    cubePairs E.edges E.base = cubePairs G.edges G.base ∧
    cubePairs C.edges C.base ≠ cubePairs E.edges E.base ∧
    UnpairedBaseMove C D ∧ UnpairedBaseMove E G) ∨
  (cubePairs C.edges C.base = cubePairs E.edges E.base ∧
    cubePairs D.edges D.base = cubePairs G.edges G.base ∧
    cubePairs C.edges C.base ≠ cubePairs D.edges D.base ∧
    UnpairedBaseMove C E ∧ UnpairedBaseMove D G) ∨
  (cubePairs C.edges C.base = cubePairs G.edges G.base ∧
    cubePairs D.edges D.base = cubePairs E.edges E.base ∧
    cubePairs C.edges C.base ≠ cubePairs D.edges D.base ∧
    UnpairedBaseMove C G ∧ UnpairedBaseMove D E)

/-- In a common-matching four-cube sum, any three cubes with common position
images collapse to one cube, leaving a two-cube sum.  Hence the only
alternative to middle connectivity is `NoTripleCommonPosImage`. -/
theorem middleConnected_or_noTripleCommonPosImage_of_commonMatching
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base)
    (hCE : cubePairs C.edges C.base = cubePairs E.edges E.base)
    (hCG : cubePairs C.edges C.base = cubePairs G.edges G.base) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      NoTripleCommonPosImage C D E G := by
  by_cases hCDE : (∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) ∧
      (∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) E.edges E.base r)
  · exact Or.inl (middleConnected_fourCube_of_three_commonMatching_posImage_eq
      C D E G hCD hCE hCDE.1 hCDE.2)
  by_cases hCDG : (∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) D.edges D.base r) ∧
      (∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) G.edges G.base r)
  · have hconn := middleConnected_fourCube_of_three_commonMatching_posImage_eq
      C D G E hCD hCG hCDG.1 hCDG.2
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  by_cases hCEG : (∀ r, posImage (F := F) C.edges C.base r =
      posImage (F := F) E.edges E.base r) ∧
      (∀ r, posImage (F := F) C.edges C.base r =
        posImage (F := F) G.edges G.base r)
  · have hconn := middleConnected_fourCube_of_three_commonMatching_posImage_eq
      C E G D hCE hCG hCEG.1 hCEG.2
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  by_cases hDEG : (∀ r, posImage (F := F) D.edges D.base r =
      posImage (F := F) E.edges E.base r) ∧
      (∀ r, posImage (F := F) D.edges D.base r =
        posImage (F := F) G.edges G.base r)
  · have hDE : cubePairs D.edges D.base = cubePairs E.edges E.base :=
      hCD.symm.trans hCE
    have hDG : cubePairs D.edges D.base = cubePairs G.edges G.base :=
      hCD.symm.trans hCG
    have hconn := middleConnected_fourCube_of_three_commonMatching_posImage_eq
      D E G C hDE hDG hDEG.1 hDEG.2
    exact Or.inl (by
      simpa only [add_assoc, add_comm, add_left_comm] using hconn)
  exact Or.inr ⟨hCDE, hCDG, hCEG, hDEG⟩

/-- **Exact four-cube coefficient residual.**  Higher detection of four
nonzero signed depth-three cubes proves middle connectivity or isolates one
of the displayed common-position-image or double-unpaired-move geometries. -/
theorem middleConnected_or_coefficientResidual_of_higherDetected_fourCube
    {q : ℕ} (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      FourCubeCoefficientResidual C D E G := by
  have commonCase : ∀ (hCD : cubePairs C.edges C.base = cubePairs D.edges D.base),
      cubePairs C.edges C.base = cubePairs E.edges E.base →
      cubePairs C.edges C.base = cubePairs G.edges G.base →
      MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
        FourCubeCoefficientResidual C D E G := by
    intro hCD hCE hCG
    rcases middleConnected_or_noTripleCommonPosImage_of_commonMatching
      C D E G hCD hCE hCG with hconn | hres
    · exact Or.inl hconn
    · exact Or.inr (Or.inl ⟨⟨hCD, hCE, hCG⟩, hres⟩)
  rcases cubePairs_common_or_twoPairs_of_higherDetected_fourCube
    C D E G hhigher hC hD hE hG with hcommon | hCD_EG | hCE_DG | hCG_DE
  · exact commonCase hcommon.1 hcommon.2.1 hcommon.2.2
  · by_cases hCE : cubePairs C.edges C.base = cubePairs E.edges E.base
    · exact commonCase hCD_EG.1 hCE (hCE.trans hCD_EG.2)
    · rcases middleConnected_or_unpairedBaseMoves_of_twoPairs
        C D E G hhigher hCD_EG.1 hCD_EG.2 hCE hC hD hE hG with hconn | hmoves
      · exact Or.inl hconn
      · exact Or.inr (Or.inr (Or.inl
          ⟨hCD_EG.1, hCD_EG.2, hCE, hmoves.1, hmoves.2⟩))
  · by_cases hCD : cubePairs C.edges C.base = cubePairs D.edges D.base
    · exact commonCase hCD hCE_DG.1 (hCD.trans hCE_DG.2)
    · have hhigherSwap : ∀ T : Finset (Fin (2 * q)),
          Detected (eval C + eval E + eval D + eval G) T → 3 < T.card := by
        intro T hdet
        apply hhigher T
        have heq : eval C + eval E + eval D + eval G =
            eval C + eval D + eval E + eval G := by
          abel
        rwa [heq] at hdet
      rcases middleConnected_or_unpairedBaseMoves_of_twoPairs
        C E D G hhigherSwap hCE_DG.1 hCE_DG.2 hCD hC hE hD hG with hconn | hmoves
      · exact Or.inl (by
          simpa only [add_assoc, add_comm, add_left_comm] using hconn)
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hCE_DG.1, hCE_DG.2, hCD, hmoves.1, hmoves.2⟩)))
  · by_cases hCD : cubePairs C.edges C.base = cubePairs D.edges D.base
    · exact commonCase hCD (hCD.trans hCG_DE.2) hCG_DE.1
    · have hhigherSwap : ∀ T : Finset (Fin (2 * q)),
          Detected (eval C + eval G + eval D + eval E) T → 3 < T.card := by
        intro T hdet
        apply hhigher T
        have heq : eval C + eval G + eval D + eval E =
            eval C + eval D + eval E + eval G := by
          abel
        rwa [heq] at hdet
      rcases middleConnected_or_unpairedBaseMoves_of_twoPairs
        C G D E hhigherSwap hCG_DE.1 hCG_DE.2 hCD hC hG hD hE with hconn | hmoves
      · exact Or.inl (by
          simpa only [add_assoc, add_comm, add_left_comm] using hconn)
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hCG_DE.1, hCG_DE.2, hCD, hmoves.1, hmoves.2⟩)))

end Zpd.PaperM2.FourCubeResidual
