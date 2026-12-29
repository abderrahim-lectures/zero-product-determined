import Research.Zpd.PaperNullstellensatzM2FourCubePairImageResidual
import Research.Zpd.PaperNullstellensatzM2FourCubeUnpairedSeparator

/-!
# The combined sharp four-cube coefficient residual

P146 sharpens the two disjoint geometric branches of P145 in different ways.
Equal position images on any pair give middle connectivity in the common-
matching branch, while an unpaired move gives proper-cover detection in each
repeated-pair branch.  This module combines both conclusions in one predicate
and proves that either refinement may be forgotten independently.

The remaining common-matching geometry has six pairwise-distinct global
position images.  The remaining repeated-pair geometries still include their
common covers, where cross-matching cancellation is allowed.  No unrestricted
connectivity or source-theorem claim is made.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeSharpResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.FourCubePairImageResidual
open Zpd.PaperM2.FourCubeUnpairedSeparator

universe u
variable {F : Type u} [Field F]

/-- The exact P146 residual: the proper-cover residual supplied by the two
unpaired-move separators, strengthened further so that every common-matching
configuration has pairwise-distinct global position images. -/
def FourCubeSharpResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3) : Prop :=
  FourCubeProperCoverResidual C D E G ∧
    ((cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base) →
      PairwiseDistinctPosImage C D E G)

/-- Forgetting only the pairwise-position-image strengthening recovers the
proper-cover residual with its separator detection data intact. -/
theorem properCoverResidual_of_sharpResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeSharpResidual C D E G) :
    FourCubeProperCoverResidual C D E G := by
  exact hres.1

/-- Forgetting only the proper-cover detection interface recovers the
pair-image residual, whose common-matching branch is still pairwise distinct. -/
theorem pairImageResidual_of_sharpResidual {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hres : FourCubeSharpResidual C D E G) :
    FourCubePairImageResidual C D E G := by
  refine ⟨coefficientResidual_of_properCoverResidual C D E G hres.1, hres.2⟩

/-- **Combined P146 four-cube residual.**  Higher detection proves middle
connectivity or the exact sharp residual.  In the common-matching case, any
equal pair of position images would give middle connectivity; otherwise all
six pairs are distinct.  Repeated-pair alternatives retain their proper-cover
separator detection unchanged. -/
theorem middleConnected_or_sharpResidual_of_higherDetected_fourCube {q : ℕ}
    (C D E G : CubeTerm F (2 * q) 3)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E + eval G) T → 3 < T.card)
    (hC : C.coeff ≠ 0) (hD : D.coeff ≠ 0) (hE : E.coeff ≠ 0)
    (hG : G.coeff ≠ 0) :
    MiddleConnected (eval C + eval D + eval E + eval G) q (q + 1) ∨
      FourCubeSharpResidual C D E G := by
  rcases middleConnected_or_properCoverResidual_of_higherDetected_fourCube
    C D E G hhigher hC hD hE hG with hconn | hres
  · exact Or.inl hconn
  · by_cases hcommon : cubePairs C.edges C.base = cubePairs D.edges D.base ∧
      cubePairs C.edges C.base = cubePairs E.edges E.base ∧
      cubePairs C.edges C.base = cubePairs G.edges G.base
    · rcases middleConnected_or_pairwiseDistinctPosImage_of_commonMatching
        C D E G hcommon.1 hcommon.2.1 hcommon.2.2 with hconn | hdistinct
      · exact Or.inl hconn
      · exact Or.inr ⟨hres, fun _ => hdistinct⟩
    · exact Or.inr ⟨hres, fun h => (hcommon h).elim⟩

end Zpd.PaperM2.FourCubeSharpResidual
