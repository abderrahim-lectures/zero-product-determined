import Research.Zpd.PaperNullstellensatzM2GeneratedPrivacySeparators
import Research.Zpd.PaperNullstellensatzM2ThreeCubeGeneral

/-!
# Higher-detected three-cube expansions at arbitrary depth

The matching classification in `ThreeCubeGeneral` is already depth
polymorphic.  We assemble it with the all-field common-matching theorem from
`ThreeCubePrivate`, rather than restricting the final step to depth three.
The same transport applies after aggregating an arbitrary list into at most
three cube-support classes.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ThreeCubeHigher

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.ThreeCubeCombination
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.ThreeCubePrivate
open Zpd.PaperM2.GeneratedPrivacySeparators

universe u
variable {F : Type u} [Field F]


/-- One signed cube at arbitrary depth has connected detected middle graph. -/
theorem middleConnected_eval_general {q t : ℕ} (C : CubeTerm F (2 * q) t) :
    MiddleConnected (eval C) q (q + 1) := by
  by_cases hc : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hc, zero_smul]
    rw [hzero]
    exact Zpd.PaperM2.SupportSurgery.middleConnected_zero
  · unfold eval
    apply middleConnected_smul_of_ne_zero hc
    exact Zpd.PaperM2.PartitionKernel.middleConnected_cubeVec
      (Nat.le_refl (q + 1)) C.disjoint C.base

/-- Two signed cubes at arbitrary equal depth have connected detected middle
 graph.  A nonzero leading coefficient is factored out before applying the
 canonical two-cube theorem. -/
theorem middleConnected_eval_pair_general {q t : ℕ} (C D : CubeTerm F (2 * q) t) :
    MiddleConnected (eval C + eval D) q (q + 1) := by
  by_cases hC : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hC, zero_smul]
    rw [hzero, zero_add]
    exact middleConnected_eval_general D
  · let c : F := C.coeff⁻¹ * D.coeff
    have hvec : eval C + eval D = C.coeff •
        (cubeVec (F := F) C.edges C.base +
          c • cubeVec (F := F) D.edges D.base) := by
      unfold eval c
      rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hC, one_mul]
    rw [hvec]
    apply middleConnected_smul_of_ne_zero hC
    exact Zpd.PaperM2.TwoCubeConnectivity.middleConnected_add_smul_cubeVec
      C.disjoint D.disjoint C.base D.base c

/-- Three signed cubes of any fixed depth are middle-connected when every
 detected set has more than `t` labels.  The absence of such small detected
 sets forces a common matching; the common-matching theorem is valid at the
 same arbitrary depth. -/
theorem middleConnected_threeCube_of_higherDetected_general {q t : ℕ}
    (C D E : CubeTerm F (2 * q) t)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E) T → t < T.card) :
    MiddleConnected (eval C + eval D + eval E) q (q + 1) := by
  by_cases hC : C.coeff = 0
  · have hzero : eval C = 0 := by
      unfold eval
      rw [hC, zero_smul]
    rw [hzero, zero_add]
    exact middleConnected_eval_pair_general D E
  by_cases hD : D.coeff = 0
  · have hzero : eval D = 0 := by
      unfold eval
      rw [hD, zero_smul]
    rw [hzero, add_zero]
    exact middleConnected_eval_pair_general C E
  by_cases hE : E.coeff = 0
  · have hzero : eval E = 0 := by
      unfold eval
      rw [hE, zero_smul]
    rw [hzero, add_zero]
    exact middleConnected_eval_pair_general C D
  have hno : ∀ T : Finset (Fin (2 * q)), T.card ≤ t →
      ¬ Detected (eval C + eval D + eval E) T := by
    intro T hTcard hdet
    exact (Nat.not_lt_of_ge hTcard) (hhigher T hdet)
  obtain ⟨hCD, hCE⟩ := Zpd.PaperM2.ThreeCubeGeneral.cubePairs_eq_and_eq_of_not_detected_le
    C D E hno hC hD hE
  exact middleConnected_threeCube_of_commonMatching C D E hCD hCE hC hD hE

/-- The three-element list form of arbitrary-depth higher-detected
 connectivity. -/
theorem middleConnected_evalList_triple_of_higherDetected_general {q t : ℕ}
    (C D E : CubeTerm F (2 * q) t)
    (hhigher : ∀ T : Finset (Fin (2 * q)),
      Detected (evalList [C, D, E]) T → t < T.card) :
    MiddleConnected (evalList [C, D, E]) q (q + 1) := by
  have hhigher' : ∀ T : Finset (Fin (2 * q)),
      Detected (eval C + eval D + eval E) T → t < T.card := by
    intro T hdet
    apply hhigher T
    simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hdet
  have hconn := middleConnected_threeCube_of_higherDetected_general C D E hhigher'
  simpa only [evalList_cons, evalList_nil, add_zero, add_assoc] using hconn

/-- Arbitrary-length expansions with at most three cube-support classes are
 middle-connected at every depth whenever all their detected sets have more
 than `t` labels.  Zero coefficients and zero aggregated class scalars are
 handled by the three-cube theorem itself. -/
theorem middleConnected_of_higherDetected_of_threeCubeSupportClasses_general
    {q t : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (Cs : List (CubeTerm F (2 * q) t)) (C₀ C₁ C₂ : CubeTerm F (2 * q) t)
    (hα : α = evalList Cs)
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected α T → t < T.card)
    (hclass : ThreeCubeSupportClasses C₀ C₁ C₂ Cs) :
    MiddleConnected α q (q + 1) := by
  obtain ⟨a₀, a₁, a₂, heval⟩ :=
    exists_scalars_of_threeCubeSupportClasses C₀ C₁ C₂ Cs hclass
  let D₀ : CubeTerm F (2 * q) t := { C₀ with coeff := a₀ }
  let D₁ : CubeTerm F (2 * q) t := { C₁ with coeff := a₁ }
  let D₂ : CubeTerm F (2 * q) t := { C₂ with coeff := a₂ }
  have hthree : evalList Cs = eval D₀ + eval D₁ + eval D₂ := by
    rw [heval]
    rfl
  have hhigherThree : ∀ T : Finset (Fin (2 * q)),
      Detected (eval D₀ + eval D₁ + eval D₂) T → t < T.card := by
    intro T hT
    apply hhigher T
    rw [hα, hthree]
    exact hT
  have hconn := middleConnected_threeCube_of_higherDetected_general
    D₀ D₁ D₂ hhigherThree
  rw [hα, hthree]
  exact hconn

/-- Even-boundary partition proportionality for the same arbitrary-depth,
 arbitrary-length three-support-class family. -/
theorem exists_smul_of_partitionProp_of_threeCubeSupportClasses_general
    {q t : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (Cs : List (CubeTerm F (2 * q) t)) (C₀ C₁ C₂ : CubeTerm F (2 * q) t)
    (hα : α = evalList Cs) (hP : PartitionProp α β (q + 2))
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected α T → t < T.card)
    (hclass : ThreeCubeSupportClasses C₀ C₁ C₂ Cs) :
    ∃ lam : F, β = lam • α := by
  have hmid : MiddleConnected α q (q + 1) :=
    middleConnected_of_higherDetected_of_threeCubeSupportClasses_general
      Cs C₀ C₁ C₂ hα hhigher hclass
  exact Zpd.PaperM2.MiddlePartition.exists_smul_of_partitionProp_of_middleConnected_even
    hq hmid hP

end Zpd.PaperM2.ThreeCubeHigher
