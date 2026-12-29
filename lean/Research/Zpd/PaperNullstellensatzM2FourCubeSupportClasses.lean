import Research.Zpd.PaperNullstellensatzM2ThreeCubeHigher
import Research.Zpd.PaperNullstellensatzM2FourCubeGeometry

/-!
# Four cube-support classes with exact coefficient aggregation

The three-support-class separator theorem aggregates an arbitrary finite list
into three signed cubes. This module extends that aggregation to four support
classes. At depth three, higher detection then gives a precise dichotomy:
an aggregated coefficient vanishes and the established three-cube theorem
proves middle connectivity, or all four coefficients are nonzero and the
four-cube matching classification applies. No noncancellation premise is
added, and zero-coefficient terms in the original list are ignored.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeSupport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeSupportRigidity
open Zpd.PaperM2.GeneratedPrivacySeparators
open Zpd.PaperM2.ThreeCubeHigher
open Zpd.PaperM2.ThreeCubePrivate
open Zpd.PaperM2.FourCubeGeometry

universe u
variable {F : Type u} [Field F]

/-- An expansion has four reference support classes when every nonzero term
has the support of one of the four displayed cubes. Terms with coefficient
zero are unrestricted because they make no contribution to `evalList`. -/
def FourCubeSupportClasses {m t : ℕ} (C₀ C₁ C₂ C₃ : CubeTerm F m t)
    (Cs : List (CubeTerm F m t)) : Prop :=
  ∀ D ∈ Cs, D.coeff ≠ 0 →
    wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₀.edges C₀.base) ∨
      wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₁.edges C₁.base) ∨
      wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₂.edges C₂.base) ∨
      wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₃.edges C₃.base)

/-- The matching conclusion of the canonical four-cube classification, named
so that it can be transported alongside explicit aggregated coefficients. -/
def FourCubeMatchingAlternative {q : ℕ}
    (C₀ C₁ C₂ C₃ : CubeTerm F (2 * q) 3) : Prop :=
  (cubePairs C₀.edges C₀.base = cubePairs C₁.edges C₁.base ∧
    cubePairs C₀.edges C₀.base = cubePairs C₂.edges C₂.base ∧
    cubePairs C₀.edges C₀.base = cubePairs C₃.edges C₃.base) ∨
  (cubePairs C₀.edges C₀.base = cubePairs C₁.edges C₁.base ∧
    cubePairs C₂.edges C₂.base = cubePairs C₃.edges C₃.base) ∨
  (cubePairs C₀.edges C₀.base = cubePairs C₂.edges C₂.base ∧
    cubePairs C₁.edges C₁.base = cubePairs C₃.edges C₃.base) ∨
  (cubePairs C₀.edges C₀.base = cubePairs C₃.edges C₃.base ∧
    cubePairs C₁.edges C₁.base = cubePairs C₂.edges C₂.base)

/-- **Four-support-class collapse.** An arbitrary-length expansion with four
reference supports is a sum of four scalar multiples of the reference cubes.
Each scalar accumulates all signed rigidity scalars in its class, so internal
cancellation and arbitrarily many terms are allowed. -/
theorem exists_scalars_of_fourCubeSupportClasses {m t : ℕ}
    (C₀ C₁ C₂ C₃ : CubeTerm F m t) :
    ∀ (Cs : List (CubeTerm F m t)), FourCubeSupportClasses C₀ C₁ C₂ C₃ Cs →
      ∃ a₀ a₁ a₂ a₃ : F,
        evalList Cs = a₀ • cubeVec (F := F) C₀.edges C₀.base +
          a₁ • cubeVec (F := F) C₁.edges C₁.base +
          a₂ • cubeVec (F := F) C₂.edges C₂.base +
          a₃ • cubeVec (F := F) C₃.edges C₃.base
  | [], _ => by
      refine ⟨0, 0, 0, 0, ?_⟩
      rw [evalList_nil, zero_smul, zero_smul, zero_smul, zero_smul,
        add_zero, add_zero, add_zero]
  | D :: Cs, hclass => by
      have htail : FourCubeSupportClasses C₀ C₁ C₂ C₃ Cs := by
        intro E hE hEcoeff
        exact hclass E (List.mem_cons_of_mem D hE) hEcoeff
      obtain ⟨a₀, a₁, a₂, a₃, ih⟩ :=
        exists_scalars_of_fourCubeSupportClasses C₀ C₁ C₂ C₃ Cs htail
      by_cases hDzero : D.coeff = 0
      · refine ⟨a₀, a₁, a₂, a₃, ?_⟩
        rw [evalList_cons, ih]
        unfold eval
        rw [hDzero, zero_smul, zero_add]
      · have hDclass := hclass D List.mem_cons_self hDzero
        rcases hDclass with hD₀ | hD₁ | hD₂ | hD₃
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₀.disjoint D.disjoint C₀.base D.base hD₀.symm
          refine ⟨D.coeff * s + a₀, a₁, a₂, a₃, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base +
                  a₃ • cubeVec (F := F) C₃.edges C₃.base) := by
              rw [ih]
              rfl
            _ = (D.coeff * s + a₀) • cubeVec (F := F) C₀.edges C₀.base +
                a₁ • cubeVec (F := F) C₁.edges C₁.base +
                a₂ • cubeVec (F := F) C₂.edges C₂.base +
                a₃ • cubeVec (F := F) C₃.edges C₃.base := by
              rw [hDs, smul_smul, add_smul]
              abel
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₁.disjoint D.disjoint C₁.base D.base hD₁.symm
          refine ⟨a₀, D.coeff * s + a₁, a₂, a₃, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base +
                  a₃ • cubeVec (F := F) C₃.edges C₃.base) := by
              rw [ih]
              rfl
            _ = a₀ • cubeVec (F := F) C₀.edges C₀.base +
                (D.coeff * s + a₁) • cubeVec (F := F) C₁.edges C₁.base +
                a₂ • cubeVec (F := F) C₂.edges C₂.base +
                a₃ • cubeVec (F := F) C₃.edges C₃.base := by
              rw [hDs, smul_smul, add_smul]
              abel
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₂.disjoint D.disjoint C₂.base D.base hD₂.symm
          refine ⟨a₀, a₁, D.coeff * s + a₂, a₃, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base +
                  a₃ • cubeVec (F := F) C₃.edges C₃.base) := by
              rw [ih]
              rfl
            _ = a₀ • cubeVec (F := F) C₀.edges C₀.base +
                a₁ • cubeVec (F := F) C₁.edges C₁.base +
                (D.coeff * s + a₂) • cubeVec (F := F) C₂.edges C₂.base +
                a₃ • cubeVec (F := F) C₃.edges C₃.base := by
              rw [hDs, smul_smul, add_smul]
              abel
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₃.disjoint D.disjoint C₃.base D.base hD₃.symm
          refine ⟨a₀, a₁, a₂, D.coeff * s + a₃, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base +
                  a₃ • cubeVec (F := F) C₃.edges C₃.base) := by
              rw [ih]
              rfl
            _ = a₀ • cubeVec (F := F) C₀.edges C₀.base +
                a₁ • cubeVec (F := F) C₁.edges C₁.base +
                a₂ • cubeVec (F := F) C₂.edges C₂.base +
                (D.coeff * s + a₃) • cubeVec (F := F) C₃.edges C₃.base := by
              rw [hDs, smul_smul, add_smul]
              abel

/-- **Coefficient-aware four-support reduction.** For a higher-detected
arbitrary-length depth-three expansion with four support classes, either some
aggregated class cancels completely and middle connectivity follows from the
three-cube theorem, or there is an explicit four-nonzero-cube representation
satisfying the common-matching/two-repeated-pairs classification. -/
theorem middleConnected_or_nonzero_fourCubeMatching_of_higherDetected
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (Cs : List (CubeTerm F (2 * q) 3))
    (C₀ C₁ C₂ C₃ : CubeTerm F (2 * q) 3)
    (hα : α = evalList Cs)
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected α T → 3 < T.card)
    (hclass : FourCubeSupportClasses C₀ C₁ C₂ C₃ Cs) :
    MiddleConnected α q (q + 1) ∨
      ∃ a₀ a₁ a₂ a₃ : F, a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
        α = a₀ • cubeVec (F := F) C₀.edges C₀.base +
          a₁ • cubeVec (F := F) C₁.edges C₁.base +
          a₂ • cubeVec (F := F) C₂.edges C₂.base +
          a₃ • cubeVec (F := F) C₃.edges C₃.base ∧
        FourCubeMatchingAlternative C₀ C₁ C₂ C₃ := by
  obtain ⟨a₀, a₁, a₂, a₃, heval⟩ :=
    exists_scalars_of_fourCubeSupportClasses C₀ C₁ C₂ C₃ Cs hclass
  let D₀ : CubeTerm F (2 * q) 3 := { C₀ with coeff := a₀ }
  let D₁ : CubeTerm F (2 * q) 3 := { C₁ with coeff := a₁ }
  let D₂ : CubeTerm F (2 * q) 3 := { C₂ with coeff := a₂ }
  let D₃ : CubeTerm F (2 * q) 3 := { C₃ with coeff := a₃ }
  have hfour : evalList Cs = eval D₀ + eval D₁ + eval D₂ + eval D₃ := by
    rw [heval]
    rfl
  have hhigherFour : ∀ T : Finset (Fin (2 * q)),
      Detected (eval D₀ + eval D₁ + eval D₂ + eval D₃) T → 3 < T.card := by
    intro T hT
    apply hhigher T
    rw [hα, hfour]
    exact hT
  by_cases ha₀ : a₀ = 0
  · left
    have hthree : evalList Cs = eval D₁ + eval D₂ + eval D₃ := by
      rw [hfour]
      unfold eval
      dsimp only [D₀]
      rw [ha₀, zero_smul, zero_add]
    have hhigherThree : ∀ T : Finset (Fin (2 * q)),
        Detected (eval D₁ + eval D₂ + eval D₃) T → 3 < T.card := by
      intro T hT
      apply hhigher T
      rw [hα, hthree]
      exact hT
    have hconn := middleConnected_threeCube_of_higherDetected_general
      D₁ D₂ D₃ hhigherThree
    rw [hα, hthree]
    exact hconn
  by_cases ha₁ : a₁ = 0
  · left
    have hthree : evalList Cs = eval D₀ + eval D₂ + eval D₃ := by
      rw [hfour]
      unfold eval
      dsimp only [D₁]
      rw [ha₁, zero_smul]
      abel
    have hhigherThree : ∀ T : Finset (Fin (2 * q)),
        Detected (eval D₀ + eval D₂ + eval D₃) T → 3 < T.card := by
      intro T hT
      apply hhigher T
      rw [hα, hthree]
      exact hT
    have hconn := middleConnected_threeCube_of_higherDetected_general
      D₀ D₂ D₃ hhigherThree
    rw [hα, hthree]
    exact hconn
  by_cases ha₂ : a₂ = 0
  · left
    have hthree : evalList Cs = eval D₀ + eval D₁ + eval D₃ := by
      rw [hfour]
      unfold eval
      dsimp only [D₂]
      rw [ha₂, zero_smul]
      abel
    have hhigherThree : ∀ T : Finset (Fin (2 * q)),
        Detected (eval D₀ + eval D₁ + eval D₃) T → 3 < T.card := by
      intro T hT
      apply hhigher T
      rw [hα, hthree]
      exact hT
    have hconn := middleConnected_threeCube_of_higherDetected_general
      D₀ D₁ D₃ hhigherThree
    rw [hα, hthree]
    exact hconn
  by_cases ha₃ : a₃ = 0
  · left
    have hthree : evalList Cs = eval D₀ + eval D₁ + eval D₂ := by
      rw [hfour]
      unfold eval
      dsimp only [D₃]
      rw [ha₃, zero_smul, add_zero]
    have hhigherThree : ∀ T : Finset (Fin (2 * q)),
        Detected (eval D₀ + eval D₁ + eval D₂) T → 3 < T.card := by
      intro T hT
      apply hhigher T
      rw [hα, hthree]
      exact hT
    have hconn := middleConnected_threeCube_of_higherDetected_general
      D₀ D₁ D₂ hhigherThree
    rw [hα, hthree]
    exact hconn
  right
  have hmatch := cubePairs_common_or_twoPairs_of_higherDetected_fourCube
    D₀ D₁ D₂ D₃ hhigherFour ha₀ ha₁ ha₂ ha₃
  refine ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hα.trans heval, ?_⟩
  exact hmatch

end Zpd.PaperM2.FourCubeSupport
