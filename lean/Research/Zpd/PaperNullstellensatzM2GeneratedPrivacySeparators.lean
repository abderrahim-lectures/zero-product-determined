import Research.Zpd.PaperNullstellensatzM2CubeSupportRigidity

/-!
# Finite support-class separators for higher-detected expansions

Duplicate cube supports need not be separated by a joint-privacy argument:
cube-support rigidity collapses each support class to one scalar cube.  This
file proves the resulting arbitrary-length connectivity theorem when all
nonzero terms have at most three distinct supports.  The three aggregated
coefficients may be zero; the canonical higher-detected three-cube theorem
handles those cases without an additional noncancellation hypothesis.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.GeneratedPrivacySeparators

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.CubeSupportRigidity
open Zpd.PaperM2.ThreeCubePrivate

universe u
variable {F : Type u} [Field F]

/-- An expansion has three reference support classes when every term with a
nonzero coefficient has the support of one of the three displayed cubes.
Zero-coefficient terms are ignored because they do not affect evaluation. -/
def ThreeCubeSupportClasses {m t : ℕ} (C₀ C₁ C₂ : CubeTerm F m t)
    (Cs : List (CubeTerm F m t)) : Prop :=
  ∀ D ∈ Cs, D.coeff ≠ 0 →
    wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₀.edges C₀.base) ∨
      wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₁.edges C₁.base) ∨
      wordSupport (cubeVec (F := F) D.edges D.base) =
        wordSupport (cubeVec (F := F) C₂.edges C₂.base)

/-- **Finite support-class collapse.**  An arbitrary-length expansion with
three support classes is the sum of three scalar multiples of the reference
cubes.  Each new scalar is the sum of the signed rigidity scalars in its
class; no lower bound on the number of cancelling terms is needed. -/
theorem exists_scalars_of_threeCubeSupportClasses {m t : ℕ}
    (C₀ C₁ C₂ : CubeTerm F m t) :
    ∀ (Cs : List (CubeTerm F m t)), ThreeCubeSupportClasses C₀ C₁ C₂ Cs →
      ∃ a₀ a₁ a₂ : F,
        evalList Cs = a₀ • cubeVec (F := F) C₀.edges C₀.base +
          a₁ • cubeVec (F := F) C₁.edges C₁.base +
          a₂ • cubeVec (F := F) C₂.edges C₂.base
  | [], _ => by
      refine ⟨0, 0, 0, ?_⟩
      rw [evalList_nil, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  | D :: Cs, hclass => by
      have htail : ThreeCubeSupportClasses C₀ C₁ C₂ Cs := by
        intro E hE hEcoeff
        exact hclass E (List.mem_cons_of_mem D hE) hEcoeff
      obtain ⟨a₀, a₁, a₂, ih⟩ :=
        exists_scalars_of_threeCubeSupportClasses C₀ C₁ C₂ Cs htail
      by_cases hDzero : D.coeff = 0
      · refine ⟨a₀, a₁, a₂, ?_⟩
        rw [evalList_cons, ih]
        unfold eval
        rw [hDzero, zero_smul, zero_add]
      · have hDclass := hclass D List.mem_cons_self hDzero
        rcases hDclass with hD₀ | hD₁ | hD₂
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₀.disjoint D.disjoint C₀.base D.base hD₀.symm
          refine ⟨D.coeff * s + a₀, a₁, a₂, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base) := by
              rw [ih]
              rfl
            _ = (D.coeff * s + a₀) • cubeVec (F := F) C₀.edges C₀.base +
                a₁ • cubeVec (F := F) C₁.edges C₁.base +
                a₂ • cubeVec (F := F) C₂.edges C₂.base := by
              rw [hDs, smul_smul, add_smul]
              abel
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₁.disjoint D.disjoint C₁.base D.base hD₁.symm
          refine ⟨a₀, D.coeff * s + a₁, a₂, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base) := by
              rw [ih]
              rfl
            _ = a₀ • cubeVec (F := F) C₀.edges C₀.base +
                (D.coeff * s + a₁) • cubeVec (F := F) C₁.edges C₁.base +
                a₂ • cubeVec (F := F) C₂.edges C₂.base := by
              rw [hDs, smul_smul, add_smul]
              abel
        · obtain ⟨s, hs, hDs⟩ := exists_smul_cubeVec_of_wordSupport_eq
            C₂.disjoint D.disjoint C₂.base D.base hD₂.symm
          refine ⟨a₀, a₁, D.coeff * s + a₂, ?_⟩
          calc
            evalList (D :: Cs) = eval D + evalList Cs := evalList_cons D Cs
            _ = D.coeff • cubeVec (F := F) D.edges D.base +
                (a₀ • cubeVec (F := F) C₀.edges C₀.base +
                  a₁ • cubeVec (F := F) C₁.edges C₁.base +
                  a₂ • cubeVec (F := F) C₂.edges C₂.base) := by
              rw [ih]
              rfl
            _ = a₀ • cubeVec (F := F) C₀.edges C₀.base +
                a₁ • cubeVec (F := F) C₁.edges C₁.base +
                (D.coeff * s + a₂) • cubeVec (F := F) C₂.edges C₂.base := by
              rw [hDs, smul_smul, add_smul]
              abel

/-- **Higher detection from a finite three-support separator.**  Every
higher-detected depth-three expansion whose nonzero terms use at most three
cube supports is middle-connected, regardless of its list length.  After the
support-class collapse, the canonical three-cube theorem applies even when
one or more aggregated coefficients vanish. -/
theorem middleConnected_of_higherDetected_of_threeCubeSupportClasses
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (Cs : List (CubeTerm F (2 * q) 3)) (C₀ C₁ C₂ : CubeTerm F (2 * q) 3)
    (hα : α = evalList Cs)
    (hhigher : ∀ T : Finset (Fin (2 * q)), Detected α T → 3 < T.card)
    (hclass : ThreeCubeSupportClasses C₀ C₁ C₂ Cs) :
    MiddleConnected α q (q + 1) := by
  obtain ⟨a₀, a₁, a₂, heval⟩ :=
    exists_scalars_of_threeCubeSupportClasses C₀ C₁ C₂ Cs hclass
  let D₀ : CubeTerm F (2 * q) 3 := { C₀ with coeff := a₀ }
  let D₁ : CubeTerm F (2 * q) 3 := { C₁ with coeff := a₁ }
  let D₂ : CubeTerm F (2 * q) 3 := { C₂ with coeff := a₂ }
  have hthree : evalList Cs = eval D₀ + eval D₁ + eval D₂ := by
    rw [heval]
    rfl
  have hhigherThree : ∀ T : Finset (Fin (2 * q)),
      Detected (eval D₀ + eval D₁ + eval D₂) T → 3 < T.card := by
    intro T hT
    apply hhigher T
    rw [hα, hthree]
    exact hT
  have hconn := middleConnected_threeCube_of_higherDetected D₀ D₁ D₂ hhigherThree
  rw [hα, hthree]
  exact hconn

end Zpd.PaperM2.GeneratedPrivacySeparators
