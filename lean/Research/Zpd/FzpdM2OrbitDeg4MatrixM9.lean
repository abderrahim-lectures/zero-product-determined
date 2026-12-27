import Research.Zpd.FzpdM2OrbitDeg4BridgeM9

/-!
# The 23-by-23 integral matrices for the degree-four action

Coordinates `1, …, 23` of a normalized vector are identified with `Fin 23 → F`.
The explicit integer matrix below implements pullback by a word permutation
followed by subtraction of its zeroth coefficient times `s₄`.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg4M9

noncomputable section

variable {F : Type*} [Field F]

/-- Drop the zeroth coordinate. -/
def n4ToVec (v : N4 F) : Fin 23 → F := fun i => v.1 i.succ

/-- Prepend a zero coordinate. -/
def vecToN4 (v : Fin 23 → F) : N4 F := ⟨Fin.cons 0 v, rfl⟩

/-- Linear equivalence between normalized vectors and 23 coordinates. -/
def n4Equiv : N4 F ≃ₗ[F] (Fin 23 → F) where
  toFun := n4ToVec
  invFun := vecToN4
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (show v.1 0 = 0 from v.property).symm
    · rfl
  right_inv v := rfl

lemma n4ToVec_injective : Function.Injective (n4ToVec (F := F)) :=
  n4Equiv.injective

lemma vecToN4_n4ToVec (v : N4 F) : vecToN4 (n4ToVec v) = v :=
  n4Equiv.symm_apply_apply v

lemma n4ToVec_vecToN4 (v : Fin 23 → F) : n4ToVec (vecToN4 v) = v := rfl

lemma n4ToVec_eq_zero_iff (v : N4 F) : n4ToVec v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply n4ToVec_injective
    rw [h]
    rfl
  · intro h
    rw [h]
    rfl

/-- The integral matrix of the normalized word action. -/
def actMatrixZ (g : G4Paper) : Matrix (Fin 23) (Fin 23) ℤ := fun i j =>
  (if (g4IdxComp g).symm i.succ = j.succ then 1 else 0) -
    (if (g4IdxComp g).symm 0 = j.succ then Zpd.M2Deg4.s4Sign i.succ else 0)

/-- The same matrix over an arbitrary field. -/
def actMatrix4 (F : Type*) [Field F] (g : G4Paper) : Matrix (Fin 23) (Fin 23) F :=
  fun i j => (actMatrixZ g i j : F)

lemma actG4Comp_apply (g : G4Paper) (v : P4c F) (i : Fin 24) :
    actG4Comp g v i = v ((g4IdxComp g).symm i) := by
  change v (permIndex4 (g.1⁻¹ * w4permC i * (revPow4 g.2)⁻¹)) =
    v ((g4IdxComp g).symm i)
  rw [g4IdxComp_symm_apply]

lemma sum_succ_ite (a : Fin 24) (ha : a ≠ 0) (z : F) (v : Fin 24 → F) :
    (∑ j : Fin 23, (if a = j.succ then z else 0) * v j.succ) = z * v a := by
  obtain ⟨ja, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
  simp only [Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma sum_zero_ite (z : F) (v : Fin 24 → F) :
    (∑ j : Fin 23, (if (0 : Fin 24) = j.succ then z else 0) * v j.succ) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h : (0 : Fin 24) ≠ j.succ := (Fin.succ_ne_zero j).symm
  rw [if_neg h, zero_mul]

/-- The explicit matrix implements the normalized action on coordinates. -/
lemma actMatrix4_mulVec (g : G4Paper) (v : N4 F) :
    actMatrix4 F g *ᵥ n4ToVec v = n4ToVec (actN4 g v) := by
  funext i
  let a : Fin 24 := (g4IdxComp g).symm i.succ
  let b : Fin 24 := (g4IdxComp g).symm 0
  change (∑ j, (actMatrixZ g i j : F) * v.1 j.succ) =
    norm4 (actG4Comp g v.1) i.succ
  rw [norm4]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [actG4Comp_apply, actG4Comp_apply]
  change (∑ j, (actMatrixZ g i j : F) * v.1 j.succ) =
    v.1 a - v.1 b * s4Coeff F i.succ
  have hsplit : (∑ j, (actMatrixZ g i j : F) * v.1 j.succ) =
      (∑ j : Fin 23, (if a = j.succ then (1 : F) else 0) * v.1 j.succ) -
        s4Coeff F i.succ *
          (∑ j : Fin 23, (if b = j.succ then (1 : F) else 0) * v.1 j.succ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [actMatrixZ, a, b, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero, s4Coeff, Zpd.M2Deg4.s4]
    rw [sub_mul]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [hsplit]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exfalso
      have hi : i.succ = 0 := by
        apply (g4IdxComp g).symm.injective
        change a = b
        rw [ha, hb]
      exact Fin.succ_ne_zero i hi
    · rw [ha, sum_zero_ite, sum_succ_ite b hb,
        show v.1 0 = 0 from v.property]
      ring
  · by_cases hb : b = 0
    · rw [hb, sum_zero_ite, sum_succ_ite a ha,
        show v.1 0 = 0 from v.property]
      ring
    · rw [sum_succ_ite a ha, sum_succ_ite b hb]
      ring

/-- The matrix whose kernel is the fixed space of a scaled group element. -/
def fixedMatrix (F : Type*) [Field F] (h : Fˣ × G4Paper) :
    Matrix (Fin 23) (Fin 23) F := (h.1 : F) • actMatrix4 F h.2 - 1

lemma fixedMatrix_mulVec (h : Fˣ × G4Paper) (v : N4 F) :
    fixedMatrix F h *ᵥ n4ToVec v =
      (h.1 : F) • n4ToVec (actN4 h.2 v) - n4ToVec v := by
  rw [fixedMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, actMatrix4_mulVec,
    Matrix.one_mulVec]

end

end Zpd.FZPDM2.OrbitDeg4M9
