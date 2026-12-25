import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2

/-!
# Explicit witness for the core-not-enough example over `F_2`

This module defines the quartic form `coreD` and an explicit zero-preserving
witness functional on `M_2(F_2)`, proving `core_not_isFZPD4`: the form has
coefficient sum zero and its projected zero tensors span the core space, yet
it is not f-zpd.
-/

open scoped BigOperators
open Matrix
open Zpd.FzpdM2
open Zpd.FZPDM2

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.CoreNotEnoughProto2

local notation "F2" => ZMod 2

/-- `P = det` of the columns `(0,1,2)` of the `3 × 4` matrix with rows the
corner entries of `A,B,C`. -/
def coreP (A B C : M2 F2) : F2 :=
  A 0 0 * B 0 1 * C 1 0 + A 0 0 * B 1 0 * C 0 1 +
    A 0 1 * B 0 0 * C 1 0 + A 0 1 * B 1 0 * C 0 0 +
    A 1 0 * B 0 0 * C 0 1 + A 1 0 * B 0 1 * C 0 0

/-- `T = det` of the columns `(0,1,3)`. -/
def coreT (A B C : M2 F2) : F2 :=
  A 0 0 * B 0 1 * C 1 1 + A 0 0 * B 1 1 * C 0 1 +
    A 0 1 * B 0 0 * C 1 1 + A 0 1 * B 1 1 * C 0 0 +
    A 1 1 * B 0 0 * C 0 1 + A 1 1 * B 0 1 * C 0 0

/-- `V = det` of the columns `(0,2,3)`. -/
def coreV (A B C : M2 F2) : F2 :=
  A 0 0 * B 1 0 * C 1 1 + A 0 0 * B 1 1 * C 1 0 +
    A 1 0 * B 0 0 * C 1 1 + A 1 0 * B 1 1 * C 0 0 +
    A 1 1 * B 0 0 * C 1 0 + A 1 1 * B 1 0 * C 0 0

/-- `W = det` of the columns `(1,2,3)`. -/
def coreW (A B C : M2 F2) : F2 :=
  A 0 1 * B 1 0 * C 1 1 + A 0 1 * B 1 1 * C 1 0 +
    A 1 0 * B 0 1 * C 1 1 + A 1 0 * B 1 1 * C 0 1 +
    A 1 1 * B 0 1 * C 1 0 + A 1 1 * B 1 0 * C 0 1

lemma eval4_core_eq (A B C D : M2 F2) :
    eval4 (coreNotEnoughCoeff F2) ![A, B, C, D] =
      A * B * D * C + A * C * D * B + B * A * D * C +
        B * C * D * A + C * A * D * B + C * B * D * A := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  simp only [coreNotEnoughCoeff, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.zero_apply, zero_mul,
    add_zero, zero_add, Matrix.vecCons]
  norm_num

lemma core_entries (A B C D : M2 F2) :
    (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 0 0 =
        coreP A B C * D 0 0 + coreT A B C * D 1 0 +
          (coreP A B C + coreW A B C) * D 1 1 ∧
    (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 0 1 =
        coreW A B C * D 0 1 + coreT A B C * D 1 1 ∧
    (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 1 0 =
        coreV A B C * D 0 0 + coreP A B C * D 1 0 ∧
    (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 1 1 =
        (coreP A B C + coreW A B C) * D 0 0 + coreV A B C * D 0 1 +
          coreW A B C * D 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval4_core_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      coreP, coreT, coreW]
    ring_nf
    reduce_mod_char!
  · rw [eval4_core_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      coreP, coreT, coreW]
    ring_nf
    reduce_mod_char!
  · rw [eval4_core_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      coreP, coreV]
    ring_nf
    reduce_mod_char!
  · rw [eval4_core_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      coreP, coreV, coreW]
    ring_nf
    reduce_mod_char!

/-- In `ZMod 2`, every element is idempotent. -/
lemma zmod2_sq_eq_self (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

/-- In `ZMod 2`, every element is `0` or `1`. -/
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma hzero_core (A B C D : M2 F2)
    (h : eval4 (coreNotEnoughCoeff F2) ![A, B, C, D] = 0) :
    coreP A B C * (D 0 0 + D 1 0) = 0 := by
  have h00 : (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 0 0 = 0 := by
    simpa using congrFun (congrFun h 0) 0
  have h01 : (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 0 1 = 0 := by
    simpa using congrFun (congrFun h 0) 1
  have h10 : (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 1 0 = 0 := by
    simpa using congrFun (congrFun h 1) 0
  have h11 : (eval4 (coreNotEnoughCoeff F2) ![A, B, C, D]) 1 1 = 0 := by
    simpa using congrFun (congrFun h 1) 1
  rcases core_entries A B C D with ⟨e00, e01, e10, e11⟩
  rw [e00] at h00
  rw [e10] at h10
  rw [e11] at h11
  set p := coreP A B C
  set t := coreT A B C
  set v := coreV A B C
  set w := coreW A B C
  set d0 := D 0 0
  set d1 := D 0 1
  set d2 := D 1 0
  set d3 := D 1 1
  rcases zmod2_eq_zero_or_one p with hp | hp
  · rw [hp]
    simp only [zero_mul]
  · have hp1 : p = 1 := hp
    rw [hp1, one_mul]
    -- from h10: v*d0 + p*d2 =0, hence d2 = v*d0
    have hd20 : v * d0 + d2 = 0 := by
      rw [hp1, one_mul] at h10
      exact h10
    have hd2 : d2 = v * d0 := by
      have := (CharTwo.add_eq_zero (R := F2)).mp hd20
      exact this.symm
    rcases zmod2_eq_zero_or_one v with hv | hv
    · -- v = 0
      have hd2z : d2 = 0 := by
        rw [hd2, hv, zero_mul]
      -- h00: p*d0 + t*d2 + (p+w)*d3 = 0
      have h0 : d0 + (1 + w) * d3 = 0 := by
        rw [hp1, one_mul] at h00
        rw [hd2z] at h00
        simpa using h00
      have h3 : (1 + w) * d0 + w * d3 = 0 := by
        have h11' := h11
        rw [hp1, hv, zero_mul, add_zero] at h11'
        exact h11'
      have hd0 : d0 = (1 + w) * d3 := by
        have := (CharTwo.add_eq_zero (R := F2)).mp h0
        exact this
      have hcomb : d3 = 0 := by
        rw [hd0] at h3
        have hcoef : (1 + w) * ((1 + w) * d3) + w * d3 =
            ((1 + w) * (1 + w) + w) * d3 := by ring
        rw [hcoef] at h3
        have hone : (1 + w) * (1 + w) + w = 1 := by
          rcases zmod2_eq_zero_or_one w with hw | hw <;> rw [hw] <;> rfl
        rw [hone, one_mul] at h3
        exact h3
      rw [hd2z, hd0, hcomb, mul_zero, add_zero]
    · -- v = 1
      have hv1 : v = 1 := hv
      rw [hd2, hv1, one_mul]
      have : d0 + d0 = 0 := by
        simp only [CharTwo.add_self_eq_zero]
      exact this

/-- The coefficient sum of the displayed form vanishes: its six nonzero
coefficients cancel in pairs over `F₂`. -/
lemma sum4_core : sum4 (coreNotEnoughCoeff F2) = 0 := by
  rw [sum4, Zpd.M2Deg4.sum_fin24]
  norm_num [coreNotEnoughCoeff]
  reduce_mod_char!

/-- The matrix-entry functional `X ↦ X i j`. -/
noncomputable def entryLM (i j : Fin 2) : M2 F2 →ₗ[F2] F2 where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The fourth-slot functional `D ↦ D00 + D10` used by the witness. -/
noncomputable def coreD : M2 F2 →ₗ[F2] F2 := entryLM 0 0 + entryLM 1 0

/-- Application of an entry functional reduces to the selected matrix entry. -/
@[simp] lemma entryLM_apply (i j : Fin 2) (X : M2 F2) :
    entryLM i j X = X i j := rfl

/-- Application of the fourth-slot functional is `D00 + D10`. -/
@[simp] lemma coreD_apply (X : M2 F2) : coreD X = X 0 0 + X 1 0 := by
  simp only [coreD, LinearMap.add_apply, entryLM_apply]

/-- The product of four entry functionals, one in each slot. -/
noncomputable def quadForm (a b c d : M2 F2 →ₗ[F2] F2) : WGen F2 4 :=
  (MultilinearMap.mkPiAlgebra F2 (Fin 4) F2).compLinearMap ![a, b, c, d]

/-- The explicit zero-preserving witness, written as six coordinate-product
forms.  Multilinearity is inherited from `MultilinearMap.mkPiAlgebra`. -/
noncomputable def coreWitness : WGen F2 4 :=
  quadForm (entryLM 0 0) (entryLM 0 1) (entryLM 1 0) coreD +
  quadForm (entryLM 0 0) (entryLM 1 0) (entryLM 0 1) coreD +
  quadForm (entryLM 0 1) (entryLM 0 0) (entryLM 1 0) coreD +
  quadForm (entryLM 0 1) (entryLM 1 0) (entryLM 0 0) coreD +
  quadForm (entryLM 1 0) (entryLM 0 0) (entryLM 0 1) coreD +
  quadForm (entryLM 1 0) (entryLM 0 1) (entryLM 0 0) coreD

/-- Evaluation of `coreWitness` is the permanent of the first three columns of
`(A,B,C)` multiplied by `D00+D10`. -/
lemma coreWitness_apply (x : Fin 4 → M2 F2) :
    coreWitness x = coreP (x 0) (x 1) (x 2) * (x 3 0 0 + x 3 1 0) := by
  simp only [coreWitness, coreP, quadForm, coreD_apply, entryLM_apply,
    MultilinearMap.add_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_four, LinearMap.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- The witness vanishes on every zero of `coreNotEnoughCoeff`. -/
lemma coreWitness_zero (x : Fin 4 → M2 F2)
    (h : eval4 (coreNotEnoughCoeff F2) x = 0) : coreWitness x = 0 := by
  rw [coreWitness_apply]
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx] at h
  exact hzero_core (x 0) (x 1) (x 2) (x 3) h

/-- The witness does not factor through the form.  Two explicit tuples have
the same nonzero value under the form, but witness values `1` and `0`. -/
theorem core_not_isFZPD4 : ¬ IsFZPD4 (coreNotEnoughCoeff F2) := by
  intro hf
  obtain ⟨τ, hτ⟩ := hf coreWitness coreWitness_zero
  let e00 : M2 F2 := !![1, 0; 0, 0]
  let e01 : M2 F2 := !![0, 1; 0, 0]
  let e10 : M2 F2 := !![0, 0; 1, 0]
  let e11 : M2 F2 := !![0, 0; 0, 1]
  let x : Fin 4 → M2 F2 := ![e10, e01, 1, e00]
  let y : Fin 4 → M2 F2 := ![e10, e01, e00, e01 + e11]
  have hfx : eval4 (coreNotEnoughCoeff F2) x = e00 := by
    dsimp only [x]
    change eval4 (coreNotEnoughCoeff F2) ![e10, e01, 1, e00] = e00
    rw [eval4_core_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [e00, e01, e10, e11, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl
  have hfy : eval4 (coreNotEnoughCoeff F2) y = e00 := by
    dsimp only [y]
    change eval4 (coreNotEnoughCoeff F2) ![e10, e01, e00, e01 + e11] = e00
    rw [eval4_core_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [e00, e01, e10, e11, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl
  have hwx : coreWitness x = 1 := by
    norm_num [coreWitness_apply, x, coreP, e00, e01, e10, e11] <;> rfl
  have hwy : coreWitness y = 0 := by
    norm_num [coreWitness_apply, y, coreP, e00, e01, e10, e11] <;> rfl
  have hx := hτ x
  have hy := hτ y
  rw [hwx, hfx] at hx
  rw [hwy, hfy] at hy
  exact one_ne_zero (hx.trans hy.symm)

end Zpd.FzpdM2.CoreNotEnoughProto2
