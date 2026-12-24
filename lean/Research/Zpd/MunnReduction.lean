import Research.Zpd.MunnBase

open Research.Zpd

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Munn

universe u v

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

lemma rowMat_apply (i : Fin n) (x : V B n) (a b : Fin n) :
    rowMat i x a b = if a = i then x b else 0 := rfl

lemma colMat_apply (l : Fin n) (y : V B n) (a b : Fin n) :
    colMat l y a b = if b = l then y a else 0 := rfl

/-- `(rowMat i x * P) a b = if a = i then (rowMul x P) b else 0`. -/
lemma rowMat_mul_apply (i : Fin n) (x : V B n) (P : Matrix (Fin n) (Fin n) B)
    (a b : Fin n) :
    (rowMat i x * P) a b = if a = i then rowMul x P b else 0 := by
  rw [Matrix.mul_apply]
  simp only [rowMat_apply]
  by_cases h : a = i
  · simp only [ite_eq_left h]
    rfl
  · simp_rw [ite_eq_right h, zero_mul]
    simp only [Finset.sum_const_zero]

/-- The sum `∑_d (x P)_d y_d` is the sandwich value `F_P(x,y)`. -/
lemma sum_rowMul_mul (x y : V B n) (P : Matrix (Fin n) (Fin n) B) :
    (∑ d : Fin n, rowMul x P d * y d) = FP (F := F) P x y := by
  rw [FP_apply]
  simp_rw [rowMul, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `(rowMat i x * P * colMat l y) a b` is `F_P(x,y)` at `(i,l)` and zero elsewhere. -/
lemma rowMat_mul_colMat_apply (i l : Fin n) (x y : V B n)
    (P : Matrix (Fin n) (Fin n) B) (a b : Fin n) :
    (rowMat i x * P * colMat l y) a b =
      if a = i ∧ b = l then FP (F := F) P x y else 0 := by
  rw [Matrix.mul_apply]
  simp only [rowMat_mul_apply, colMat_apply]
  by_cases ha : a = i
  · by_cases hb : b = l
    · rw [ite_eq_left (show a = i ∧ b = l from ⟨ha, hb⟩)]
      simp_rw [ite_eq_left ha, ite_eq_left hb]
      exact sum_rowMul_mul x y P
    · rw [ite_eq_right (fun h => hb h.2)]
      simp_rw [ite_eq_left ha, ite_eq_right hb, mul_zero]
      simp only [Finset.sum_const_zero]
  · rw [ite_eq_right (fun h => ha h.1)]
    simp_rw [ite_eq_right ha, zero_mul]
    simp only [Finset.sum_const_zero]

/-- Sum of row-supported matrices recovers the matrix. -/
lemma sum_rowMat_eq (X : Matrix (Fin n) (Fin n) B) :
    (∑ i : Fin n, rowMat i (fun j => X i j)) = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [rowMat_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

/-- Sum of column-supported matrices recovers the matrix. -/
lemma sum_colMat_eq (Y : Matrix (Fin n) (Fin n) B) :
    (∑ l : Fin n, colMat l (fun k => Y k l)) = Y := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [colMat_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

lemma rowMat_mul_colMat_eq_cellMat (i l : Fin n) (x y : V B n)
    (P : Matrix (Fin n) (Fin n) B) :
    rowMat i x * P * colMat l y =
      Matrix.of (fun a b => if a = i ∧ b = l then FP (F := F) P x y else 0) := by
  ext a b
  rw [rowMat_mul_colMat_apply (F := F)]
  rfl

end Munn
end Zpd
