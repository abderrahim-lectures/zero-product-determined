import Research.Zpd.MunnReduction

open Research.Zpd

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Munn

universe u v

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-! ### Linear maps associated with rows, columns and entries -/

/-- Entry extraction `X ↦ X i j` as an `F`-linear map. -/
def entryLM (i j : Fin n) : Matrix (Fin n) (Fin n) B →ₗ[F] B where
  toFun X := X i j
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- Row extraction `X ↦ (X i j)_j` as an `F`-linear map. -/
def rowOf (i : Fin n) : Matrix (Fin n) (Fin n) B →ₗ[F] V B n where
  toFun X := fun j => X i j
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- Column extraction `Y ↦ (Y k l)_k` as an `F`-linear map. -/
def colOf (l : Fin n) : Matrix (Fin n) (Fin n) B →ₗ[F] V B n where
  toFun Y := fun k => Y k l
  map_add' X Y := rfl
  map_smul' c X := rfl

lemma rowMat_add (i : Fin n) (x₁ x₂ : V B n) :
    rowMat i (x₁ + x₂) = rowMat i x₁ + rowMat i x₂ := by
  ext a b
  simp only [rowMat_apply, Matrix.add_apply, Pi.add_apply]
  by_cases h : a = i
  · simp_rw [ite_eq_left h]
  · simp_rw [ite_eq_right h, add_zero]

lemma rowMat_smul (i : Fin n) (c : F) (x : V B n) :
    rowMat i (c • x) = c • rowMat i x := by
  ext a b
  simp only [rowMat_apply, Matrix.smul_apply, Pi.smul_apply]
  by_cases h : a = i
  · simp_rw [ite_eq_left h]
  · simp_rw [ite_eq_right h, smul_zero]

lemma colMat_add (l : Fin n) (y₁ y₂ : V B n) :
    colMat l (y₁ + y₂) = colMat l y₁ + colMat l y₂ := by
  ext a b
  simp only [colMat_apply, Matrix.add_apply, Pi.add_apply]
  by_cases h : b = l
  · simp_rw [ite_eq_left h]
  · simp_rw [ite_eq_right h, add_zero]

lemma colMat_smul (l : Fin n) (c : F) (y : V B n) :
    colMat l (c • y) = c • colMat l y := by
  ext a b
  simp only [colMat_apply, Matrix.smul_apply, Pi.smul_apply]
  by_cases h : b = l
  · simp_rw [ite_eq_left h]
  · simp_rw [ite_eq_right h, smul_zero]

/-- `x ↦ rowMat i x` as an `F`-linear map. -/
def rowMatLin (i : Fin n) : V B n →ₗ[F] Matrix (Fin n) (Fin n) B where
  toFun := rowMat i
  map_add' := rowMat_add i
  map_smul' := rowMat_smul i

/-- `y ↦ colMat l y` as an `F`-linear map. -/
def colMatLin (l : Fin n) : V B n →ₗ[F] Matrix (Fin n) (Fin n) B where
  toFun := colMat l
  map_add' := colMat_add l
  map_smul' := colMat_smul l

/-- `b ↦` the matrix whose only possibly nonzero entry is `b` in position `(i,l)`. -/
def cellMat (i l : Fin n) (b : B) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun a b' => if a = i ∧ b' = l then b else 0

lemma cellMat_add (i l : Fin n) (b₁ b₂ : B) :
    cellMat i l (b₁ + b₂) = cellMat i l b₁ + cellMat i l b₂ := by
  ext a b
  simp only [cellMat, Matrix.of_apply, Matrix.add_apply]
  by_cases h : a = i ∧ b = l
  · simp_rw [ite_eq_left h]
  · simp_rw [ite_eq_right h, add_zero]

lemma cellMat_smul (i l : Fin n) (c : F) (b : B) :
    cellMat i l (c • b) = c • cellMat i l b := by
  ext a b'
  simp only [cellMat, Matrix.of_apply, Matrix.smul_apply]
  by_cases h : a = i ∧ b' = l
  · simp_rw [ite_eq_left h]
  · simp_rw [ite_eq_right h, smul_zero]

/-- `b ↦ cellMat i l b` as an `F`-linear map. -/
def cellMatLM (i l : Fin n) : B →ₗ[F] Matrix (Fin n) (Fin n) B where
  toFun := cellMat i l
  map_add' := cellMat_add i l
  map_smul' := cellMat_smul i l

/-- The matrix entry of the Munn product is the sandwich value on the row and
column slices. -/
lemma munn_entry_eq_FP (P X Y : Matrix (Fin n) (Fin n) B) (i l : Fin n) :
    munnMul P X Y i l =
      FP (F := F) P (fun j => X i j) (fun k => Y k l) := by
  rw [munnMul_apply, FP_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Bilinear composition: pull back a bilinear form along two linear maps. -/
noncomputable def bilinComp {M A : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup A] [Module F A]
    (β : M →ₗ[F] M →ₗ[F] F) (L R : A →ₗ[F] M) : A →ₗ[F] A →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => β (L x) (R y))
    (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
    (by intro c x y; simp only [map_smul, LinearMap.smul_apply])
    (by intro x y₁ y₂; simp only [map_add])
    (by intro c x y; simp only [map_smul])

@[simp]
lemma bilinComp_apply {M A : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup A] [Module F A]
    (β : M →ₗ[F] M →ₗ[F] F) (L R : A →ₗ[F] M) (x y : A) :
    bilinComp (F := F) β L R x y = β (L x) (R y) := rfl

end Munn
end Zpd
