import Research.Zpd.MunnAlgebraLemmas

open Research.Zpd

/-!
# Tensor and slice lemmas for Munn algebras

This module collects the matrix-slice identities used in the reduction and
zero-product balancedness theorems for Munn algebras.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Zpd
namespace Munn

universe u v
variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- Reversing four nested finite sums over finite types. -/
lemma sum4_reverse {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → B) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := by rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_comm]
    _ = ∑ c, ∑ b, ∑ d, ∑ a, f a b c d := by rw [Finset.sum_comm]
    _ = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_comm]
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by rw [Finset.sum_comm]

/-- The sandwich value on the tensors defining `T(F_P)` agrees. -/
lemma FP_rowMul_rowMul_eq (P : Matrix (Fin n) (Fin n) B) (u v : V B n)
    (Y : Matrix (Fin n) (Fin n) B) :
    FP (F := F) P (rowMul (rowMul u P) Y) v =
      FP (F := F) P u (matVecMul (Y * P) v) := by
  simp only [FP_apply, rowMul, matVecMul, Matrix.mul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [sum4_reverse (fun a b c d => u d * P d c * Y c a * P a b * v b)]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro x1 _
  apply Finset.sum_congr rfl; intro x2 _
  apply Finset.sum_congr rfl; intro i _
  noncomm_ring

/-- Row slice of a Munn product. -/
lemma rowOf_munnMul (P : Matrix (Fin n) (Fin n) B)
    (X Y : Matrix (Fin n) (Fin n) B) (i : Fin n) :
    rowOf (F := F) (B := B) i (munnMul P X Y) =
      rowMul (rowMul (rowOf (F := F) (B := B) i X) P) Y := by
  funext l
  change munnMul P X Y i l = ∑ k, (∑ j, X i j * P j k) * Y k l
  rw [munnMul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply]

/-- Column slice of a Munn product. -/
lemma colOf_munnMul (P : Matrix (Fin n) (Fin n) B)
    (X Y : Matrix (Fin n) (Fin n) B) (l : Fin n) :
    colOf (F := F) (B := B) l (munnMul P X Y) =
      matVecMul (X * P) (colOf (F := F) (B := B) l Y) := by
  funext k
  change munnMul P X Y k l = ∑ j, (X * P) k j * Y j l
  rw [munnMul_apply, Matrix.mul_apply]

end Munn
end Zpd
