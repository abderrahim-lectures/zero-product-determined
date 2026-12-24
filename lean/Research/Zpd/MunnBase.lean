import Research.Zpd.Foundation

open Research.Zpd

/-!
# Munn algebras: shared definitions

This module introduces the common vocabulary for the formalization of
`papers/zpd-munn-algebras.tex`: the Munn product `X *[P] Y = X P Y` on square
matrices over a unital associative `F`-algebra `B`, the sandwich bilinear map
`F_P` on `V = B^n`, its tensor linearization, the zero-product span and the
balanced tensor span, and the zpd/zpb predicates.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Munn

universe u v

/-- Row-vector space `V = B^n` used for the sandwich map `F_P`. -/
abbrev V (B : Type v) (n : ℕ) := Fin n → B

variable {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B] {n : ℕ}

/-- The Munn product associated with `P : M_n(B)`: `X *[P] Y = X P Y`. -/
def munnMul (P : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B :=
  fun X Y => X * P * Y

@[simp]
lemma munnMul_apply (P X Y : Matrix (Fin n) (Fin n) B) :
    munnMul P X Y = X * P * Y := rfl

/-- The Munn product as a bilinear map `A →ₗ A →ₗ A`. -/
noncomputable def munnBilin (P : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B →ₗ[F] Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B :=
  LinearMap.mk₂ F (munnMul P)
    (by intro X₁ X₂ Y; simp only [munnMul_apply, Matrix.add_mul])
    (by intro c X Y; simp only [munnMul_apply, Matrix.smul_mul])
    (by intro X Y₁ Y₂; simp only [munnMul_apply, Matrix.mul_add])
    (by intro c X Y; simp only [munnMul_apply, Matrix.mul_smul])

@[simp]
lemma munnBilin_apply (P X Y : Matrix (Fin n) (Fin n) B) :
    munnBilin (F := F) P X Y = X * P * Y := rfl

/-- The ambient multiplication map `A ⊗ A → A` of the Munn algebra. -/
noncomputable def munnTensorMul (P : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin n) (Fin n) B ⊗[F] Matrix (Fin n) (Fin n) B →ₗ[F]
      Matrix (Fin n) (Fin n) B :=
  tensorMul (munnBilin (F := F) P)

/-- `M(B,P)` is zero product determined: every bilinear functional vanishing on
pairs with `X *[P] Y = 0` factors through the Munn product. -/
def IsMunnZPD (P : Matrix (Fin n) (Fin n) B) : Prop :=
  IsZPD (munnBilin (F := F) P)

/-- `M(B,P)` is zero-product balanced in the sense of Gardella--Thiel
Definition 2.6. -/
def IsMunnZPB (P : Matrix (Fin n) (Fin n) B) : Prop :=
  ∀ X Y Z : Matrix (Fin n) (Fin n) B,
    (munnBilin (F := F) P X Y) ⊗ₜ[F] Z - X ⊗ₜ[F] (munnBilin (F := F) P Y Z) ∈
      Z2 (munnBilin (F := F) P)

/-- The sandwich bilinear map `F_P(x,y) = Σ_{j,k} x_j p_{jk} y_k` from `B^n × B^n`
to `B`. -/
noncomputable def FP (P : Matrix (Fin n) (Fin n) B) :
    V B n →ₗ[F] V B n →ₗ[F] B :=
  LinearMap.mk₂ F
    (fun x y => ∑ j, ∑ k, x j * P j k * y k)
    (by
      intro x₁ x₂ y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc])
    (by
      intro x y₁ y₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.mul_smul_comm])

@[simp]
lemma FP_apply (P : Matrix (Fin n) (Fin n) B) (x y : V B n) :
    FP (F := F) P x y = ∑ j, ∑ k, x j * P j k * y k := rfl

/-- The linearization `\widetilde F_P : V ⊗_F V → B`. -/
noncomputable def tensorFP (P : Matrix (Fin n) (Fin n) B) :
    (V B n ⊗[F] V B n) →ₗ[F] B :=
  TensorProduct.lift (FP (F := F) P)

@[simp]
lemma tensorFP_tmul (P : Matrix (Fin n) (Fin n) B) (x y : V B n) :
    tensorFP (F := F) P (x ⊗ₜ[F] y) = FP (F := F) P x y := rfl

/-- The zero-product tensor span `Z_2(F_P)`. -/
noncomputable def Z2FP (P : Matrix (Fin n) (Fin n) B) :
    Submodule F (V B n ⊗[F] V B n) :=
  Submodule.span F {t | ∃ x y : V B n, FP (F := F) P x y = 0 ∧ t = x ⊗ₜ[F] y}

lemma tmul_mem_Z2FP {P : Matrix (Fin n) (Fin n) B} {x y : V B n}
    (h : FP (F := F) P x y = 0) : x ⊗ₜ[F] y ∈ Z2FP (F := F) P :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

lemma Z2FP_le_ker_tensorFP (P : Matrix (Fin n) (Fin n) B) :
    Z2FP (F := F) P ≤ LinearMap.ker (tensorFP (F := F) P) := by
  rw [Z2FP, Submodule.span_le]
  rintro t ⟨x, y, h, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, tensorFP_tmul, h]

/-- Row-vector times matrix: `(x * M)_l = Σ_j x_j M_{jl}`. -/
noncomputable def rowMul (x : V B n) (M : Matrix (Fin n) (Fin n) B) : V B n :=
  fun l => ∑ j, x j * M j l

/-- Matrix times column-vector: `(M *ᵥ y)_j = Σ_k M_{jk} y_k`. -/
noncomputable def matVecMul (M : Matrix (Fin n) (Fin n) B) (y : V B n) : V B n :=
  fun j => ∑ k, M j k * y k

/-- The balanced tensor span `T(F_P)` of Theorem `thm:zpb-reduction`. -/
noncomputable def TFP (P : Matrix (Fin n) (Fin n) B) :
    Submodule F (V B n ⊗[F] V B n) :=
  Submodule.span F {t | ∃ (u v : V B n) (Y : Matrix (Fin n) (Fin n) B),
    t = (rowMul (rowMul u P) Y) ⊗ₜ[F] v - u ⊗ₜ[F] (matVecMul (Y * P) v)}

/-- The matrix supported in row `i` with entries given by `x`. -/
def rowMat (i : Fin n) (x : V B n) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun a b => if a = i then x b else 0

/-- The matrix supported in column `l` with entries given by `y`. -/
def colMat (l : Fin n) (y : V B n) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun a b => if b = l then y a else 0

/-- The matrix unit with `1_B` in position `(i,l)`. -/
def matUnit (i l : Fin n) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun a b => if a = i ∧ b = l then 1 else 0

/-- The two-sided ideal of `B` generated by the entries of `P`, viewed as an
`F`-subspace of `B`: the span of `b * P_{jk} * c` for `b,c ∈ B`. -/
noncomputable def IdealOfP (P : Matrix (Fin n) (Fin n) B) : Submodule F B :=
  Submodule.span F
    {z : B | ∃ (b c : B) (j k : Fin n), z = b * P j k * c}

lemma entry_mem_IdealOfP (P : Matrix (Fin n) (Fin n) B) (j k : Fin n) :
    P j k ∈ IdealOfP (F := F) P := by
  apply Submodule.subset_span
  refine ⟨1, 1, j, k, ?_⟩
  rw [one_mul, mul_one]

/-- The reduced defect `δ(B,P) = dim ker 	ilde F_P - dim Z_2(F_P)` in finite
dimension. -/
noncomputable def defect [FiniteDimensional F B] (P : Matrix (Fin n) (Fin n) B) : ℤ :=
  (Module.finrank F (LinearMap.ker (tensorFP (F := F) P)) : ℤ) -
    (Module.finrank F (Z2FP (F := F) P) : ℤ)

end Munn
end Zpd
