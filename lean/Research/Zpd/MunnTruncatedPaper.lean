import Research.Zpd.MunnTruncated
import Research.Zpd.MunnZpb
import Research.Zpd.MunnBStructural
import Research.Zpd.MunnDecomp

open Research.Zpd

/-!
# Paper wrapper support for truncated polynomial coefficient algebras

This file connects the reduced diagonal-form results of
`Research.Zpd.MunnTruncated` to the Munn algebra `M(R_k, P)` for an
arbitrary matrix `P` over `R_k = F[t]/(t^k)`, using left-right
equivalence and Smith normal form.
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace Zpd
namespace MunnTruncatedPaper

variable {F : Type*} [Field F]
variable {B : Type*} [Ring B] [Algebra F B]
variable {n : ℕ}

/-! ## Row and column vector maps attached to matrices -/

/-- Row-vector multiplication by a matrix, as an `F`-linear map. -/
noncomputable def rowMulLin (M : Matrix (Fin n) (Fin n) B) :
    Munn.V B n →ₗ[F] Munn.V B n where
  toFun x := Munn.rowMul x M
  map_add' x y := by
    funext l
    simp only [Munn.rowMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext l
    simp only [Munn.rowMul, Pi.smul_apply, RingHom.id_apply, Algebra.smul_mul_assoc,
      Finset.smul_sum]

/-- Column-vector multiplication by a matrix, as an `F`-linear map. -/
noncomputable def matVecMulLin (M : Matrix (Fin n) (Fin n) B) :
    Munn.V B n →ₗ[F] Munn.V B n where
  toFun y := Munn.matVecMul M y
  map_add' x y := by
    funext l
    simp only [Munn.matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    funext l
    simp only [Munn.matVecMul, Pi.smul_apply, RingHom.id_apply, Algebra.mul_smul_comm,
      Finset.smul_sum]

lemma rowMulLin_apply (M : Matrix (Fin n) (Fin n) B) (x : Munn.V B n) :
    rowMulLin (F := F) M x = Munn.rowMul x M := rfl

lemma matVecMulLin_apply (M : Matrix (Fin n) (Fin n) B) (y : Munn.V B n) :
    matVecMulLin (F := F) M y = Munn.matVecMul M y := rfl

lemma rowMulLin_mul (M N : Matrix (Fin n) (Fin n) B) (x : Munn.V B n) :
    rowMulLin (F := F) N (rowMulLin (F := F) M x) =
      rowMulLin (F := F) (M * N) x := by
  change (x ᵥ* M) ᵥ* N = x ᵥ* (M * N)
  exact Matrix.vecMul_vecMul x M N

lemma matVecMulLin_mul (M N : Matrix (Fin n) (Fin n) B) (y : Munn.V B n) :
    matVecMulLin (F := F) M (matVecMulLin (F := F) N y) =
      matVecMulLin (F := F) (M * N) y := by
  change M *ᵥ (N *ᵥ y) = (M * N) *ᵥ y
  exact Matrix.mulVec_mulVec y M N

lemma rowMulLin_one (x : Munn.V B n) :
    rowMulLin (F := F) (1 : Matrix (Fin n) (Fin n) B) x = x := by
  change x ᵥ* (1 : Matrix (Fin n) (Fin n) B) = x
  exact Matrix.vecMul_one x

lemma matVecMulLin_one (y : Munn.V B n) :
    matVecMulLin (F := F) (1 : Matrix (Fin n) (Fin n) B) y = y := by
  change (1 : Matrix (Fin n) (Fin n) B) *ᵥ y = y
  exact Matrix.one_mulVec y

/-- Row multiplication by an invertible matrix is an `F`-linear equivalence of `V`. -/
noncomputable def rowMulEquiv (U : GL (Fin n) B) :
    Munn.V B n ≃ₗ[F] Munn.V B n where
  toLinearMap := rowMulLin (F := F) (U : Matrix (Fin n) (Fin n) B)
  invFun := rowMulLin (F := F) ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)
  left_inv x := by
    change rowMulLin (F := F) ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)
      (rowMulLin (F := F) (U : Matrix (Fin n) (Fin n) B) x) = x
    rw [rowMulLin_mul]
    have h : (U : Matrix (Fin n) (Fin n) B) *
        ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = 1 := Units.mul_inv U
    rw [h, rowMulLin_one]
  right_inv x := by
    change rowMulLin (F := F) (U : Matrix (Fin n) (Fin n) B)
      (rowMulLin (F := F) ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) x) = x
    rw [rowMulLin_mul]
    have h : ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
        (U : Matrix (Fin n) (Fin n) B) = 1 := Units.inv_mul U
    rw [h, rowMulLin_one]

/-- Column multiplication by an invertible matrix is an `F`-linear equivalence of `V`. -/
noncomputable def matVecEquiv (V : GL (Fin n) B) :
    Munn.V B n ≃ₗ[F] Munn.V B n where
  toLinearMap := matVecMulLin (F := F) (V : Matrix (Fin n) (Fin n) B)
  invFun := matVecMulLin (F := F) ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)
  left_inv y := by
    change matVecMulLin (F := F) ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)
      (matVecMulLin (F := F) (V : Matrix (Fin n) (Fin n) B) y) = y
    rw [matVecMulLin_mul]
    have h : ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
        (V : Matrix (Fin n) (Fin n) B) = 1 := Units.inv_mul V
    rw [h, matVecMulLin_one]
  right_inv y := by
    change matVecMulLin (F := F) (V : Matrix (Fin n) (Fin n) B)
      (matVecMulLin (F := F) ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) y) = y
    rw [matVecMulLin_mul]
    have h : (V : Matrix (Fin n) (Fin n) B) *
        ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = 1 := Units.mul_inv V
    rw [h, matVecMulLin_one]


/-! ## Sandwich map under left-right equivalence -/

/-- Associativity of row-vector multiplication. -/
lemma rowMul_mul (x : Munn.V B n) (M N : Matrix (Fin n) (Fin n) B) :
    Munn.rowMul (Munn.rowMul x M) N = Munn.rowMul x (M * N) := by
  change Matrix.vecMul (Matrix.vecMul x M) N = Matrix.vecMul x (M * N)
  exact Matrix.vecMul_vecMul x M N

/-- Associativity of matrix-column-vector multiplication. -/
lemma matVecMul_mul (M N : Matrix (Fin n) (Fin n) B) (y : Munn.V B n) :
    Munn.matVecMul M (Munn.matVecMul N y) = Munn.matVecMul (M * N) y := by
  change Matrix.mulVec M (Matrix.mulVec N y) = Matrix.mulVec (M * N) y
  exact Matrix.mulVec_mulVec y M N

/-- Row-vector multiplication by the identity matrix. -/
lemma rowMul_one (x : Munn.V B n) :
    Munn.rowMul x (1 : Matrix (Fin n) (Fin n) B) = x := by
  change Matrix.vecMul x (1 : Matrix (Fin n) (Fin n) B) = x
  exact Matrix.vecMul_one x

/-- Matrix-column-vector multiplication by the identity matrix. -/
lemma matVecMul_one (y : Munn.V B n) :
    Munn.matVecMul (1 : Matrix (Fin n) (Fin n) B) y = y := by
  change Matrix.mulVec (1 : Matrix (Fin n) (Fin n) B) y = y
  exact Matrix.one_mulVec y

/-- The sandwich bilinear form transforms under left-right multiplication:
`F_{U P V}(x,y) = F_P(x U, V y)`. -/
lemma FP_lr (U V : Matrix (Fin n) (Fin n) B) (P : Matrix (Fin n) (Fin n) B)
    (x y : Munn.V B n) :
    Munn.FP (F := F) (U * P * V) x y =
      Munn.FP (F := F) P (rowMulLin (F := F) U x)
        (matVecMulLin (F := F) V y) := by
  rw [← Munn.sum_rowMul_mul (F := F) x y (U * P * V)]
  rw [← Munn.sum_rowMul_mul (F := F) (rowMulLin (F := F) U x)
    (matVecMulLin (F := F) V y) P]
  have hrow : ∀ l : Fin n, Munn.rowMul x (U * P * V) l =
      Munn.rowMul (Munn.rowMul (Munn.rowMul x U) P) V l := by
    intro l
    rw [← rowMul_mul x (U * P) V, ← rowMul_mul x U P]
  simp_rw [hrow]
  simp only [rowMulLin_apply, matVecMulLin_apply, Munn.rowMul, Munn.matVecMul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [mul_assoc]

/-- Row multiplication by an invertible matrix, evaluated. -/
@[simp] lemma rowMulEquiv_apply (U : GL (Fin n) B) (x : Munn.V B n) :
    rowMulEquiv (F := F) U x =
      Munn.rowMul x (U : Matrix (Fin n) (Fin n) B) := rfl

/-- Column multiplication by an invertible matrix, evaluated. -/
@[simp] lemma matVecEquiv_apply (V : GL (Fin n) B) (y : Munn.V B n) :
    matVecEquiv (F := F) V y =
      Munn.matVecMul (V : Matrix (Fin n) (Fin n) B) y := rfl

/-- Inverse of row multiplication by `U` is row multiplication by `U⁻¹`. -/
@[simp] lemma rowMulEquiv_symm_apply (U : GL (Fin n) B) (x : Munn.V B n) :
    (rowMulEquiv (F := F) U).symm x =
      Munn.rowMul x ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) := rfl

/-- Inverse of column multiplication by `V` is column multiplication by `V⁻¹`. -/
@[simp] lemma matVecEquiv_symm_apply (V : GL (Fin n) B) (y : Munn.V B n) :
    (matVecEquiv (F := F) V).symm y =
      Munn.matVecMul ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) y := rfl

lemma rowMulEquiv_roundtrip (U : GL (Fin n) B) (x : Munn.V B n) :
    Munn.rowMul ((rowMulEquiv (F := F) U).symm x)
      (U : Matrix (Fin n) (Fin n) B) = x := by
  rw [rowMulEquiv_symm_apply]
  rw [rowMul_mul]
  have h : ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
      (U : Matrix (Fin n) (Fin n) B) = 1 := Units.inv_mul U
  rw [h, rowMul_one]

lemma matVecEquiv_roundtrip (V : GL (Fin n) B) (y : Munn.V B n) :
    Munn.matVecMul (V : Matrix (Fin n) (Fin n) B)
      ((matVecEquiv (F := F) V).symm y) = y := by
  rw [matVecEquiv_symm_apply]
  rw [matVecMul_mul]
  have h : (V : Matrix (Fin n) (Fin n) B) *
      ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = 1 := Units.mul_inv V
  rw [h, matVecMul_one]

/-- The tensor-product equivalence `row ⊗ col` attached to `(U,V)`. -/
noncomputable def tensorLR (U V : GL (Fin n) B) :
    (Munn.V B n ⊗[F] Munn.V B n) ≃ₗ[F] (Munn.V B n ⊗[F] Munn.V B n) :=
  TensorProduct.congr (rowMulEquiv (F := F) U) (matVecEquiv (F := F) V)

@[simp] lemma tensorLR_tmul (U V : GL (Fin n) B) (x y : Munn.V B n) :
    tensorLR (F := F) U V (x ⊗ₜ[F] y) =
      rowMulEquiv (F := F) U x ⊗ₜ[F] matVecEquiv (F := F) V y := rfl

/-- Compatibility of the linearized sandwich map with left-right equivalence. -/
lemma tensorFP_tensorLR (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B)
    (T : Munn.V B n ⊗[F] Munn.V B n) :
    Munn.tensorFP (F := F) P (tensorLR (F := F) U V T) =
      Munn.tensorFP (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P *
          (V : Matrix (Fin n) (Fin n) B))) T := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      simp only [tensorLR_tmul, rowMulEquiv_apply, matVecEquiv_apply,
        Munn.tensorFP_tmul]
      exact (FP_lr (F := F) (U : Matrix (Fin n) (Fin n) B)
        (V : Matrix (Fin n) (Fin n) B) P x y).symm
  | add s u hs hu =>
      rw [map_add (tensorLR (F := F) U V), map_add (Munn.tensorFP (F := F) P),
        map_add (Munn.tensorFP (F := F)
          (((U : Matrix (Fin n) (Fin n) B) * P *
            (V : Matrix (Fin n) (Fin n) B)))), hs, hu]

/-- The kernel of `tensorFP` is carried to the kernel of `tensorFP` by
left-right equivalence. -/
lemma map_ker_tensorFP_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map (tensorLR (F := F) U V).toLinearMap
      (LinearMap.ker (Munn.tensorFP (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P *
          (V : Matrix (Fin n) (Fin n) B))))) =
      LinearMap.ker (Munn.tensorFP (F := F) P) := by
  apply le_antisymm
  · rintro T ⟨S, hS, rfl⟩
    change Munn.tensorFP (F := F)
      ((U : Matrix (Fin n) (Fin n) B) * P *
        (V : Matrix (Fin n) (Fin n) B)) S = 0 at hS
    change Munn.tensorFP (F := F) P (tensorLR (F := F) U V S) = 0
    rw [tensorFP_tensorLR]
    exact hS
  · intro T hT
    refine ⟨(tensorLR (F := F) U V).symm T, ?_, ?_⟩
    · change Munn.tensorFP (F := F) P T = 0 at hT
      change Munn.tensorFP (F := F)
        ((U : Matrix (Fin n) (Fin n) B) * P *
          (V : Matrix (Fin n) (Fin n) B))
        ((tensorLR (F := F) U V).symm T) = 0
      rw [← tensorFP_tensorLR (F := F) U V P ((tensorLR (F := F) U V).symm T)]
      simpa only [LinearEquiv.apply_symm_apply] using hT
    · exact LinearEquiv.apply_symm_apply (tensorLR (F := F) U V) T

/-- `Z₂(F_P)` is carried to `Z₂(F_P)` by left-right equivalence. -/
lemma map_Z2FP_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map (tensorLR (F := F) U V).toLinearMap
      (Munn.Z2FP (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P *
          (V : Matrix (Fin n) (Fin n) B)))) =
      Munn.Z2FP (F := F) P := by
  apply le_antisymm
  · rw [Munn.Z2FP, Submodule.map_span, Submodule.span_le]
    rintro T ⟨S, ⟨x, y, hxy, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨rowMulEquiv (F := F) U x, matVecEquiv (F := F) V y, ?_, rfl⟩
    have h := FP_lr (F := F) (U : Matrix (Fin n) (Fin n) B)
      (V : Matrix (Fin n) (Fin n) B) P x y
    rw [hxy] at h
    exact h.symm
  · rw [Munn.Z2FP, Submodule.span_le]
    rintro T ⟨x, y, hxy, rfl⟩
    have hsymm : (tensorLR (F := F) U V).symm (x ⊗ₜ[F] y) =
        (rowMulEquiv (F := F) U).symm x ⊗ₜ[F]
          (matVecEquiv (F := F) V).symm y := rfl
    have hpre : (tensorLR (F := F) U V).symm (x ⊗ₜ[F] y) ∈
        Munn.Z2FP (F := F)
          (((U : Matrix (Fin n) (Fin n) B) * P *
            (V : Matrix (Fin n) (Fin n) B))) := by
      rw [Munn.Z2FP]
      apply Submodule.subset_span
      refine ⟨(rowMulEquiv (F := F) U).symm x,
        (matVecEquiv (F := F) V).symm y, ?_, hsymm⟩
      have h := FP_lr (F := F) (U : Matrix (Fin n) (Fin n) B)
        (V : Matrix (Fin n) (Fin n) B) P
        ((rowMulEquiv (F := F) U).symm x) ((matVecEquiv (F := F) V).symm y)
      rw [rowMulLin_apply, rowMulEquiv_roundtrip,
        matVecMulLin_apply, matVecEquiv_roundtrip, hxy] at h
      exact h
    exact ⟨(tensorLR (F := F) U V).symm (x ⊗ₜ[F] y), hpre,
      LinearEquiv.apply_symm_apply (tensorLR (F := F) U V) (x ⊗ₜ[F] y)⟩

lemma finrank_submodule_map_equiv {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (e : M ≃ₗ[F] N) (S : Submodule F M) :
    Module.finrank F ↥(Submodule.map e.toLinearMap S) =
      Module.finrank F ↥S :=
  (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq.symm

lemma finrank_ker_tensorFP_lr (U V : GL (Fin n) B)
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P *
        (V : Matrix (Fin n) (Fin n) B))))) =
      Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) := by
  rw [← map_ker_tensorFP_lr (F := F) U V P]
  exact (finrank_submodule_map_equiv (F := F) (tensorLR (F := F) U V)
    (LinearMap.ker (Munn.tensorFP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P *
        (V : Matrix (Fin n) (Fin n) B)))))).symm

lemma finrank_Z2FP_lr (U V : GL (Fin n) B)
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F (Munn.Z2FP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P *
        (V : Matrix (Fin n) (Fin n) B)))) =
      Module.finrank F (Munn.Z2FP (F := F) P) := by
  rw [← map_Z2FP_lr (F := F) U V P]
  exact (finrank_submodule_map_equiv (F := F) (tensorLR (F := F) U V)
    (Munn.Z2FP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P *
        (V : Matrix (Fin n) (Fin n) B))))).symm

/-- Invertibility of left-right multiplication: if `U P V = 0` then `P = 0`. -/
lemma eq_zero_of_lr_eq_zero {U V : GL (Fin n) B} {P : Matrix (Fin n) (Fin n) B}
    (h : (U : Matrix (Fin n) (Fin n) B) * P *
      (V : Matrix (Fin n) (Fin n) B) = 0) : P = 0 := by
  have hU : ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
      (U : Matrix (Fin n) (Fin n) B) = 1 := Units.inv_mul U
  have hV : (V : Matrix (Fin n) (Fin n) B) *
      ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = 1 := Units.mul_inv V
  calc P = (1 : Matrix (Fin n) (Fin n) B) * P * 1 := by
        rw [Matrix.one_mul, Matrix.mul_one]
    _ = (((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
          (U : Matrix (Fin n) (Fin n) B)) * P *
          ((V : Matrix (Fin n) (Fin n) B) *
            ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)) := by rw [hU, hV]
    _ = ((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
          ((U : Matrix (Fin n) (Fin n) B) * P *
            (V : Matrix (Fin n) (Fin n) B)) *
          ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h]; simp only [Matrix.mul_zero, Matrix.zero_mul]

/-! ## The diagonal matrix over `R_k` -/

/-- The diagonal matrix `diag(t^{a_i})` over `R_k`. -/
noncomputable def diagMat (k n : ℕ) (a : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k) :=
  Matrix.diagonal (fun i => MunnTruncated.t (F := F) k ^ a i)

lemma diagMat_apply {k n : ℕ} (a : Fin n → ℕ) (i j : Fin n) :
    diagMat (F := F) k n a i j =
      if i = j then MunnTruncated.t (F := F) k ^ a i else 0 := by
  rw [diagMat, Matrix.diagonal_apply]

/-- The sandwich map of `diag(t^{a_i})` is the diagonal form `diagForm`. -/
lemma FP_diagMat {k n : ℕ} (a : Fin n → ℕ) :
    Munn.FP (F := F) (diagMat (F := F) k n a) =
      MunnTruncated.diagForm (F := F) k n a := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [Munn.FP_apply, MunnTruncated.diagForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [diagMat_apply, ite_eq_left rfl]
  · intro j _ hji
    rw [diagMat_apply, ite_eq_right (fun h : i = j => hji h.symm), mul_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma Z2FP_diagMat {k n : ℕ} (a : Fin n → ℕ) :
    Munn.Z2FP (F := F) (diagMat (F := F) k n a) =
      MunnTruncated.Z2Form k n (MunnTruncated.diagForm (F := F) k n a) := by
  rw [Munn.Z2FP, MunnTruncated.Z2Form, FP_diagMat]

lemma tensorFP_diagMat {k n : ℕ} (a : Fin n → ℕ) :
    Munn.tensorFP (F := F) (diagMat (F := F) k n a) =
      MunnTruncated.tensorLiftR k n (MunnTruncated.diagForm (F := F) k n a) := by
  rw [Munn.tensorFP, MunnTruncated.tensorLiftR, FP_diagMat]

/-- If all exponents equal `k`, the diagonal matrix is zero. -/
lemma diagMat_eq_zero_of_all_eq_k {k n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, a i = k) : diagMat (F := F) k n a = 0 := by
  ext i j
  rw [diagMat_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ha i]
    exact MunnTruncated.t_pow_eq_zero (F := F) k k le_rfl
  · rw [ite_eq_right hij]
    rfl

/-- If the first exponent is `k` and `a` is sorted with `a_i ≤ k`, all exponents equal `k`. -/
lemma diagMat_eq_zero_of_a0_eq_k {k n : ℕ} [NeZero n] {a : Fin n → ℕ}
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (h0 : a 0 = k) : diagMat (F := F) k n a = 0 := by
  apply diagMat_eq_zero_of_all_eq_k
  intro i
  have h0i : a 0 ≤ a i := hmono 0 i (by change (0 : ℕ) ≤ i.val; exact Nat.zero_le _)
  exact le_antisymm (hle i) (by rw [← h0]; exact h0i)

/-! ## The zero sandwich matrix -/

lemma FP_zero :
    Munn.FP (F := F) (0 : Matrix (Fin n) (Fin n) B) = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [Munn.FP_apply]
  simp only [LinearMap.zero_apply, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]

lemma tensorFP_zero :
    Munn.tensorFP (F := F) (0 : Matrix (Fin n) (Fin n) B) = 0 := by
  apply LinearMap.ext
  intro T
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      rw [Munn.tensorFP_tmul, FP_zero]
      simp only [LinearMap.zero_apply]
  | add s u hs hu => rw [map_add, map_add, hs, hu]

lemma ker_tensorFP_zero :
    LinearMap.ker (Munn.tensorFP (F := F) (0 : Matrix (Fin n) (Fin n) B)) = ⊤ := by
  apply le_antisymm le_top
  intro T _
  rw [LinearMap.mem_ker, tensorFP_zero]
  exact LinearMap.zero_apply T

lemma Z2FP_zero :
    Munn.Z2FP (F := F) (0 : Matrix (Fin n) (Fin n) B) = ⊤ := by
  apply le_antisymm le_top
  intro T hT
  clear hT
  induction T using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul x y =>
      apply Submodule.subset_span
      refine ⟨x, y, ?_, rfl⟩
      rw [FP_zero]
      simp only [LinearMap.zero_apply]
  | add s u hs hu => exact Submodule.add_mem _ hs hu

lemma isMunnZPD_zero (hn : 0 < n) :
    Munn.IsMunnZPD (F := F) (B := B) (n := n)
      (0 : Matrix (Fin n) (Fin n) B) := by
  rw [Munn.thm_reduction (F := F) (B := B) (n := n) hn]
  rw [ker_tensorFP_zero, Z2FP_zero]

lemma isMunnZPB_zero (hn : 0 < n) :
    Munn.IsMunnZPB (F := F) (B := B) (n := n)
      (0 : Matrix (Fin n) (Fin n) B) :=
  Munn.isMunnZPB_of_isMunnZPD (F := F) (B := B) (n := n) 0
    (isMunnZPD_zero (F := F) (B := B) (n := n) hn)

lemma zero_defect_eq_zero :
    Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F)
      (0 : Matrix (Fin n) (Fin n) B))) -
      Module.finrank F (Munn.Z2FP (F := F)
        (0 : Matrix (Fin n) (Fin n) B)) = 0 := by
  rw [ker_tensorFP_zero, Z2FP_zero, Nat.sub_self]

/-! ## Transfer from diagonal matrices to arbitrary `P` -/

/-- Dimension of `ker tensorFP` for `diag(t^{a_i})`. -/
lemma finrank_ker_tensorFP_diagMat {k n : ℕ} [NeZero n]
    {a : Fin n → ℕ} (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ k) (ha0 : a 0 < k) :
    Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F)
      (diagMat (F := F) k n a))) =
      (n * k) * (n * k) - MunnTruncated.c a k := by
  rw [tensorFP_diagMat]
  exact MunnTruncated.finrank_ker_tensorLift_diagForm (F := F) (k := k) (n := n) (a := a) hmono hle ha0

/-- Dimension of `Z₂(F_P)` for `diag(t^{a_i})`. -/
lemma finrank_Z2FP_diagMat {k n : ℕ} [NeZero n]
    {a : Fin n → ℕ} (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ k) (ha0 : a 0 < k) :
    Module.finrank F (Munn.Z2FP (F := F) (diagMat (F := F) k n a)) =
      (n * k) * (n * k) -
        (MunnTruncated.c a k + Nat.choose (MunnTruncated.d a k) 2) := by
  rw [Z2FP_diagMat]
  exact MunnTruncated.finrank_Z2Form_diagForm (F := F) (k := k) (n := n) (a := a) hmono hle ha0

/-- `M(R_k, diag(t^{a_i}))` is zpd iff `ker F̃_P = Z₂(F_P)`. -/
lemma isMunnZPD_diagMat_iff {k n : ℕ} [NeZero n]
    (a : Fin n → ℕ) :
    Munn.IsMunnZPD (F := F) (B := MunnTruncated.Rk F k) (n := n)
      (diagMat (F := F) k n a) ↔
      LinearMap.ker (MunnTruncated.tensorLiftR k n
        (MunnTruncated.diagForm (F := F) k n a)) =
      MunnTruncated.Z2Form k n (MunnTruncated.diagForm (F := F) k n a) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Munn.thm_reduction (F := F) (B := MunnTruncated.Rk F k) (n := n) hn]
  rw [tensorFP_diagMat, Z2FP_diagMat]


/-! ## The space `W` for arbitrary `P` and pullback along left-right equivalence -/

/-- The space `W = {ψ : ψ vanishes on zero pairs of F_P}`. -/
def WForm (k n : ℕ) (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) :
    Submodule F (MunnTruncated.V F k n →ₗ[F]
      MunnTruncated.V F k n →ₗ[F] F) where
  carrier := {ψ | ∀ x y : MunnTruncated.V F k n,
    Munn.FP (F := F) P x y = 0 → ψ x y = 0}
  add_mem' := by
    intro ψ₁ ψ₂ h₁ h₂ x y hxy
    simp only [LinearMap.add_apply, h₁ x y hxy, h₂ x y hxy, add_zero]
  zero_mem' := by
    intro x y _
    simp only [LinearMap.zero_apply]
  smul_mem' := by
    intro c ψ hψ x y hxy
    simp only [LinearMap.smul_apply, smul_eq_mul, hψ x y hxy, mul_zero]

@[simp] lemma mem_WForm_iff {k n : ℕ}
    {P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)}
    {ψ : MunnTruncated.V F k n →ₗ[F] MunnTruncated.V F k n →ₗ[F] F} :
    ψ ∈ WForm (F := F) k n P ↔
      ∀ x y : MunnTruncated.V F k n,
        Munn.FP (F := F) P x y = 0 → ψ x y = 0 := Iff.rfl

/-- Pullback of a scalar bilinear form along two linear equivalences. -/
noncomputable def pullbackForm {M : Type*} [AddCommGroup M] [Module F M]
    (eU eV : M ≃ₗ[F] M) :
    (M →ₗ[F] M →ₗ[F] F) →ₗ[F] (M →ₗ[F] M →ₗ[F] F) where
  toFun φ := φ.compl₁₂ eU.toLinearMap eV.toLinearMap
  map_add' φ₁ φ₂ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply]
  map_smul' c φ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, RingHom.id_apply,
      smul_eq_mul]

@[simp] lemma pullbackForm_apply {M : Type*} [AddCommGroup M] [Module F M]
    (eU eV : M ≃ₗ[F] M) (φ : M →ₗ[F] M →ₗ[F] F) (x y : M) :
    pullbackForm (F := F) eU eV φ x y = φ (eU x) (eV y) := rfl

/-- Pullback of forms along a pair of equivalences, as a linear equivalence. -/
noncomputable def pullbackEquiv {M : Type*} [AddCommGroup M] [Module F M]
    (eU eV : M ≃ₗ[F] M) :
    (M →ₗ[F] M →ₗ[F] F) ≃ₗ[F] (M →ₗ[F] M →ₗ[F] F) where
  toFun := pullbackForm (F := F) eU eV
  invFun := pullbackForm (F := F) eU.symm eV.symm
  map_add' φ₁ φ₂ := by
    change pullbackForm (F := F) eU eV (φ₁ + φ₂) =
      pullbackForm (F := F) eU eV φ₁ + pullbackForm (F := F) eU eV φ₂
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [pullbackForm_apply, LinearMap.add_apply]
  map_smul' c φ := by
    change pullbackForm (F := F) eU eV (c • φ) =
      c • pullbackForm (F := F) eU eV φ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [pullbackForm_apply, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
  left_inv φ := by
    change pullbackForm (F := F) eU.symm eV.symm
      (pullbackForm (F := F) eU eV φ) = φ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [pullbackForm_apply, LinearEquiv.apply_symm_apply]
  right_inv φ := by
    change pullbackForm (F := F) eU eV
      (pullbackForm (F := F) eU.symm eV.symm φ) = φ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [pullbackForm_apply, LinearEquiv.symm_apply_apply]

/-! ## Compatibility with the diagonal matrix -/

lemma rowMul_diagMat {k n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (u : MunnTruncated.V F k n)
    (Y : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) :
    Munn.rowMul (Munn.rowMul u (diagMat (F := F) k n a)) Y =
      MunnTruncated.rowMulDiag (F := F) k n a u Y := by
  funext l
  change (∑ j : Fin n, (∑ k' : Fin n, u k' * diagMat (F := F) k n a k' j) * Y j l) =
    ∑ j : Fin n, u j * MunnTruncated.t (F := F) k ^ a j * Y j l
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [diagMat_apply, ite_eq_left rfl]
  · intro k' _ hkj
    rw [diagMat_apply, ite_eq_right hkj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma matVecMul_diagMat {k n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (Y : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k))
    (v : MunnTruncated.V F k n) :
    Munn.matVecMul (Y * diagMat (F := F) k n a) v =
      MunnTruncated.diagMulCol (F := F) k n a Y v := by
  funext j
  change (∑ l : Fin n, (∑ k' : Fin n, Y j k' * diagMat (F := F) k n a k' l) * v l) =
    ∑ l : Fin n, Y j l * MunnTruncated.t (F := F) k ^ a l * v l
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rw [Finset.sum_eq_single l]
  · rw [diagMat_apply, ite_eq_left rfl]
  · intro k' _ hk'l
    rw [diagMat_apply, ite_eq_right (fun h : k' = l => hk'l h), mul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- The balanced-form criterion for `W` of a diagonal sandwich is equivalent
to `T(F_P) ⊆ Z₂(F_P)`. -/
lemma balanced_iff_TFP_le_Z2FP {k n : ℕ} [NeZero n] (a : Fin n → ℕ) :
    (∀ ψ : MunnTruncated.V F k n →ₗ[F] MunnTruncated.V F k n →ₗ[F] F,
        ψ ∈ MunnTruncated.W k n (MunnTruncated.diagForm (F := F) k n a) →
          MunnTruncated.IsBalancedDiag (F := F) k n a ψ) ↔
      Munn.TFP (F := F) (diagMat (F := F) k n a) ≤
        Munn.Z2FP (F := F) (diagMat (F := F) k n a) := by
  constructor
  · intro hbal
    rw [Munn.TFP, Submodule.span_le]
    rintro t ⟨u, v, Y, rfl⟩
    by_contra hnot
    obtain ⟨f, hft, hfker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem
        (p := Munn.Z2FP (F := F) (diagMat (F := F) k n a)) hnot
        (inferInstance : Module.Projective F
          ((MunnTruncated.V F k n ⊗[F] MunnTruncated.V F k n) ⧸
            Munn.Z2FP (F := F) (diagMat (F := F) k n a)))
    have hfZ : ∀ s ∈ Munn.Z2FP (F := F) (diagMat (F := F) k n a), f s = 0 := by
      intro s hs
      have hmem : f s ∈ (Munn.Z2FP (F := F) (diagMat (F := F) k n a)).map f :=
        Submodule.mem_map.mpr ⟨s, hs, rfl⟩
      rw [hfker] at hmem
      simpa using hmem
    let ψ : MunnTruncated.V F k n →ₗ[F]
        MunnTruncated.V F k n →ₗ[F] F := TensorProduct.curry f
    have hψt : ∀ x y, ψ x y = f (x ⊗ₜ[F] y) := by
      intro x y
      rw [TensorProduct.curry_apply]
    have hψW : ψ ∈ MunnTruncated.W k n
        (MunnTruncated.diagForm (F := F) k n a) := by
      intro x y hxy
      rw [hψt]
      apply hfZ
      rw [Z2FP_diagMat]
      exact MunnTruncated.tmul_mem_Z2Form (k := k) (n := n)
        (μ := MunnTruncated.diagForm (F := F) k n a) hxy
    have hlift : TensorProduct.lift ψ = f := by
      apply TensorProduct.ext'
      intro x y
      rw [TensorProduct.lift.tmul, hψt]
    have hbalψ := hbal ψ hψW u v Y
    have hg0 : f ((Munn.rowMul (Munn.rowMul u (diagMat (F := F) k n a)) Y) ⊗ₜ[F] v -
        u ⊗ₜ[F] Munn.matVecMul (Y * diagMat (F := F) k n a) v) = 0 := by
      rw [← hlift, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        rowMul_diagMat, matVecMul_diagMat]
      exact sub_eq_zero.mpr hbalψ
    exact hft hg0
  · intro hsub ψ hψ u v Y
    let YM : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k) := Y
    let g : MunnTruncated.V F k n ⊗[F] MunnTruncated.V F k n :=
      (Munn.rowMul (Munn.rowMul u (diagMat (F := F) k n a)) YM) ⊗ₜ[F] v -
        u ⊗ₜ[F] Munn.matVecMul (YM * diagMat (F := F) k n a) v
    have hgT : g ∈ Munn.TFP (F := F) (diagMat (F := F) k n a) :=
      Submodule.subset_span ⟨u, v, YM, rfl⟩
    have hgZ : g ∈ Munn.Z2FP (F := F) (diagMat (F := F) k n a) := hsub hgT
    have hkW : TensorProduct.lift ψ g = 0 := by
      rw [Z2FP_diagMat] at hgZ
      have hkill : ∀ s ∈ MunnTruncated.Z2Form k n
          (MunnTruncated.diagForm (F := F) k n a),
          TensorProduct.lift ψ s = 0 := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem s hs =>
            rcases hs with ⟨x, y, hxy, rfl⟩
            rw [TensorProduct.lift.tmul]
            exact hψ x y hxy
        | zero => rw [map_zero]
        | add s1 s2 _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
        | smul c s _ ih => rw [map_smul, ih, smul_zero]
      exact hkill g hgZ
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at hkW
    rw [rowMul_diagMat, matVecMul_diagMat] at hkW
    exact sub_eq_zero.mp hkW

/-- Pullback along `(U,V)` carries the diagonal `W` to `WForm P`. -/
lemma pullbackEquiv_symm_map_W {k n : ℕ}
    {a : Fin n → ℕ}
    {P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)}
    {U V : GL (Fin n) (MunnTruncated.Rk F k)}
    (hUPV : (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) * P *
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) =
      diagMat (F := F) k n a) :
    Submodule.map
      (pullbackEquiv (F := F)
        (rowMulEquiv (F := F) U).symm
        (matVecEquiv (F := F) V).symm).toLinearMap
      (MunnTruncated.W k n (MunnTruncated.diagForm (F := F) k n a)) =
      WForm (F := F) k n P := by
  apply le_antisymm
  · rintro φ ⟨ψ, hψ, rfl⟩
    apply (mem_WForm_iff (F := F)).mpr
    intro x y hxy
    change pullbackForm (F := F) (rowMulEquiv (F := F) U).symm
      (matVecEquiv (F := F) V).symm ψ x y = 0
    rw [pullbackForm_apply]
    apply (MunnTruncated.mem_W_iff
      (F := F) (μ := MunnTruncated.diagForm (F := F) k n a)).mp hψ
    have h := FP_lr (F := F) (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k))
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) P
      ((rowMulEquiv (F := F) U).symm x)
      ((matVecEquiv (F := F) V).symm y)
    rw [hUPV, FP_diagMat, rowMulLin_apply, matVecMulLin_apply,
      rowMulEquiv_roundtrip, matVecEquiv_roundtrip] at h
    rw [h, hxy]
  · intro φ hφ
    refine ⟨pullbackForm (F := F) (rowMulEquiv (F := F) U)
      (matVecEquiv (F := F) V) φ, ?_, ?_⟩
    · apply (MunnTruncated.mem_W_iff
        (F := F) (μ := MunnTruncated.diagForm (F := F) k n a)).mpr
      intro x y hxy
      rw [pullbackForm_apply]
      apply (mem_WForm_iff (F := F)).mp hφ
      have h := FP_lr (F := F) (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k))
        (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) P x y
      rw [hUPV, FP_diagMat] at h
      rw [hxy] at h
      exact h.symm
    · apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change pullbackForm (F := F) (rowMulEquiv (F := F) U).symm
        (matVecEquiv (F := F) V).symm
        (pullbackForm (F := F) (rowMulEquiv (F := F) U)
          (matVecEquiv (F := F) V) φ) x y = φ x y
      simp only [pullbackForm_apply, LinearEquiv.apply_symm_apply]

/-- The pulled-back admissible generating family for `P`. -/
noncomputable def admissFormP {k n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (U V : GL (Fin n) (MunnTruncated.Rk F k)) :
    MunnTruncated.AdmissIndex (k := k) (n := n) a →
      MunnTruncated.V F k n →ₗ[F] MunnTruncated.V F k n →ₗ[F] F :=
  fun idx =>
    pullbackForm (F := F) (rowMulEquiv (F := F) U).symm
      (matVecEquiv (F := F) V).symm
      (MunnTruncated.admissForm (F := F) k n a idx)

/-- Theorem `thm:admissible-forms` for an arbitrary matrix `P` with Smith data
`U P V = diag(t^{a_i})`. -/
theorem paper_thm_admissible_forms {k n : ℕ} [NeZero n]
    (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k))
    (a : Fin n → ℕ) (U V : GL (Fin n) (MunnTruncated.Rk F k))
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k)
    (hUPV : (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) * P *
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) =
      diagMat (F := F) k n a) :
    WForm (F := F) k n P =
      Submodule.span F
        ((fun φ => pullbackForm (F := F) (rowMulEquiv (F := F) U).symm
          (matVecEquiv (F := F) V).symm φ) ''
          MunnTruncated.admissibleSet (F := F) k n a) ∧
    Module.finrank F (WForm (F := F) k n P) =
      MunnTruncated.c a k + Nat.choose (MunnTruncated.d a k) 2 := by
  constructor
  · rw [← pullbackEquiv_symm_map_W (F := F) (k := k) (n := n) (a := a) hUPV]
    rw [MunnTruncated.admissible_forms_eq_span (F := F) (k := k) (n := n) (a := a) hmono hle ha0]
    rw [Submodule.map_span]
    rfl
  · rw [← pullbackEquiv_symm_map_W (F := F) (k := k) (n := n) (a := a) hUPV]
    rw [LinearEquiv.finrank_map_eq]
    exact MunnTruncated.finrank_W_eq (F := F) (k := k) (n := n) (a := a) hmono hle ha0

/-- Theorem `thm:truncated-criterion` for an arbitrary matrix `P` with Smith
data `U P V = diag(t^{a_i})`. -/
theorem paper_thm_truncated_criterion {k n : ℕ} [NeZero n]
    (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k))
    (a : Fin n → ℕ) (U V : GL (Fin n) (MunnTruncated.Rk F k))
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ k)
    (hUPV : (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) * P *
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) =
      diagMat (F := F) k n a) :
    (a 0 = k →
      (Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) -
          Module.finrank F (Munn.Z2FP (F := F) P) = 0) ∧
      Munn.IsMunnZPD (F := F) P ∧ Munn.IsMunnZPB (F := F) P) ∧
    (a 0 < k →
      (Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) -
          Module.finrank F (Munn.Z2FP (F := F) P) =
          Nat.choose (MunnTruncated.d a k) 2) ∧
      (Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) =
          (n * k) * (n * k) - MunnTruncated.c a k) ∧
      (Module.finrank F (Munn.Z2FP (F := F) P) =
          Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) -
            Nat.choose (MunnTruncated.d a k) 2) ∧
      (Munn.IsMunnZPD (F := F) P ↔ MunnTruncated.d a k ≤ 1) ∧
      (Module.finrank F (LinearMap.ker (Munn.munnTensorMul (F := F) P)) -
          Module.finrank F (Munn.Z2A (F := F) P) =
          n ^ 2 * Nat.choose (MunnTruncated.d a k) 2)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro h0
    have hz : diagMat (F := F) k n a = 0 :=
      diagMat_eq_zero_of_a0_eq_k (F := F) (k := k) (n := n) hmono hle h0
    have hP0 : P = 0 := eq_zero_of_lr_eq_zero (B := MunnTruncated.Rk F k) (U := U) (V := V)
      (P := P) (by rw [hUPV, hz])
    rw [hP0]
    exact ⟨zero_defect_eq_zero (F := F) (B := MunnTruncated.Rk F k) (n := n),
      isMunnZPD_zero (F := F) (B := MunnTruncated.Rk F k) (n := n) hn,
      isMunnZPB_zero (F := F) (B := MunnTruncated.Rk F k) (n := n) hn⟩
  · intro ha0
    have hker_lr := finrank_ker_tensorFP_lr (F := F) U V P
    rw [hUPV] at hker_lr
    have hZ2_lr := finrank_Z2FP_lr (F := F) U V P
    rw [hUPV] at hZ2_lr
    have hker_diag : Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) =
        Module.finrank F (LinearMap.ker (MunnTruncated.tensorLiftR k n
          (MunnTruncated.diagForm (F := F) k n a))) := by
      rw [← hker_lr, tensorFP_diagMat]
    have hZ2_diag : Module.finrank F (Munn.Z2FP (F := F) P) =
        Module.finrank F (MunnTruncated.Z2Form k n
          (MunnTruncated.diagForm (F := F) k n a)) := by
      rw [← hZ2_lr, Z2FP_diagMat]
    have hker : Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) =
        (n * k) * (n * k) - MunnTruncated.c a k := by
      rw [hker_diag]
      exact MunnTruncated.finrank_ker_tensorLift_diagForm (F := F) (k := k) (n := n) (a := a)
        hmono hle ha0
    have hZ2 : Module.finrank F (Munn.Z2FP (F := F) P) =
        (n * k) * (n * k) -
          (MunnTruncated.c a k + Nat.choose (MunnTruncated.d a k) 2) := by
      rw [hZ2_diag]
      exact MunnTruncated.finrank_Z2Form_diagForm (F := F) (k := k) (n := n) (a := a)
        hmono hle ha0
    have hdef : Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) -
        Module.finrank F (Munn.Z2FP (F := F) P) =
        Nat.choose (MunnTruncated.d a k) 2 := by
      rw [hker_diag, hZ2_diag]
      exact MunnTruncated.defectDiag_eq (F := F) (k := k) (n := n) (a := a) hmono hle ha0
    have hz2sub : Module.finrank F (Munn.Z2FP (F := F) P) =
        Module.finrank F (LinearMap.ker (Munn.tensorFP (F := F) P)) -
          Nat.choose (MunnTruncated.d a k) 2 := by
      rw [hZ2, hker]
      exact (Nat.sub_sub ((n * k) * (n * k)) (MunnTruncated.c a k)
        (Nat.choose (MunnTruncated.d a k) 2)).symm
    have hzpd : Munn.IsMunnZPD (F := F) P ↔
        MunnTruncated.d a k ≤ 1 := by
      have hlr : Munn.IsMunnZPD (F := F) P ↔
          Munn.IsMunnZPD (F := F) (diagMat (F := F) k n a) := by
        have h := MunnB.lr_equivalence_zpd (F := F) U V P
        rw [hUPV] at h
        exact h
      rw [hlr, isMunnZPD_diagMat_iff (F := F) (k := k) (n := n) (a := a)]
      exact MunnTruncated.ker_tensorLift_diagForm_eq_Z2_iff (F := F) (k := k) (n := n) (a := a)
        hmono hle ha0
    haveI : FiniteDimensional F (MunnTruncated.Rk F k) :=
      MunnTruncated.instModuleFiniteRk (F := F) (k := k)
    have hlift : Module.finrank F
        (LinearMap.ker (Munn.munnTensorMul (F := F) P)) -
        Module.finrank F (Munn.Z2A (F := F) P) =
        n ^ 2 * Nat.choose (MunnTruncated.d a k) 2 := by
      rcases Munn.thm_defect_formulas (F := F) (B := MunnTruncated.Rk F k)
        (n := n) hn P with ⟨_, _, hdefect, _⟩
      rw [hdef] at hdefect
      exact hdefect
    exact ⟨hdef, hker, hz2sub, hzpd, hlift⟩

/-- Theorem `thm:truncated-zpb` for an arbitrary matrix `P` with Smith data
`U P V = diag(t^{a_i})`. -/
theorem paper_thm_truncated_zpb {k n : ℕ} [NeZero n]
    (P : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k))
    (a : Fin n → ℕ) (U V : GL (Fin n) (MunnTruncated.Rk F k))
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k)
    (hUPV : (U : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) * P *
      (V : Matrix (Fin n) (Fin n) (MunnTruncated.Rk F k)) =
      diagMat (F := F) k n a) :
    (MunnTruncated.d a k ≤ 1 → Munn.IsMunnZPB (F := F) P) ∧
      (2 ≤ MunnTruncated.d a k →
        (Munn.IsMunnZPB (F := F) P ↔
          (1 ≤ a 0 ∧ MunnTruncated.d a k ≤ a 0))) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hzpb_lr : Munn.IsMunnZPB (F := F) P ↔
      Munn.IsMunnZPB (F := F) (diagMat (F := F) k n a) := by
    have h := MunnB.lr_equivalence_zpb (F := F) U V P
    rw [hUPV] at h
    exact h
  have hbridge : Munn.IsMunnZPB (F := F) (diagMat (F := F) k n a) ↔
      (∀ ψ : MunnTruncated.V F k n →ₗ[F]
          MunnTruncated.V F k n →ₗ[F] F,
        ψ ∈ MunnTruncated.W k n (MunnTruncated.diagForm (F := F) k n a) →
          MunnTruncated.IsBalancedDiag (F := F) k n a ψ) := by
    have hred := Munn.thm_zpb_reduction (F := F) (B := MunnTruncated.Rk F k)
      (n := n) hn (diagMat (F := F) k n a)
    exact hred.trans (balanced_iff_TFP_le_Z2FP (F := F) (k := k) (n := n) (a := a)).symm
  have hzpb : Munn.IsMunnZPB (F := F) P ↔
      (∀ ψ : MunnTruncated.V F k n →ₗ[F]
          MunnTruncated.V F k n →ₗ[F] F,
        ψ ∈ MunnTruncated.W k n (MunnTruncated.diagForm (F := F) k n a) →
          MunnTruncated.IsBalancedDiag (F := F) k n a ψ) :=
    hzpb_lr.trans hbridge
  have hdiag := MunnTruncated.truncated_zpb (F := F) (k := k) (n := n) (a := a) hmono hle ha0
  constructor
  · intro hd
    exact hzpb.mpr (hdiag.1 hd)
  · intro hd
    exact hzpb.trans (hdiag.2 hd)

end MunnTruncatedPaper
end Zpd
