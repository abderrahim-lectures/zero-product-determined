import Research.Zpd.MunnBHyperbolic

open Research.Zpd

/-!
# Characteristic-free scalar lemmas and the field-coefficient case (Block B)

This file proves:

* `lem:scalar-matrix`: if a square matrix `C` over a field `F` satisfies
  `a ⬝ᵥ b = 0 → a ⬝ᵥ (C *ᵥ b) = 0` for all `a,b`, then `C` is scalar.
* `lem:scalar-form`: for every `P : M_n(F)`, the linearization of
  `b_P(x,y) = x ⬝ᵥ (P *ᵥ y)` has kernel `Z₂(b_P)`.
* `cor:field-case`: every Munn algebra `M(F,P)` over a field is zero product
  determined and zero-product balanced.
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

section ScalarMatrix

variable {F : Type*} [Field F]

/-- Scalar matrix lemma `lem:scalar-matrix`, in every characteristic:
if `a ⬝ᵥ b = 0 → a ⬝ᵥ (C *ᵥ b) = 0` for all vectors, then `C = λ I`. -/
theorem scalar_matrix {r : ℕ} (hr : 0 < r) (C : Matrix (Fin r) (Fin r) F)
    (hC : ∀ a b : Fin r → F, a ⬝ᵥ b = 0 → a ⬝ᵥ (C *ᵥ b) = 0) :
    ∃ lam : F, ∀ i j : Fin r, C i j = if i = j then lam else 0 := by
  -- Standard basis vectors of `F^r`.
  let e : Fin r → Fin r → F := fun i => Pi.single i (1 : F)
  have he_dot : ∀ i j : Fin r, e i ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [e, single_dotProduct, Pi.single_eq_same, mul_one, ite_true]
    · have hji : j ≠ i := Ne.symm hij
      simp only [e, single_dotProduct, Pi.single_apply, hij, ite_false, mul_zero]
  -- Off-diagonal entries vanish by testing `a = e_i`, `b = e_j`.
  have hdiag : ∀ i j : Fin r, i ≠ j → C i j = 0 := by
    intro i j hij
    have hdot : e i ⬝ᵥ e j = 0 := by
      rw [he_dot]
      simp only [hij, ite_false]
    have h := hC (e i) (e j) hdot
    have hval : e i ⬝ᵥ (C *ᵥ e j) = C i j := by
      simp only [e, single_one_dotProduct, Matrix.mulVec_single_one]
      rfl
    rwa [hval] at h
  -- All diagonal entries agree by testing `a = e_i + e_j`, `b = e_i - e_j`.
  have hdiagEq : ∀ i j : Fin r, C i i = C j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · have horth : (e i + e j) ⬝ᵥ (e i - e j) = 0 := by
        -- Expand the four terms; the off-diagonal pairings vanish.
        simp only [add_dotProduct, dotProduct_sub, single_dotProduct, e,
          Pi.single_apply, hij, ite_true, ite_false, mul_one, mul_zero,
          sub_zero, zero_sub]
        have hji : j ≠ i := Ne.symm hij
        simp only [hji, ite_false, zero_mul, add_zero, sub_zero]
        ring
      have h := hC _ _ horth
      have hval : (e i + e j) ⬝ᵥ (C *ᵥ (e i - e j)) = C i i - C j j := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        simp only [e, add_dotProduct, dotProduct_sub, single_one_dotProduct]
        have hji : C j i = 0 := hdiag j i (Ne.symm hij)
        have hij' : C i j = 0 := hdiag i j hij
        simp only [Matrix.col_apply, hji, hij', sub_zero, zero_sub]
        ring
      rw [hval] at h
      exact sub_eq_zero.mp h
  -- Choose the common diagonal value.
  let i0 : Fin r := ⟨0, hr⟩
  refine ⟨C i0 i0, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    exact hdiagEq i i0
  · simp only [hij, ite_false]
    exact hdiag i j hij

end ScalarMatrix


/-! ## The scalar bilinear form of a matrix -/

section ScalarFormBasic

variable {F : Type*} [Field F]

/-- The scalar bilinear form `b_P(x,y) = x ⬝ᵥ (P *ᵥ y)` attached to a
matrix `P` over a field. -/
def scalarForm {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι F) :
    (ι → F) →ₗ[F] (ι → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => x ⬝ᵥ (P *ᵥ y))
    (fun x₁ x₂ y => by simp only [add_dotProduct])
    (fun c x y => by simp only [smul_dotProduct])
    (fun x y₁ y₂ => by simp only [Matrix.mulVec_add, dotProduct_add])
    (fun c x y => by simp only [Matrix.mulVec_smul, dotProduct_smul])

/-- Evaluation of `scalarForm`. -/
@[simp]
lemma scalarForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι F) (x y : ι → F) :
    scalarForm P x y = x ⬝ᵥ (P *ᵥ y) := rfl

/-- For square matrices of size `Fin n`, the general `scalarForm` agrees
with the Munn sandwich map `FPBilin` over the base field `F`. -/
lemma scalarForm_eq_FPBilin {n : ℕ} (P : Matrix (Fin n) (Fin n) F) :
    scalarForm P = FPBilin (F := F) (B := F) P := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [scalarForm_apply, FPBilin_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]

/-- Coordinate reindexing of a vector space induced by an equivalence of
index types. -/
def piEquiv {ι κ : Type*} (e : ι ≃ κ) : (ι → F) ≃ₗ[F] (κ → F) where
  toFun x := fun k => x (e.symm k)
  invFun y := fun i => y (e i)
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply]
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv y := by
    funext k
    simp only [Equiv.apply_symm_apply]

/-- `scalarForm` of a submatrix reindexed by an equivalence agrees with the
original form after applying `piEquiv`. -/
lemma scalarForm_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (P : Matrix κ κ F)
    (x y : ι → F) :
    scalarForm (P.submatrix e e) x y =
      scalarForm P (piEquiv (F := F) e x) (piEquiv (F := F) e y) := by
  simp only [scalarForm_apply, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
    Finset.mul_sum]
  -- Reindex the outer sum on the right-hand side from `κ` to `ι`.
  rw [show (∑ a : κ, ∑ b : κ,
        piEquiv (F := F) e x a * (P a b * piEquiv (F := F) e y b)) =
      ∑ a : ι, ∑ b : κ,
        piEquiv (F := F) e x (e a) * (P (e a) b * piEquiv (F := F) e y b) from
    (Equiv.sum_comp e (fun a : κ => ∑ b : κ,
      piEquiv (F := F) e x a * (P a b * piEquiv (F := F) e y b))).symm]
  apply Finset.sum_congr rfl
  intro i _
  -- Reindex the inner sum from `κ` to `ι`.
  rw [show (∑ b : κ,
        piEquiv (F := F) e x (e i) * (P (e i) b * piEquiv (F := F) e y b)) =
      ∑ b : ι,
        piEquiv (F := F) e x (e i) * (P (e i) (e b) * piEquiv (F := F) e y (e b)) from
    (Equiv.sum_comp e (fun b : κ =>
      piEquiv (F := F) e x (e i) * (P (e i) b * piEquiv (F := F) e y b))).symm]
  apply Finset.sum_congr rfl
  intro j _
  change x i * (P (e i) (e j) * y j) =
    x (e.symm (e i)) * (P (e i) (e j) * y (e.symm (e j)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- `IsZPDBilin (scalarForm P)` is invariant under reindexing `P` by an
equivalence of index types. -/
lemma isZPDBilin_scalarForm_submatrix_equiv {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (P : Matrix κ κ F) :
    IsZPDBilin (scalarForm (P.submatrix e e)) ↔
      IsZPDBilin (scalarForm P) := by
  refine isZPDBilin_comp_of_sections
    (X := κ → F) (C := F)
    (piEquiv (F := F) e).toLinearMap (piEquiv (F := F) e).toLinearMap
    (piEquiv (F := F) e).symm.toLinearMap (piEquiv (F := F) e).symm.toLinearMap
    (fun x => ?_) (fun x => ?_) (scalarForm (P.submatrix e e)) (scalarForm P) ?_
  · exact (piEquiv (F := F) e).apply_symm_apply x
  · exact (piEquiv (F := F) e).apply_symm_apply x
  · intro x y
    exact scalarForm_submatrix_equiv e P x y


/-! ### Left-right invariance of `scalarForm` -/

/-- Multiplication of a row vector by an invertible matrix, as an `F`-linear
equivalence. -/
def rowMulLinearEquiv {n : ℕ} (U : GL (Fin n) F) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun x := x ᵥ* (U : Matrix (Fin n) (Fin n) F)
  invFun x := x ᵥ* ((U⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  map_add' x y := by
    simp only [Matrix.add_vecMul]
  map_smul' c x := by
    simp only [Matrix.smul_vecMul, RingHom.id_apply]
  left_inv x := by
    change (x ᵥ* (U : Matrix (Fin n) (Fin n) F)) ᵥ*
        ((U⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = x
    rw [Matrix.vecMul_vecMul]
    have h : ((U : Matrix (Fin n) (Fin n) F) *
        ((U⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) = 1 :=
      Units.mul_inv U
    rw [h, Matrix.vecMul_one]
  right_inv x := by
    change (x ᵥ* ((U⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) ᵥ*
        (U : Matrix (Fin n) (Fin n) F) = x
    rw [Matrix.vecMul_vecMul]
    have h : (((U⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        (U : Matrix (Fin n) (Fin n) F)) = 1 :=
      Units.inv_mul U
    rw [h, Matrix.vecMul_one]

/-- Multiplication of a column vector by an invertible matrix, as an
`F`-linear equivalence. -/
def colMulLinearEquiv {n : ℕ} (V : GL (Fin n) F) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun y := (V : Matrix (Fin n) (Fin n) F) *ᵥ y
  invFun y := ((V⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ y
  map_add' y₁ y₂ := by
    simp only [Matrix.mulVec_add]
  map_smul' c y := by
    simp only [Matrix.mulVec_smul, RingHom.id_apply]
  left_inv y := by
    change ((V⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ
        ((V : Matrix (Fin n) (Fin n) F) *ᵥ y) = y
    rw [Matrix.mulVec_mulVec]
    have h : (((V⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        (V : Matrix (Fin n) (Fin n) F)) = 1 :=
      Units.inv_mul V
    rw [h, Matrix.one_mulVec]
  right_inv y := by
    change (V : Matrix (Fin n) (Fin n) F) *ᵥ
        (((V⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *ᵥ y) = y
    rw [Matrix.mulVec_mulVec]
    have h : ((V : Matrix (Fin n) (Fin n) F) *
        ((V⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) = 1 :=
      Units.mul_inv V
    rw [h, Matrix.one_mulVec]

/-- Left-right change of variables for `scalarForm`. -/
lemma scalarForm_lr {n : ℕ} (U V : GL (Fin n) F)
    (P : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    scalarForm (((U : Matrix (Fin n) (Fin n) F) * P) *
        (V : Matrix (Fin n) (Fin n) F)) x y =
      scalarForm P (rowMulLinearEquiv U x) (colMulLinearEquiv V y) := by
  simp only [scalarForm_apply, rowMulLinearEquiv, colMulLinearEquiv,
    LinearEquiv.coe_mk, AddHom.coe_mk]
  change x ⬝ᵥ ((((U : Matrix (Fin n) (Fin n) F) * P) *
      (V : Matrix (Fin n) (Fin n) F)) *ᵥ y) =
    (x ᵥ* (U : Matrix (Fin n) (Fin n) F)) ⬝ᵥ
      (P *ᵥ ((V : Matrix (Fin n) (Fin n) F) *ᵥ y))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

/-- `IsZPDBilin (scalarForm P)` is invariant under left-right multiplication
by invertible matrices. -/
lemma isZPDBilin_scalarForm_lr {n : ℕ} (U V : GL (Fin n) F)
    (P : Matrix (Fin n) (Fin n) F) :
    IsZPDBilin (scalarForm (((U : Matrix (Fin n) (Fin n) F) * P) *
        (V : Matrix (Fin n) (Fin n) F))) ↔
      IsZPDBilin (scalarForm P) := by
  refine isZPDBilin_comp_of_sections
    (X := Fin n → F) (C := F)
    (rowMulLinearEquiv U).toLinearMap (colMulLinearEquiv V).toLinearMap
    (rowMulLinearEquiv U).symm.toLinearMap (colMulLinearEquiv V).symm.toLinearMap
    (fun x => ?_) (fun y => ?_)
    (scalarForm (((U : Matrix (Fin n) (Fin n) F) * P) *
      (V : Matrix (Fin n) (Fin n) F)))
    (scalarForm P) ?_
  · exact (rowMulLinearEquiv U).apply_symm_apply x
  · exact (colMulLinearEquiv V).apply_symm_apply y
  · intro x y
    exact scalarForm_lr U V P x y

/-! ### The rank-normal-form base case -/

/-- Projection of a vector on `Fin r ⊕ Fin s` to its first block. -/
def sumProj (r s : ℕ) : (Fin r ⊕ Fin s → F) →ₗ[F] (Fin r → F) where
  toFun x := fun i => x (Sum.inl i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Sum.elim_inl]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]

/-- Zero extension from `Fin r` to `Fin r ⊕ Fin s`. -/
def sumIncl (r s : ℕ) : (Fin r → F) →ₗ[F] (Fin r ⊕ Fin s → F) where
  toFun z := Sum.elim z (fun _ => 0)
  map_add' z w := by
    funext a
    cases a <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, add_zero,
      zero_add]
  map_smul' c z := by
    funext a
    cases a <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_zero,
      RingHom.id_apply]

/-- The zero extension is a section of the projection. -/
lemma sumProj_sumIncl (r s : ℕ) (z : Fin r → F) :
    sumProj (F := F) r s (sumIncl (F := F) r s z) = z := by
  funext i
  simp only [sumProj, sumIncl, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]

/-- The block diagonal matrix `diag(1_r, 0_s)` over `F`. -/
def blockOne (r s : ℕ) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F :=
  Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) (0 : Matrix (Fin r) (Fin s) F)
    (0 : Matrix (Fin s) (Fin r) F) (0 : Matrix (Fin s) (Fin s) F)

/-- The scalar form of the block matrix `diag(1_r, 0_s)` is the hyperbolic
form on the first block. -/
lemma scalarForm_fromBlocks (r s : ℕ) (x y : Fin r ⊕ Fin s → F) :
    scalarForm (blockOne r s) x y =
      qBilin (F := F) (B := F) r (sumProj r s x) (sumProj r s y) := by
  rw [scalarForm_apply, qBilin_apply, blockOne, Matrix.fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- The multiplication map of a field is always zero product determined. -/
lemma isZPDBilin_mul_field :
    IsZPDBilin (LinearMap.mul F F) := by
  intro ψ hψ
  -- Every `F`-bilinear form on a field satisfies `ψ(a,b) = a b ψ(1,1)`.
  let τ : F →ₗ[F] F :=
    { toFun := fun z => z * ψ 1 1
      map_add' := by
        intro z w
        simp only [add_mul]
      map_smul' := by
        intro c z
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
  refine ⟨τ, ?_⟩
  intro a b
  have h1 : ψ a b = a * ψ 1 b := by
    have hsm : ψ (a • (1 : F)) = a • ψ (1 : F) := map_smul ψ a 1
    have hval : ψ a b = (ψ (a • (1 : F))) b := by
      rw [smul_eq_mul, mul_one]
    rw [hval, hsm]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  have h2 : ψ 1 b = b * ψ 1 1 := by
    have hsm : ψ (1 : F) (b • (1 : F)) = b • ψ 1 1 :=
      map_smul (ψ 1) b 1
    have hb : b • (1 : F) = b := by rw [smul_eq_mul, mul_one]
    rw [hb] at hsm
    simpa only [smul_eq_mul] using hsm
  change ψ a b = (a * b) * ψ 1 1
  rw [h1, h2, mul_assoc]

/-- In size one the hyperbolic form is the multiplication map of the field. -/
lemma isZPDBilin_qBilin_one : IsZPDBilin (qBilin (F := F) (B := F) 1) := by
  let π : (Fin 1 → F) →ₗ[F] F :=
    { toFun := fun x => x 0
      map_add' := by intro x y; simp only [Pi.add_apply]
      map_smul' := by intro c x; simp only [Pi.smul_apply, RingHom.id_apply] }
  let ι : F →ₗ[F] (Fin 1 → F) :=
    { toFun := fun a _ => a
      map_add' := by intro a b; funext i; simp only [Pi.add_apply]
      map_smul' := by intro c a; funext i; simp only [Pi.smul_apply, RingHom.id_apply] }
  refine (isZPDBilin_comp_of_sections
    (V := Fin 1 → F) (X := F) (C := F) π π ι ι (fun a => ?_) (fun a => ?_)
    (qBilin (F := F) (B := F) 1) (LinearMap.mul F F) ?_).mpr
    (isZPDBilin_mul_field (F := F))
  · simp only [π, ι, LinearMap.coe_mk, AddHom.coe_mk]
  · simp only [π, ι, LinearMap.coe_mk, AddHom.coe_mk]
  · intro x y
    simp only [qBilin_apply, π, ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_one]
    rfl

/-- The scalar form of the rank normal form `diag(1_r,0_s)` is zero product
determined, in every `r` and `s`. -/
lemma isZPDBilin_scalarForm_fromBlocks (r s : ℕ) :
    IsZPDBilin (scalarForm (blockOne (F := F) r s)) := by
  by_cases hr2 : 2 ≤ r
  · -- Rank at least two: use the hyperbolic lemma.
    refine (isZPDBilin_comp_of_sections
      (V := Fin r ⊕ Fin s → F) (X := Fin r → F) (C := F)
      (sumProj r s) (sumProj r s) (sumIncl r s) (sumIncl r s)
      (fun z => sumProj_sumIncl r s z) (fun z => sumProj_sumIncl r s z)
      (scalarForm (blockOne (F := F) r s)) (qBilin (F := F) (B := F) r) ?_).mpr
      (isZPDBilin_qBilin (F := F) (B := F) hr2)
    intro x y
    exact scalarForm_fromBlocks r s x y
  · -- Rank zero or one.
    have hlt : r < 2 := Nat.lt_of_not_ge hr2
    have hle : r ≤ 1 := Nat.lt_succ_iff.mp hlt
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hle) with rfl | rfl
    · -- `r = 0`: the form is identically zero.
      have hzero : ∀ x y : Fin 0 ⊕ Fin s → F,
          scalarForm (blockOne (F := F) 0 s) x y = 0 := by
        intro x y
        rw [scalarForm_fromBlocks]
        simp only [qBilin_apply, Finset.univ_eq_empty, Finset.sum_empty]
      intro ψ hψ
      refine ⟨0, ?_⟩
      intro x y
      have h := hzero x y
      have hψ0 := hψ x y h
      rw [hψ0]
      simp only [LinearMap.zero_apply]
    · -- `r = 1`: the form is the multiplication map of `F`.
      exact (isZPDBilin_comp_of_sections
        (V := Fin 1 ⊕ Fin s → F) (X := Fin 1 → F) (C := F)
        (sumProj 1 s) (sumProj 1 s) (sumIncl 1 s) (sumIncl 1 s)
        (fun z => sumProj_sumIncl 1 s z) (fun z => sumProj_sumIncl 1 s z)
        (scalarForm (blockOne (F := F) 1 s)) (qBilin (F := F) (B := F) 1)
        (fun x y => scalarForm_fromBlocks 1 s x y)).mpr
        isZPDBilin_qBilin_one

/-- Every scalar bilinear form `b_P` is zero product determined. -/
theorem isZPDBilin_scalarForm {n : ℕ} (P : Matrix (Fin n) (Fin n) F) :
    IsZPDBilin (scalarForm P) := by
  -- Reduce `P` to its rank normal form using left-right operations and
  -- reindexing.
  obtain ⟨V, U, e, hV, hU, hrank⟩ := Matrix.exists_rank_normal_form P
  let Ug : GL (Fin n) F := hU.unit
  let Vg : GL (Fin n) F := hV.unit
  have hUg : (Ug : Matrix (Fin n) (Fin n) F) = U := hU.unit_spec
  have hVg : (Vg : Matrix (Fin n) (Fin n) F) = V := hV.unit_spec
  let D : Matrix (Fin P.rank ⊕ Fin (Fintype.card (Fin n) - P.rank))
      (Fin P.rank ⊕ Fin (Fintype.card (Fin n) - P.rank)) F :=
    blockOne P.rank (Fintype.card (Fin n) - P.rank)
  -- Left-right invariance identifies `P` with `V * P * U`.
  have hlr : IsZPDBilin (scalarForm (V * P * U)) ↔
      IsZPDBilin (scalarForm P) := by
    have h0 := isZPDBilin_scalarForm_lr Vg Ug P
    have hVU : (Vg : Matrix (Fin n) (Fin n) F) * P * (Ug : Matrix (Fin n) (Fin n) F) =
        V * P * U := by rw [hVg, hUg]
    rwa [hVU] at h0
  -- Reindexing turns `V * P * U` into the block normal form.
  have hsub := isZPDBilin_scalarForm_submatrix_equiv e D
  have hmem : IsZPDBilin (scalarForm (V * P * U)) := by
    rw [hrank]
    exact hsub.mpr (isZPDBilin_scalarForm_fromBlocks P.rank
      (Fintype.card (Fin n) - P.rank))
  exact hlr.mp hmem

/-- Scalar form lemma `lem:scalar-form`: for every matrix `P` over a field,
the linearization of `b_P` has kernel `Z₂(b_P)`. -/
theorem scalar_form {n : ℕ} (P : Matrix (Fin n) (Fin n) F) :
    LinearMap.ker (tensorB (scalarForm P)) = Z2B (scalarForm P) :=
  (isZPDBilin_iff_ker_eq _).mp (isZPDBilin_scalarForm P)

/-- Field-coefficient case `cor:field-case`: for `n ≥ 1`, every Munn algebra
`M(F,P)` over a field is zero product determined. -/
theorem field_case_zpd {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) F) :
    IsZPDBilin (munnBilin (F := F) (B := F) P) := by
  have hFP : IsZPDBilin (FPBilin (F := F) (B := F) P) := by
    rw [← scalarForm_eq_FPBilin]
    exact isZPDBilin_scalarForm P
  exact (isZPDBilin_munn_iff (F := F) P hn).mpr hFP

/-- Field-coefficient case `cor:field-case`: every Munn algebra `M(F,P)` over
a field is zero-product balanced. -/
theorem field_case_zpb {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) F) :
    IsZPBBilin (munnBilin (F := F) (B := F) P) :=
  zpb_of_zpd (munnBilin_assoc P) (field_case_zpd hn P)

/-- Field-coefficient case as a `Research.Zpd.IsZPD` statement. -/
theorem field_case_isZPD {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) F) :
    Research.Zpd.IsZPD (munnBilin (F := F) (B := F) P) :=
  field_case_zpd hn P


end ScalarFormBasic

end MunnB
end Zpd
