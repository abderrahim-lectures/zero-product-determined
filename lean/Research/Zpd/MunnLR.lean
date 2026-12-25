import Research.Zpd.MunnSemisimple
import Research.Zpd.MunnTruncatedPaper
import Research.Zpd.MunnBSingleEntry

open Research.Zpd

/-!
# Left-right invariance of the balanced tensor space and defect

This file completes the left-right invariance package for Munn algebras:
the tensor equivalence `tensorLR U V` (row multiplication by `U` and column
multiplication by `V`) maps the balanced tensor space `T(F_{UPV})` onto
`T(F_P)`, just as it maps `Z₂(F_{UPV})` onto `Z₂(F_P)` and the kernel of
`\widetilde F_{UPV}` onto the kernel of `\widetilde F_P`.  Consequently the
dimension of `T(F_P)`, the reduced defect `δ(B,P)`, and both zpd and
zero-product balancedness are left-right invariants.
-/

open scoped TensorProduct
open LinearMap
open Matrix

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnB

section LRInvariance

variable {F : Type*} [Field F] {B : Type*} [Ring B] [Algebra F B] {n : ℕ}

/-- `tensorLR U V` maps a generator of `T(F_{UPV})` to a generator of
`T(F_P)`. -/
lemma tensorLR_mem_TFP_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B)
    {t : Munn.V B n ⊗[F] Munn.V B n}
    (ht : t ∈ Munn.TFP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) :
    MunnTruncatedPaper.tensorLR (F := F) U V t ∈ Munn.TFP (F := F) P := by
  -- Induct on the spanning set defining `T(F_{UPV})`.
  induction ht using Submodule.span_induction with
  | mem s hs =>
      rcases hs with ⟨u, v, Y, rfl⟩
      -- Rewrite the first factor: `(u (UPV) Y) U = (u U) P (V Y U)`.
      have hrow : MunnTruncatedPaper.rowMulEquiv (F := F) U
          (Munn.rowMul (Munn.rowMul u
            (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) Y) =
          Munn.rowMul (Munn.rowMul (MunnTruncatedPaper.rowMulEquiv (F := F) U u) P)
            ((V : Matrix (Fin n) (Fin n) B) * Y * (U : Matrix (Fin n) (Fin n) B)) := by
        simp only [MunnTruncatedPaper.rowMulEquiv_apply]
        rw [MunnTruncatedPaper.rowMul_mul, MunnTruncatedPaper.rowMul_mul,
          MunnTruncatedPaper.rowMul_mul, MunnTruncatedPaper.rowMul_mul]
        simp only [Matrix.mul_assoc]
      -- Rewrite the second factor: `V (Y (UPV) v) = ((V Y U) P) (V v)`.
      have hcol : MunnTruncatedPaper.matVecEquiv (F := F) V
          (Munn.matVecMul
            (Y * (((U : Matrix (Fin n) (Fin n) B) * P) *
              (V : Matrix (Fin n) (Fin n) B))) v) =
          Munn.matVecMul
            ((((V : Matrix (Fin n) (Fin n) B) * Y * (U : Matrix (Fin n) (Fin n) B)) * P))
            (MunnTruncatedPaper.matVecEquiv (F := F) V v) := by
        simp only [MunnTruncatedPaper.matVecEquiv_apply]
        rw [MunnTruncatedPaper.matVecMul_mul, MunnTruncatedPaper.matVecMul_mul]
        simp only [Matrix.mul_assoc]
      rw [map_sub, MunnTruncatedPaper.tensorLR_tmul,
        MunnTruncatedPaper.tensorLR_tmul, hrow, hcol]
      exact Submodule.subset_span
        ⟨MunnTruncatedPaper.rowMulEquiv (F := F) U u,
          MunnTruncatedPaper.matVecEquiv (F := F) V v,
          (V : Matrix (Fin n) (Fin n) B) * Y * (U : Matrix (Fin n) (Fin n) B), rfl⟩
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih

/-- The inverse of `tensorLR U V` is `tensorLR U⁻¹ V⁻¹`. -/
lemma tensorLR_symm (U V : GL (Fin n) B) :
    (MunnTruncatedPaper.tensorLR (F := F) U V).symm =
      MunnTruncatedPaper.tensorLR (F := F) U⁻¹ V⁻¹ := by
  -- It suffices to check the identity on every pure tensor.
  apply LinearEquiv.ext
  intro t
  apply (MunnTruncatedPaper.tensorLR (F := F) U V).injective
  rw [LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]
  | tmul x y =>
      rw [MunnTruncatedPaper.tensorLR_tmul, MunnTruncatedPaper.tensorLR_tmul]
      -- Compute the two components on the pure tensor `x ⊗ y`.
      have hx : MunnTruncatedPaper.rowMulEquiv (F := F) U
          (MunnTruncatedPaper.rowMulEquiv (F := F) U⁻¹ x) = x := by
        simp only [MunnTruncatedPaper.rowMulEquiv_apply]
        rw [MunnTruncatedPaper.rowMul_mul]
        have h : (((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
            (U : Matrix (Fin n) (Fin n) B)) = 1 := Units.inv_mul U
        rw [h, MunnTruncatedPaper.rowMul_one]
      have hy : MunnTruncatedPaper.matVecEquiv (F := F) V
          (MunnTruncatedPaper.matVecEquiv (F := F) V⁻¹ y) = y := by
        simp only [MunnTruncatedPaper.matVecEquiv_apply]
        rw [MunnTruncatedPaper.matVecMul_mul]
        have h : ((V : Matrix (Fin n) (Fin n) B) *
            ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)) = 1 := Units.mul_inv V
        rw [h, MunnTruncatedPaper.matVecMul_one]
      rw [hx, hy]

/-- Left-right inversion of the sandwich matrix preserves the balanced
tensor space: `tensorLR U V` carries `T(F_{UPV})` onto `T(F_P)`. -/
lemma map_TFP_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map (MunnTruncatedPaper.tensorLR (F := F) U V).toLinearMap
      (Munn.TFP (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      Munn.TFP (F := F) P := by
  apply le_antisymm
  · -- Inclusion: every generator maps into `T(F_P)`.
    rw [Submodule.map_le_iff_le_comap]
    intro t ht
    exact tensorLR_mem_TFP_lr (F := F) U V P ht
  · -- Reverse inclusion: apply the same map with `(U⁻¹,V⁻¹)` to the inverse.
    intro t ht
    refine ⟨(MunnTruncatedPaper.tensorLR (F := F) U V).symm t, ?_, ?_⟩
    · rw [tensorLR_symm (F := F) U V]
      -- `U⁻¹ (UPV) V⁻¹ = P`.
      have hc : (((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
          (((U : Matrix (Fin n) (Fin n) B) * P) *
            (V : Matrix (Fin n) (Fin n) B))) *
          ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = P := by
        have hU : (((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
            (U : Matrix (Fin n) (Fin n) B)) = 1 := Units.inv_mul U
        have hV : ((V : Matrix (Fin n) (Fin n) B) *
            ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)) = 1 := Units.mul_inv V
        calc (((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
              (((U : Matrix (Fin n) (Fin n) B) * P) *
                (V : Matrix (Fin n) (Fin n) B))) *
              ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)
            = ((((U⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) *
                (U : Matrix (Fin n) (Fin n) B)) * P) *
                ((V : Matrix (Fin n) (Fin n) B) *
                  ((V⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B)) := by
                simp only [Matrix.mul_assoc]
          _ = (1 * P) * 1 := by rw [hU, hV]
          _ = P := by simp only [Matrix.one_mul, Matrix.mul_one]
      have hstep := tensorLR_mem_TFP_lr (F := F) U⁻¹ V⁻¹
        (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))
        (t := t) (by rw [hc]; exact ht)
      exact hstep
    · exact LinearEquiv.apply_symm_apply
        (MunnTruncatedPaper.tensorLR (F := F) U V) t

/-- Left-right equivalence preserves the dimension of the balanced tensor
space `T(F_P)`. -/
lemma finrank_TFP_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(Munn.TFP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      Module.finrank F ↥(Munn.TFP (F := F) P) := by
  rw [← map_TFP_lr (F := F) U V P]
  exact (MunnTruncatedPaper.finrank_submodule_map_equiv (F := F)
    (MunnTruncatedPaper.tensorLR (F := F) U V)
    (Munn.TFP (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) *
        (V : Matrix (Fin n) (Fin n) B)))).symm

/-- Left-right equivalence preserves zero-product balancedness of the reduced
Munn bilinear map. -/
lemma isMunnZPB_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Munn.IsMunnZPB (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B)) ↔
      Munn.IsMunnZPB (F := F) P :=
  -- Both sides are the bilinear zero-product balancedness predicate of `MunnB`.
  (lr_equivalence_zpb (F := F) U V P).symm

/-- Left-right equivalence preserves the reduced defect `δ(B,P)`. -/
lemma defect_lr [FiniteDimensional F B] (U V : GL (Fin n) B)
    (P : Matrix (Fin n) (Fin n) B) :
    Munn.defect (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B)) =
      Munn.defect (F := F) P := by
  unfold Munn.defect
  rw [MunnTruncatedPaper.finrank_ker_tensorFP_lr (F := F) U V P,
    MunnTruncatedPaper.finrank_Z2FP_lr (F := F) U V P]

/-- Left-right equivalence preserves the dimension of the ambient balanced
tensor space `T(A)` of the Munn algebra. -/
lemma finrank_TA_lr [FiniteDimensional F B] (U V : GL (Fin n) B)
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(Munn.TA (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      Module.finrank F ↥(Munn.TA (F := F) P) := by
  rw [Munn.finrank_TA (F := F), Munn.finrank_TA (F := F),
    finrank_TFP_lr (F := F) U V P]

/-- Left-right equivalence preserves the dimension of the ambient zero-product
tensor space `Z₂(A)` of the Munn algebra. -/
lemma finrank_Z2A_lr [FiniteDimensional F B] (U V : GL (Fin n) B)
    (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(Munn.Z2A (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      Module.finrank F ↥(Munn.Z2A (F := F) P) := by
  rw [Munn.finrank_Z2A (F := F), Munn.finrank_Z2A (F := F),
    MunnTruncatedPaper.finrank_Z2FP_lr (F := F) U V P]

end LRInvariance

end MunnB
end Zpd

namespace Zpd
namespace MunnPaper

section DivisionNormalForm

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] {N : ℕ}

/-! ## Elementary shears sending a vector to a coordinate vector -/

/-- The auxiliary nilpotent matrix with entries `u a` in column `i0`, outside
row `i0`. -/
def shearC (u : Fin N → D) (i0 : Fin N) : Matrix (Fin N) (Fin N) D :=
  fun a b => if b = i0 ∧ a ≠ i0 then u a else 0

/-- Entry formula for `shearC`. -/
@[simp] lemma shearC_apply (u : Fin N → D) (i0 a b : Fin N) :
    shearC u i0 a b = if b = i0 ∧ a ≠ i0 then u a else 0 := rfl

/-- The row shear `1 - shearC u i0`. -/
def shearMat (u : Fin N → D) (i0 : Fin N) : Matrix (Fin N) (Fin N) D :=
  1 - shearC u i0

/-- The inverse row shear `1 + shearC u i0`. -/
def shearMatInv (u : Fin N → D) (i0 : Fin N) : Matrix (Fin N) (Fin N) D :=
  1 + shearC u i0

/-- The auxiliary matrix `shearC` is square-zero. -/
lemma shearC_mul_self (u : Fin N → D) (i0 : Fin N) :
    shearC u i0 * shearC u i0 = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x = i0
  · -- Column `i0` of the second factor vanishes in row `i0`.
    rw [hx]
    have h2 : shearC u i0 i0 b = 0 := by
      have hfalse : ¬ (b = i0 ∧ i0 ≠ i0) := fun h => h.2 rfl
      simp only [shearC_apply, hfalse, ite_false]
    rw [h2, mul_zero]
  · -- Row `x ≠ i0` of the first factor has zero `x`-entry.
    have h1 : shearC u i0 a x = 0 := by
      have hfalse : ¬ (x = i0 ∧ a ≠ i0) := fun h => hx h.1
      simp only [shearC_apply, hfalse, ite_false]
    rw [h1, zero_mul]

/-- `(1 - C)(1 + C) = 1` for the square-zero `C = shearC`. -/
lemma shearMat_mul_inv (u : Fin N → D) (i0 : Fin N) :
    shearMat u i0 * shearMatInv u i0 = 1 := by
  have hC := shearC_mul_self u i0
  calc shearMat u i0 * shearMatInv u i0
      = (1 - shearC u i0) * (1 + shearC u i0) := rfl
    _ = 1 * (1 + shearC u i0) - shearC u i0 * (1 + shearC u i0) := by
        rw [Matrix.sub_mul]
    _ = (1 + shearC u i0) - (shearC u i0 * 1 + shearC u i0 * shearC u i0) := by
        rw [Matrix.one_mul, Matrix.mul_add]
    _ = (1 + shearC u i0) - shearC u i0 := by
        rw [Matrix.mul_one, hC, add_zero]
    _ = 1 := by rw [add_sub_cancel_right]

/-- `(1 + C)(1 - C) = 1` for the square-zero `C = shearC`. -/
lemma shearMatInv_mul (u : Fin N → D) (i0 : Fin N) :
    shearMatInv u i0 * shearMat u i0 = 1 := by
  have hC := shearC_mul_self u i0
  calc shearMatInv u i0 * shearMat u i0
      = (1 + shearC u i0) * (1 - shearC u i0) := rfl
    _ = 1 * (1 - shearC u i0) + shearC u i0 * (1 - shearC u i0) := by
        rw [Matrix.add_mul]
    _ = (1 - shearC u i0) + (shearC u i0 * 1 - shearC u i0 * shearC u i0) := by
        rw [Matrix.one_mul, Matrix.mul_sub]
    _ = (1 - shearC u i0) + shearC u i0 := by
        rw [Matrix.mul_one, hC, sub_zero]
    _ = 1 := by rw [sub_add_cancel]

/-- The shear matrix as an invertible matrix over `D`. -/
noncomputable def shearGL (u : Fin N → D) (i0 : Fin N) : GL (Fin N) D :=
  ⟨shearMat u i0, shearMatInv u i0, shearMat_mul_inv u i0, shearMatInv_mul u i0⟩

/-- The shear sends a vector with pivot `u i0 = 1` to the coordinate vector
`e_{i0}`. -/
lemma shearMat_mulVec (u : Fin N → D) (i0 : Fin N) (hu : u i0 = 1) :
    (shearMat u i0).mulVec u = Pi.single i0 1 := by
  -- Compute the action of `C`.
  have hC : (shearC u i0).mulVec u =
      fun a => if a = i0 then 0 else u a := by
    funext a
    change (∑ x : Fin N, shearC u i0 a x * u x) =
      (if a = i0 then 0 else u a)
    by_cases ha : a = i0
    · rw [ha]
      simp only [ite_true]
      apply Finset.sum_eq_zero
      intro x _
      have hfalse : ¬ (x = i0 ∧ i0 ≠ i0) := fun h => h.2 rfl
      simp only [shearC_apply, hfalse, ite_false, zero_mul]
    · rw [ite_eq_right ha]
      have hterm : ∀ x : Fin N,
          shearC u i0 a x * u x =
            if x = i0 then u a * u i0 else 0 := by
        intro x
        by_cases hx : x = i0
        · rw [hx]
          simp only [shearC_apply, true_and]
          rw [ite_eq_left ha]
          simp only [ite_true]
        · have hcond : ¬ (x = i0 ∧ a ≠ i0) := fun h => hx h.1
          simp only [shearC_apply, hcond, ite_false, zero_mul, ite_eq_right hx]
      simp_rw [hterm]
      rw [Finset.sum_eq_single i0]
      · simp only [ite_true]
        rw [hu, mul_one]
      · intro x _ hx
        rw [ite_eq_right hx]
      · intro h
        exact absurd (Finset.mem_univ i0) h
  -- Subtract `C u` from `u`.
  rw [shearMat, Matrix.sub_mulVec, Matrix.one_mulVec, hC]
  funext a
  simp only [Pi.sub_apply, Pi.single_apply]
  by_cases ha : a = i0
  · rw [ha]
    simp only [ite_true, sub_zero, hu]
  · simp only [ha, ite_false, sub_self]

/-- Existence of an invertible shear sending a vector with a pivot `1` to a
coordinate vector. -/
lemma exists_gl_mulVec_eq_single (u : Fin N → D) (i0 : Fin N) (hu : u i0 = 1) :
    ∃ U : GL (Fin N) D,
      (U : Matrix (Fin N) (Fin N) D).mulVec u = Pi.single i0 1 :=
  ⟨shearGL u i0, shearMat_mulVec u i0 hu⟩

/-! ## Row shears sending a row vector to a coordinate vector -/

/-- The auxiliary square-zero matrix for the row sweep: its only possible
nonzero entries are in row `j0` and outside column `j0`. -/
def sweepC (v : Fin N → D) (j0 : Fin N) : Matrix (Fin N) (Fin N) D :=
  fun k j => if k = j0 ∧ j ≠ j0 then -((v j0)⁻¹ * v j) else 0

/-- Entry formula for `sweepC`. -/
@[simp] lemma sweepC_apply (v : Fin N → D) (j0 k j : Fin N) :
    sweepC v j0 k j = if k = j0 ∧ j ≠ j0 then -((v j0)⁻¹ * v j) else 0 := rfl

/-- `sweepC` is square-zero. -/
lemma sweepC_mul_self (v : Fin N → D) (j0 : Fin N) :
    sweepC v j0 * sweepC v j0 = 0 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : m = j0
  · -- When `m = j0`, the first factor's `(k, m)`-entry is zero.
    have h1 : sweepC v j0 k m = 0 := by
      have hfalse : ¬ (k = j0 ∧ m ≠ j0) := fun h => h.2 hm
      simp only [sweepC_apply, hfalse, ite_false]
    rw [h1, zero_mul]
  · -- When `m ≠ j0`, the second factor's `(m, l)`-entry is zero.
    have h2 : sweepC v j0 m l = 0 := by
      have hfalse : ¬ (m = j0 ∧ l ≠ j0) := fun h => hm h.1
      simp only [sweepC_apply, hfalse, ite_false]
    rw [h2, mul_zero]

/-- Diagonal matrix with `(v j0)⁻¹` at position `j0` and `1` elsewhere. -/
noncomputable def diagSmall (v : Fin N → D) (j0 : Fin N) :
    Matrix (Fin N) (Fin N) D :=
  Matrix.diagonal (fun j => if j = j0 then (v j0)⁻¹ else 1)

/-- Diagonal matrix with `v j0` at position `j0` and `1` elsewhere. -/
noncomputable def diagBig (v : Fin N → D) (j0 : Fin N) :
    Matrix (Fin N) (Fin N) D :=
  Matrix.diagonal (fun j => if j = j0 then v j0 else 1)

/-- `diagSmall * diagBig = 1`. -/
lemma diagSmall_mul_diagBig (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    diagSmall v j0 * diagBig v j0 = 1 := by
  rw [diagSmall, diagBig, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  by_cases hj : j = j0
  · rw [hj]
    simp only [ite_true, inv_mul_cancel₀ hv]
  · simp only [hj, ite_false, mul_one]

/-- `diagBig * diagSmall = 1`. -/
lemma diagBig_mul_diagSmall (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    diagBig v j0 * diagSmall v j0 = 1 := by
  rw [diagSmall, diagBig, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  by_cases hj : j = j0
  · rw [hj]
    simp only [ite_true, mul_inv_cancel₀ hv]
  · simp only [hj, ite_false, mul_one]

/-- The row sweep `(1 + sweepC) diagSmall`. -/
noncomputable def rowSweepMat (v : Fin N → D) (j0 : Fin N) :
    Matrix (Fin N) (Fin N) D :=
  (1 + sweepC v j0) * diagSmall v j0

/-- The inverse row sweep `diagBig (1 - sweepC)`. -/
noncomputable def rowSweepMatInv (v : Fin N → D) (j0 : Fin N) :
    Matrix (Fin N) (Fin N) D :=
  diagBig v j0 * (1 - sweepC v j0)

/-- `rowSweepMat * rowSweepMatInv = 1`. -/
lemma rowSweepMat_mul_inv (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    rowSweepMat v j0 * rowSweepMatInv v j0 = 1 := by
  have hC := sweepC_mul_self v j0
  have hL2 : (1 + sweepC v j0) * (1 - sweepC v j0) = 1 := by
    calc (1 + sweepC v j0) * (1 - sweepC v j0)
        = 1 * (1 - sweepC v j0) +
            sweepC v j0 * (1 - sweepC v j0) := by rw [Matrix.add_mul]
      _ = (1 - sweepC v j0) +
            (sweepC v j0 * 1 - sweepC v j0 * sweepC v j0) := by
          rw [Matrix.one_mul, Matrix.mul_sub]
      _ = (1 - sweepC v j0) + sweepC v j0 := by
          rw [Matrix.mul_one, hC, sub_zero]
      _ = 1 := by rw [sub_add_cancel]
  have hD := diagSmall_mul_diagBig v j0 hv
  calc rowSweepMat v j0 * rowSweepMatInv v j0
      = (1 + sweepC v j0) *
          (diagSmall v j0 * (diagBig v j0 * (1 - sweepC v j0))) := by
        simp only [rowSweepMat, rowSweepMatInv, Matrix.mul_assoc]
    _ = (1 + sweepC v j0) *
          ((diagSmall v j0 * diagBig v j0) * (1 - sweepC v j0)) := by
        rw [← Matrix.mul_assoc (diagSmall v j0) (diagBig v j0)
          (1 - sweepC v j0)]
    _ = (1 + sweepC v j0) * (1 * (1 - sweepC v j0)) := by rw [hD]
    _ = (1 + sweepC v j0) * (1 - sweepC v j0) := by rw [Matrix.one_mul]
    _ = 1 := hL2

/-- `rowSweepMatInv * rowSweepMat = 1`. -/
lemma rowSweepMatInv_mul (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    rowSweepMatInv v j0 * rowSweepMat v j0 = 1 := by
  have hC := sweepC_mul_self v j0
  have hL2 : (1 - sweepC v j0) * (1 + sweepC v j0) = 1 := by
    calc (1 - sweepC v j0) * (1 + sweepC v j0)
        = 1 * (1 + sweepC v j0) -
            sweepC v j0 * (1 + sweepC v j0) := by rw [Matrix.sub_mul]
      _ = (1 + sweepC v j0) -
            (sweepC v j0 * 1 + sweepC v j0 * sweepC v j0) := by
          rw [Matrix.one_mul, Matrix.mul_add]
      _ = (1 + sweepC v j0) - sweepC v j0 := by
          rw [Matrix.mul_one, hC, add_zero]
      _ = 1 := by rw [add_sub_cancel_right]
  have hD := diagBig_mul_diagSmall v j0 hv
  calc rowSweepMatInv v j0 * rowSweepMat v j0
      = diagBig v j0 *
          ((1 - sweepC v j0) * ((1 + sweepC v j0) * diagSmall v j0)) := by
        simp only [rowSweepMat, rowSweepMatInv, Matrix.mul_assoc]
    _ = diagBig v j0 *
          (((1 - sweepC v j0) * (1 + sweepC v j0)) * diagSmall v j0) := by
        rw [← Matrix.mul_assoc (1 - sweepC v j0) (1 + sweepC v j0)
          (diagSmall v j0)]
    _ = diagBig v j0 * (1 * diagSmall v j0) := by rw [hL2]
    _ = diagBig v j0 * diagSmall v j0 := by rw [Matrix.one_mul]
    _ = 1 := hD

/-- The row sweep as an invertible matrix over `D`. -/
noncomputable def rowSweepGL (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    GL (Fin N) D :=
  ⟨rowSweepMat v j0, rowSweepMatInv v j0,
    rowSweepMat_mul_inv v j0 hv, rowSweepMatInv_mul v j0 hv⟩

/-- The row sweep sends a row vector with nonzero `j0`-entry to the coordinate
row vector `e_{j0}`. -/
lemma rowSweepMat_vecMul (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    Matrix.vecMul v (rowSweepMat v j0) = Pi.single j0 1 := by
  -- Compute `v *ᵥ C`.
  have hC : Matrix.vecMul v (sweepC v j0) =
      fun j => if j = j0 then 0 else - v j := by
    funext j
    change (∑ k : Fin N, v k * sweepC v j0 k j) =
      (if j = j0 then 0 else - v j)
    by_cases hj : j = j0
    · rw [hj]
      simp only [ite_true]
      apply Finset.sum_eq_zero
      intro k _
      have hfalse : ¬ (k = j0 ∧ j0 ≠ j0) := fun h => h.2 rfl
      simp only [sweepC_apply, hfalse, ite_false, mul_zero]
    · rw [ite_eq_right hj]
      have hterm : ∀ k : Fin N,
          v k * sweepC v j0 k j =
            if k = j0 then v j0 * (-((v j0)⁻¹ * v j)) else 0 := by
        intro k
        by_cases hk : k = j0
        · rw [hk]
          simp only [sweepC_apply, true_and]
          rw [ite_eq_left hj]
          simp only [ite_true]
        · have hcond : ¬ (k = j0 ∧ j ≠ j0) := fun h => hk h.1
          simp only [sweepC_apply, hcond, ite_false, mul_zero, ite_eq_right hk]
      simp_rw [hterm]
      rw [Finset.sum_eq_single j0]
      · simp only [ite_true]
        -- `v j0 * (-((v j0)⁻¹ * v j)) = -v j`.
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
      · intro k _ hk
        rw [ite_eq_right hk]
      · intro h
        exact absurd (Finset.mem_univ j0) h
  -- Combine `v (1 + C) = v + v C` with the diagonal scaling.
  have hL : Matrix.vecMul v (1 + sweepC v j0) =
      fun j => if j = j0 then v j0 else 0 := by
    rw [Matrix.vecMul_add, Matrix.vecMul_one, hC]
    funext j
    rw [Pi.add_apply]
    by_cases hj : j = j0
    · rw [hj]
      simp only [ite_true, add_zero]
    · simp only [hj, ite_false, add_neg_cancel]
  rw [rowSweepMat, ← Matrix.vecMul_vecMul, hL]
  funext j
  rw [diagSmall, Matrix.vecMul_diagonal, Pi.single_apply]
  by_cases hj : j = j0
  · rw [hj]
    simp only [ite_true, mul_inv_cancel₀ hv]
  · simp only [hj, ite_false, zero_mul]

/-- Existence of an invertible row sweep sending a row vector with nonzero
`j0`-entry to a coordinate row vector. -/
lemma exists_gl_vecMul_eq_single (v : Fin N → D) (j0 : Fin N) (hv : v j0 ≠ 0) :
    ∃ V : GL (Fin N) D,
      Matrix.vecMul v (V : Matrix (Fin N) (Fin N) D) = Pi.single j0 1 :=
  ⟨rowSweepGL v j0 hv, rowSweepMat_vecMul v j0 hv⟩

end DivisionNormalForm

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section RankOneCriterion

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] {N : ℕ}

/-- The entry formula for an outer product matrix. -/
lemma outerColRow_apply (u v : Fin N → D) (i j : Fin N) :
    outerColRow u v i j = u i * v j := rfl

/-- Multiplication by an outer product on both sides factors through the
column action of `U` and the row action of `V`. -/
lemma mul_outerColRow_mul_apply (U V : Matrix (Fin N) (Fin N) D)
    (u v : Fin N → D) (a b : Fin N) :
    (U * outerColRow u v * V) a b =
      (U.mulVec u) a * (Matrix.vecMul v V) b := by
  calc (U * outerColRow u v * V) a b
      = ∑ k : Fin N, ∑ l : Fin N,
          (U a l * u l) * (v k * V k b) := by
        simp only [Matrix.mul_apply, outerColRow_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        simp only [mul_assoc]
    _ = (∑ l : Fin N, U a l * u l) *
          (∑ k : Fin N, v k * V k b) := by
        rw [Finset.sum_mul_sum]
        rw [Finset.sum_comm]
    _ = (U.mulVec u) a * (Matrix.vecMul v V) b := rfl

/-- Left-right multiplication of an outer product by invertible matrices
sending `u ↦ e_{i0}` and `v ↦ e_{j0}` produces the matrix unit `E_{i0 j0}`. -/
lemma mul_outerColRow_eq_single (U V : Matrix (Fin N) (Fin N) D)
    (u v : Fin N → D) (i0 j0 : Fin N)
    (hu : U.mulVec u = Pi.single i0 1) (hv : Matrix.vecMul v V = Pi.single j0 1) :
    U * outerColRow u v * V = Matrix.single i0 j0 (1 : D) := by
  ext a b
  rw [mul_outerColRow_mul_apply, hu, hv, Matrix.single_apply, Pi.single_apply,
    Pi.single_apply]
  by_cases ha : a = i0
  · rw [ha]
    by_cases hb : b = j0
    · rw [hb]
      rw [ite_eq_left (rfl : i0 = i0), ite_eq_left (rfl : j0 = j0),
        ite_eq_left (show i0 = i0 ∧ j0 = j0 from ⟨rfl, rfl⟩), mul_one]
    · have hjb : ¬ j0 = b := fun h => hb h.symm
      have hR : ¬ (i0 = i0 ∧ j0 = b) := fun h => hjb h.2
      rw [ite_eq_right hb, ite_eq_right hR]
      simp only [mul_zero]
  · have hia : ¬ i0 = a := fun h => ha h.symm
    have hR : ¬ (i0 = a ∧ j0 = b) := fun h => hia h.1
    rw [ite_eq_right ha, ite_eq_right hR]
    simp only [zero_mul]

/-- Left-right normal form of a `D`-rank-one matrix over a division ring:
there are invertible matrices `U,V` and indices `i0,j0` with
`U M V = E_{i0 j0}`. -/
theorem exists_gl_eq_single_of_rank_one (M : Matrix (Fin N) (Fin N) D)
    (hrank : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      Module.finrank F D) :
    ∃ (i0 j0 : Fin N) (U V : GL (Fin N) D),
      (U : Matrix (Fin N) (Fin N) D) * M * (V : Matrix (Fin N) (Fin N) D) =
        Matrix.single i0 j0 (1 : D) := by
  have hrank1 : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      1 * Module.finrank F D := by
    rw [Nat.one_mul]
    exact hrank
  obtain ⟨u, v, ρ, κ, hpivU, htriU, hpivV, htriV, hfac, hzrow, hzcol⟩ :=
    exists_echelon_factorization (F := F) (N := N) 1 M hrank1
  let u0 : Fin N → D := u 0
  let v0 : Fin N → D := v 0
  let i0 : Fin N := ρ 0
  let j0 : Fin N := κ 0
  have hu : u0 i0 = 1 := hpivU 0
  have hv : v0 j0 ≠ 0 := hpivV 0
  have hMfac : M = outerColRow u0 v0 := by
    ext i j
    rw [hfac i j, Fin.sum_univ_one]
    rfl
  obtain ⟨U, hU⟩ :=
    (show ∃ U : GL (Fin N) D,
      (U : Matrix (Fin N) (Fin N) D).mulVec u0 = Pi.single i0 1 from
        exists_gl_mulVec_eq_single u0 i0 hu)
  obtain ⟨V, hV⟩ :=
    (show ∃ V : GL (Fin N) D,
      Matrix.vecMul v0 (V : Matrix (Fin N) (Fin N) D) = Pi.single j0 1 from
        exists_gl_vecMul_eq_single v0 j0 hv)
  refine ⟨i0, j0, U, V, ?_⟩
  rw [hMfac]
  exact mul_outerColRow_eq_single U V u0 v0 i0 j0 hU hV

/-- A `D`-rank-one matrix over a division ring is left-right equivalent to a
matrix unit. -/
theorem exists_gl_eq_matrixUnit_of_rank_one (M : Matrix (Fin N) (Fin N) D)
    (hrank : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      Module.finrank F D) :
    ∃ (i0 j0 : Fin N) (U V : GL (Fin N) D),
      (U : Matrix (Fin N) (Fin N) D) * M * (V : Matrix (Fin N) (Fin N) D) =
        Matrix.single i0 j0 (1 : D) :=
  exists_gl_eq_single_of_rank_one (F := F) M hrank

/-- The reduced Munn algebra `M(D,M)` of a rank-one matrix over a division
ring is zero product determined exactly when `D = F`. -/
theorem rank_one_isMunnZPD_iff (M : Matrix (Fin N) (Fin N) D)
    (hrank : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      Module.finrank F D) :
    Munn.IsMunnZPD (F := F) M ↔ Module.finrank F D = 1 := by
  obtain ⟨i0, j0, U, V, hUV⟩ :=
    exists_gl_eq_single_of_rank_one (F := F) M hrank
  -- Left-right invariance reduces to the matrix unit.
  have hlr : Munn.IsMunnZPD (F := F) M ↔
      Munn.IsMunnZPD (F := F)
        (((U : Matrix (Fin N) (Fin N) D) * M) *
          (V : Matrix (Fin N) (Fin N) D)) :=
    Zpd.MunnB.lr_equivalence_zpd (F := F) (B := D) (n := N) U V M
  rw [hlr, hUV]
  -- The Munn algebra of a matrix unit is zpd iff the coefficient ring is zpd.
  have hsingle : Munn.IsMunnZPD (F := F)
        (B := D) (n := N) (Matrix.single i0 j0 (1 : D)) ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := D) :=
    Zpd.MunnB.single_entry_unit_zpd_iff (F := F) (B := D) (n := N) i0 j0
  rw [hsingle]
  exact division_isZPDAlgebra_iff_finrank_eq_one (F := F) (D := D)

/-- The reduced Munn algebra `M(D,M)` of a rank-one matrix over a division
ring is zero-product balanced exactly when `D = F`. -/
theorem rank_one_isMunnZPB_iff (M : Matrix (Fin N) (Fin N) D)
    (hrank : Module.finrank F (LinearMap.range (mulVecLinF (F := F) M)) =
      Module.finrank F D) :
    Munn.IsMunnZPB (F := F) M ↔ Module.finrank F D = 1 := by
  obtain ⟨i0, j0, U, V, hUV⟩ :=
    exists_gl_eq_single_of_rank_one (F := F) M hrank
  -- Left-right invariance reduces to the matrix unit.
  have hlr : Munn.IsMunnZPB (F := F) M ↔
      Munn.IsMunnZPB (F := F)
        (((U : Matrix (Fin N) (Fin N) D) * M) *
          (V : Matrix (Fin N) (Fin N) D)) :=
    (Zpd.MunnB.isMunnZPB_lr (F := F) (B := D) (n := N) U V M).symm
  rw [hlr, hUV]
  -- The Munn algebra of a matrix unit is zpb iff the coefficient ring is zpb.
  have hsingle : Munn.IsMunnZPB (F := F)
        (B := D) (n := N) (Matrix.single i0 j0 (1 : D)) ↔
      Research.Zpd.IsZeroProductBalanced (K := F) (A := D) :=
    Zpd.MunnB.single_entry_unit_zpb_iff (F := F) (B := D) (n := N) i0 j0
  rw [hsingle]
  rw [← Research.Zpd.isZPD_iff_isZeroProductBalanced_of_unital (K := F) (A := D)]
  exact division_isZPDAlgebra_iff_finrank_eq_one (F := F) (D := D)

/-- In the block-identification setting: if the block matrix `\widehat P` over
a division algebra `D` has `D`-rank one, the reduced Munn algebra over `D` is
zpd iff `D = F`. -/
theorem blockRankOne_isMunnZPD_iff {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (h1 : blockRankOne (F := F) P) :
    Munn.IsMunnZPD (F := F) (B := D) (n := n * k) (blockMatrixFin P) ↔
      Module.finrank F D = 1 :=
  rank_one_isMunnZPD_iff (F := F) (N := n * k) (blockMatrixFin P) h1

/-- In the block-identification setting: if the block matrix `\widehat P` over
a division algebra `D` has `D`-rank one, the reduced Munn algebra over `D` is
zpb iff `D = F`. -/
theorem blockRankOne_isMunnZPB_iff {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (h1 : blockRankOne (F := F) P) :
    Munn.IsMunnZPB (F := F) (B := D) (n := n * k) (blockMatrixFin P) ↔
      Module.finrank F D = 1 :=
  rank_one_isMunnZPB_iff (F := F) (N := n * k) (blockMatrixFin P) h1

end RankOneCriterion

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section BlockZPB

variable {F : Type*} [Field F] {B : Type*} [Ring B] [Algebra F B] {n : ℕ}

/-- The reduced Munn zero-product-determined predicate agrees with zero product
determination of the Munn algebra `M(B,P)`. -/
lemma isMunnZPD_iff_isZPDAlgebra_MunnAlg (P : Matrix (Fin n) (Fin n) B) :
    Munn.IsMunnZPD (F := F) P ↔
      Research.Zpd.IsZPDAlgebra (K := F) (A := MunnPaperM.MunnAlg F B n P) :=
  Iff.rfl

end BlockZPB

section BlockIdentificationZPB

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] {n k : ℕ}

/-- The block identification `M(M_k(D),P) ≃ M(D,\widehat P)` preserves
zero-product balancedness. -/
lemma blockMunn_isZPB_iff
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) :
    Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P) ↔
      Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P)) := by
  -- Bridge the two formulations of zero-product balancedness for bilinear maps.
  have h1 : Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P) ↔
      MunnPaperB.IsZPBBilin (F := F)
        (Research.Zpd.mulBilin (K := F)
          (A := MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P)) :=
    Iff.rfl
  have h2 : Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P)) ↔
      MunnPaperB.IsZPBBilin (F := F)
        (Research.Zpd.mulBilin (K := F)
          (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P))) :=
    Iff.rfl
  rw [h1, h2]
  refine MunnPaperB.isZPBBilin_congr_equiv (F := F)
    (blockMunnLinearEquiv (F := F) P)
    (Research.Zpd.mulBilin (K := F)
      (A := MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P))
    (Research.Zpd.mulBilin (K := F)
      (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P))) ?_
  intro X Y
  exact (blockMunnLinearEquiv_mul (F := F) P X Y).symm

/-- A rank-one block over a division algebra yields a zero-product balanced
Munn algebra exactly when the division algebra is the base field. -/
theorem blockRankOne_isZeroProductBalanced_iff
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (h1 : blockRankOne (F := F) P) :
    Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P) ↔
      Module.finrank F D = 1 := by
  rw [blockMunn_isZPB_iff (F := F) P]
  -- Bridge to the reduced Munn bilinear predicate on `blockMatrixFin P`.
  have hM : Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P)) ↔
      Munn.IsMunnZPB (F := F) (B := D) (n := n * k) (blockMatrixFin P) := by
    -- Both sides are zero-product balancedness of the multiplication map.
    have hA : Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P)) ↔
      MunnPaperB.IsZPBBilin (F := F)
        (Research.Zpd.mulBilin (K := F)
          (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P))) :=
      Iff.rfl
    have hB : Munn.IsMunnZPB (F := F) (B := D) (n := n * k)
        (blockMatrixFin P) ↔
      MunnPaperB.IsZPBBilin (F := F)
        (Research.Zpd.mulBilin (K := F)
          (A := MunnPaperM.MunnAlg F D (n * k) (blockMatrixFin P))) :=
      Iff.rfl
    rw [hA, hB]
  rw [hM]
  exact blockRankOne_isMunnZPB_iff (F := F) P h1

/-- Failure form: a rank-one block over a division algebra with `dim_F D ≠ 1`
gives a Munn algebra that is not zero-product balanced. -/
theorem blockRankOne_not_isZeroProductBalanced_of_finrank_ne_one
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (h1 : blockRankOne (F := F) P) (hd : Module.finrank F D ≠ 1) :
    ¬ Research.Zpd.IsZeroProductBalanced (K := F)
        (A := MunnPaperM.MunnAlg F (Matrix (Fin k) (Fin k) D) n P) := by
  rw [blockRankOne_isZeroProductBalanced_iff (F := F) P h1]
  exact hd

end BlockIdentificationZPB

end MunnPaper
end Zpd

namespace Zpd
namespace MunnPaper

section SandBridge

variable {F : Type*} [Field F] {B : Type*} [Ring B] [Algebra F B] {n : ℕ}

/-- The Block-A sandwich bilinear form agrees with `Munn.FP`. -/
lemma sandwich_eq_FP (P : Matrix (Fin n) (Fin n) B) :
    MunnPaperM.sandwich (F := F) P = Munn.FP (F := F) P := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [MunnPaperM.sandwich_apply, Munn.FP_apply, Finset.sum_comm]

/-- The Block-A zero-product tensor space agrees with `Munn.Z2FP`. -/
lemma Z2Sand_eq_Z2FP (P : Matrix (Fin n) (Fin n) B) :
    MunnPaperM.Z2Sand (F := F) P = Munn.Z2FP (F := F) P := by
  unfold MunnPaperM.Z2Sand Munn.Z2FP
  rw [sandwich_eq_FP (F := F) P]

/-- The Block-A linearized sandwich map agrees with `Munn.tensorFP`. -/
lemma sandwichLin_eq_tensorFP (P : Matrix (Fin n) (Fin n) B) :
    MunnPaperM.sandwichLin (F := F) P = Munn.tensorFP (F := F) P := by
  apply TensorProduct.ext'
  intro x y
  rw [MunnPaperM.sandwichLin_tmul, Munn.tensorFP_tmul, sandwich_eq_FP (F := F) P]

/-- The block row action agrees with `Munn.rowMul`. -/
lemma rowMul_eq_Munn_rowMul (x : Munn.V B n) (M : Matrix (Fin n) (Fin n) B) :
    MunnPaperM.rowMul x M = Munn.rowMul x M := rfl

/-- The block column action agrees with `Munn.matVecMul`. -/
lemma colMul_eq_Munn_matVecMul (M : Matrix (Fin n) (Fin n) B) (v : Munn.V B n) :
    MunnPaperM.colMul M v = Munn.matVecMul M v := rfl

/-- Applying `Y` after `P` as column actions is `Y * P` as a matrix action. -/
lemma colMul_colMul_eq_matVecMul (Y P : Matrix (Fin n) (Fin n) B)
    (v : Munn.V B n) :
    MunnPaperM.colMul Y (MunnPaperM.colMul P v) = Munn.matVecMul (Y * P) v := by
  funext j
  rw [colMul_eq_Munn_matVecMul Y (MunnPaperM.colMul P v),
    colMul_eq_Munn_matVecMul P v]
  simp only [Munn.matVecMul, Matrix.mul_apply]
  calc ∑ k : Fin n, Y j k * (∑ l : Fin n, P k l * v l)
      = ∑ k : Fin n, ∑ l : Fin n, (Y j k * P k l) * v l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_assoc]
    _ = ∑ l : Fin n, ∑ k : Fin n, (Y j k * P k l) * v l := Finset.sum_comm
    _ = ∑ l : Fin n, (∑ k : Fin n, Y j k * P k l) * v l := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul]

/-- The Block-A balanced tensor space agrees with `Munn.TFP`. -/
lemma TSand_eq_TFP (P : Matrix (Fin n) (Fin n) B) :
    MunnPaperM.TSand (F := F) P = Munn.TFP (F := F) P := by
  unfold MunnPaperM.TSand Munn.TFP
  congr 1
  ext t
  constructor
  · rintro ⟨u, v, Y, rfl⟩
    refine ⟨u, v, Y, ?_⟩
    rw [colMul_colMul_eq_matVecMul Y P v, rowMul_eq_Munn_rowMul,
      rowMul_eq_Munn_rowMul]
  · rintro ⟨u, v, Y, rfl⟩
    refine ⟨u, v, Y, ?_⟩
    rw [colMul_colMul_eq_matVecMul Y P v, rowMul_eq_Munn_rowMul,
      rowMul_eq_Munn_rowMul]

/-- Left-right equivalence preserves `Z₂(F_P)` in the Block-A vocabulary. -/
lemma map_Z2Sand_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map (MunnTruncatedPaper.tensorLR (F := F) U V).toLinearMap
      (MunnPaperM.Z2Sand (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      MunnPaperM.Z2Sand (F := F) P := by
  rw [Z2Sand_eq_Z2FP (F := F), Z2Sand_eq_Z2FP (F := F)]
  exact MunnTruncatedPaper.map_Z2FP_lr (F := F) U V P

/-- Left-right equivalence preserves `T(F_P)` in the Block-A vocabulary. -/
lemma map_TSand_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Submodule.map (MunnTruncatedPaper.tensorLR (F := F) U V).toLinearMap
      (MunnPaperM.TSand (F := F)
        (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      MunnPaperM.TSand (F := F) P := by
  rw [TSand_eq_TFP (F := F), TSand_eq_TFP (F := F)]
  exact MunnB.map_TFP_lr (F := F) U V P

/-- Left-right equivalence preserves the dimension of `Z₂(F_P)` in the
Block-A vocabulary. -/
lemma finrank_Z2Sand_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(MunnPaperM.Z2Sand (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      Module.finrank F ↥(MunnPaperM.Z2Sand (F := F) P) := by
  rw [Z2Sand_eq_Z2FP (F := F), Z2Sand_eq_Z2FP (F := F)]
  exact MunnTruncatedPaper.finrank_Z2FP_lr (F := F) U V P

/-- Left-right equivalence preserves the dimension of `T(F_P)` in the Block-A
vocabulary. -/
lemma finrank_TSand_lr (U V : GL (Fin n) B) (P : Matrix (Fin n) (Fin n) B) :
    Module.finrank F ↥(MunnPaperM.TSand (F := F)
      (((U : Matrix (Fin n) (Fin n) B) * P) * (V : Matrix (Fin n) (Fin n) B))) =
      Module.finrank F ↥(MunnPaperM.TSand (F := F) P) := by
  rw [TSand_eq_TFP (F := F), TSand_eq_TFP (F := F)]
  exact MunnB.finrank_TFP_lr (F := F) U V P

end SandBridge

end MunnPaper
end Zpd