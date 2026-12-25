import Research.Zpd.AffineRankMonomialNoBorder5

/-!
# Draft: no-border-hit hitting lemma over F2 (part 6: matrix coordinate equivalence)
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

lemma fin7_high_lt_two (j : Fin 7) (h : 5 ≤ j.val) : j.val - 5 < 2 := by
  have hlt : j.val < 7 := j.isLt
  have hle6 : j.val ≤ 6 := Nat.lt_succ_iff.mp hlt
  rcases Nat.lt_or_ge j.val 6 with hlt6 | hge6
  · have hval : j.val = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt6) h
    rw [hval]
    norm_num
  · have hval : j.val = 6 := Nat.le_antisymm hle6 hge6
    rw [hval]
    norm_num

def low5 (i : Fin 7) (h : i.val < 5) : Fin 5 :=
  ⟨i.val, h⟩

def high2 (i : Fin 7) (h : 5 ≤ i.val) : Fin 2 :=
  ⟨i.val - 5, fin7_high_lt_two i h⟩

lemma fin5to7_low5 (i : Fin 7) (h : i.val < 5) :
    fin5to7 (low5 i h) = i := Fin.ext rfl

lemma fin2to7_high2 (i : Fin 7) (h : 5 ≤ i.val) :
    fin2to7 (high2 i h) = i := by
  apply Fin.ext
  simp only [fin2to7_val, high2]
  exact Nat.sub_add_cancel h

/-- The `A` (top-right) block of a `7 × 7` matrix. -/
def blockA (M : Mat7 F2nb) : Mat52 F2nb :=
  fun i j => M (fin5to7 i) (fin2to7 j)

/-- The `B` (bottom-left) block of a `7 × 7` matrix. -/
def blockB (M : Mat7 F2nb) : Mat25 F2nb :=
  fun i j => M (fin2to7 i) (fin5to7 j)

/-- The `D` (bottom-right) block of a `7 × 7` matrix. -/
def blockD (M : Mat7 F2nb) : Mat2 F2nb :=
  fun i j => M (fin2to7 i) (fin2to7 j)

/-- The `7 × 7` border matrix with blocks `(A, B, D)`. -/
def toMat (x : Ucoord) : Mat7 F2nb :=
  fun i j =>
    if hi : i.val < 5 then
      if hj : j.val < 5 then 0
      else x.1 (low5 i hi) (high2 j (Nat.le_of_not_gt hj))
    else
      if hj : j.val < 5 then
        x.2.1 (high2 i (Nat.le_of_not_gt hi)) (low5 j hj)
      else
        x.2.2 (high2 i (Nat.le_of_not_gt hi)) (high2 j (Nat.le_of_not_gt hj))

lemma toMat_mem_borderU (x : Ucoord) : toMat x ∈ borderU F2nb := by
  rw [mem_borderU]
  intro i j
  unfold toMat
  have hi : (fin5to7 i).val < 5 := i.isLt
  have hj : (fin5to7 j).val < 5 := j.isLt
  rw [dif_pos hi]
  simp only [dif_pos hj]

lemma blockA_toMat (x : Ucoord) : blockA (toMat x) = x.1 := by
  ext i j
  change toMat x (fin5to7 i) (fin2to7 j) = x.1 i j
  unfold toMat
  have hi : (fin5to7 i).val < 5 := i.isLt
  have hj : ¬ (fin2to7 j).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt.mpr (Nat.le_add_left 5 j.val)
  rw [dif_pos hi]
  simp only [dif_neg hj]
  have h1 : low5 (fin5to7 i) hi = i := Fin.ext rfl
  have h2 : high2 (fin2to7 j) (Nat.le_of_not_gt hj) = j := by
    apply Fin.ext
    simp only [high2, fin2to7_val, Nat.add_sub_cancel]
  rw [h1, h2]

lemma blockB_toMat (x : Ucoord) : blockB (toMat x) = x.2.1 := by
  ext i j
  change toMat x (fin2to7 i) (fin5to7 j) = x.2.1 i j
  unfold toMat
  have hi : ¬ (fin2to7 i).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt.mpr (Nat.le_add_left 5 i.val)
  have hj : (fin5to7 j).val < 5 := j.isLt
  rw [dif_neg hi]
  simp only [dif_pos hj]
  have h1 : high2 (fin2to7 i) (Nat.le_of_not_gt hi) = i := by
    apply Fin.ext
    simp only [high2, fin2to7_val, Nat.add_sub_cancel]
  have h2 : low5 (fin5to7 j) hj = j := Fin.ext rfl
  rw [h1, h2]

lemma blockD_toMat (x : Ucoord) : blockD (toMat x) = x.2.2 := by
  ext i j
  change toMat x (fin2to7 i) (fin2to7 j) = x.2.2 i j
  unfold toMat
  have hi : ¬ (fin2to7 i).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt.mpr (Nat.le_add_left 5 i.val)
  have hj : ¬ (fin2to7 j).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt.mpr (Nat.le_add_left 5 j.val)
  rw [dif_neg hi]
  simp only [dif_neg hj]
  have h1 : high2 (fin2to7 i) (Nat.le_of_not_gt hi) = i := by
    apply Fin.ext
    simp only [high2, fin2to7_val, Nat.add_sub_cancel]
  have h2 : high2 (fin2to7 j) (Nat.le_of_not_gt hj) = j := by
    apply Fin.ext
    simp only [high2, fin2to7_val, Nat.add_sub_cancel]
  rw [h1, h2]

lemma toMat_of_blocks (M : Mat7 F2nb) (hM : M ∈ borderU F2nb) :
    toMat (blockA M, blockB M, blockD M) = M := by
  ext i j
  unfold toMat
  by_cases hi : i.val < 5
  · by_cases hj : j.val < 5
    · rw [dif_pos hi]
      simp only [dif_pos hj]
      change (0 : F2nb) = M i j
      have h1 : fin5to7 (low5 i hi) = i := fin5to7_low5 i hi
      have h2 : fin5to7 (low5 j hj) = j := fin5to7_low5 j hj
      have hzero := (mem_borderU M).mp hM (low5 i hi) (low5 j hj)
      rw [h1, h2] at hzero
      exact hzero.symm
    · rw [dif_pos hi]
      simp only [dif_neg hj]
      change M (fin5to7 (low5 i hi)) (fin2to7 (high2 j (Nat.le_of_not_gt hj))) = M i j
      have h1 : fin5to7 (low5 i hi) = i := fin5to7_low5 i hi
      have h2 : fin2to7 (high2 j (Nat.le_of_not_gt hj)) = j :=
        fin2to7_high2 j (Nat.le_of_not_gt hj)
      rw [h1, h2]
  · have hi5 : 5 ≤ i.val := Nat.le_of_not_gt hi
    by_cases hj : j.val < 5
    · rw [dif_neg hi]
      simp only [dif_pos hj]
      change M (fin2to7 (high2 i hi5)) (fin5to7 (low5 j hj)) = M i j
      have h1 : fin2to7 (high2 i hi5) = i := fin2to7_high2 i hi5
      have h2 : fin5to7 (low5 j hj) = j := fin5to7_low5 j hj
      rw [h1, h2]
    · have hj5 : 5 ≤ j.val := Nat.le_of_not_gt hj
      rw [dif_neg hi]
      simp only [dif_neg hj]
      change M (fin2to7 (high2 i hi5)) (fin2to7 (high2 j hj5)) = M i j
      have h1 : fin2to7 (high2 i hi5) = i := fin2to7_high2 i hi5
      have h2 : fin2to7 (high2 j hj5) = j := fin2to7_high2 j hj5
      rw [h1, h2]

/-- Linear map from coordinates to the border space. -/
def toMatLin : Ucoord →ₗ[F2nb] borderU F2nb where
  toFun x := ⟨toMat x, toMat_mem_borderU x⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    change toMat (x + y) i j = toMat x i j + toMat y i j
    rcases x with ⟨A1, B1, D1⟩
    rcases y with ⟨A2, B2, D2⟩
    unfold toMat
    split_ifs <;> simp only [Prod.mk_add_mk, Matrix.add_apply, add_zero,
      zero_add, add_mul, mul_add]
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    change toMat (c • x) i j = c • toMat x i j
    rcases x with ⟨A, B, D⟩
    unfold toMat
    split_ifs <;> simp only [Prod.smul_mk, Matrix.smul_apply, smul_eq_mul,
      mul_zero, zero_mul, mul_add, add_mul, RingHom.id_apply]

/-- Linear map from the border space to coordinates. -/
def toCoordLin : borderU F2nb →ₗ[F2nb] Ucoord where
  toFun M := (blockA M.1, blockB M.1, blockD M.1)
  map_add' M N := by
    ext <;> simp only [Prod.mk_add_mk, blockA, blockB, blockD,
      Matrix.add_apply, Submodule.coe_add]
  map_smul' c M := by
    ext <;> simp only [Prod.smul_mk, blockA, blockB, blockD,
      Matrix.smul_apply, Submodule.coe_smul, RingHom.id_apply]

/-- Coordinate equivalence between `Ucoord` and the border space `U`. -/
def borderCoordEquiv : Ucoord ≃ₗ[F2nb] borderU F2nb where
  toLinearMap := toMatLin
  invFun := toCoordLin
  left_inv x := by
    change (blockA (toMat x), blockB (toMat x), blockD (toMat x)) = x
    rw [blockA_toMat, blockB_toMat, blockD_toMat]
  right_inv M := by
    apply Subtype.ext
    exact toMat_of_blocks M.1 M.2

lemma borderCoordEquiv_apply (x : Ucoord) :
    (borderCoordEquiv x : Mat7 F2nb) = toMat x := rfl

end Monomial
end ZpdAffineRank
