import Research.Zpd.AffineRankMonomialCodim2

/-!
# The dimension half of the eleven-subspace covering lemma

This module formalizes the `dim D_1(σ) = 43` part of Lemma
`lem:cover11` of `papers/zpd-affine-rank-monomial.tex`: over a field of
characteristic two, if `span S_σ = K_S` and `σ` kills the rank-one span
`K^{(1)}`, then `D_1(σ)` is the kernel of the top-left functional `σ` extended
by zero on the border, and hence has dimension `44 - 1 = 43`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-! ## Block matrices and the four matrix blocks -/

/-- The `2`-index corresponding to a `Fin 7` index beyond the first five
coordinates. -/
def fin2Of7 (i : Fin 7) (h : ¬ i.val < 5) : Fin 2 :=
  ⟨i.val - 5, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_gt h) i.isLt⟩

@[simp] lemma fin2Of7_val (i : Fin 7) (h : ¬ i.val < 5) :
    (fin2Of7 i h).val = i.val - 5 := rfl

lemma eq_fin5to7_of_lt {i : Fin 7} (h : i.val < 5) :
    i = fin5to7 ⟨i.val, h⟩ := Fin.ext rfl

lemma eq_fin2to7_of_not_lt {i : Fin 7} (h : ¬ i.val < 5) :
    i = fin2to7 (fin2Of7 i h) := by
  apply Fin.ext
  simp only [fin2Of7_val, fin2to7_val]
  exact (Nat.sub_add_cancel (Nat.le_of_not_gt h)).symm

/-- A `7 × 7` matrix assembled from its top-left `5 × 5`, top-right `5 × 2`,
bottom-left `2 × 5` and bottom-right `2 × 2` blocks. -/
def blockMat (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) : Mat7 K :=
  fun i j =>
    if hi : i.val < 5 then
      if hj : j.val < 5 then
        C ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        A ⟨i.val, hi⟩ (fin2Of7 j hj)
    else
      if hj : j.val < 5 then
        B (fin2Of7 i hi) ⟨j.val, hj⟩
      else
        D (fin2Of7 i hi) (fin2Of7 j hj)

@[simp] lemma blockMat_apply_11 (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K)
    (i j : Fin 5) :
    blockMat C A B D (fin5to7 i) (fin5to7 j) = C i j := by
  have hi : (fin5to7 i).val < 5 := i.isLt
  have hj : (fin5to7 j).val < 5 := j.isLt
  unfold blockMat
  rw [dif_pos hi, dif_pos hj]
  have hi' : (⟨(fin5to7 i).val, hi⟩ : Fin 5) = i := Fin.ext rfl
  have hj' : (⟨(fin5to7 j).val, hj⟩ : Fin 5) = j := Fin.ext rfl
  rw [hi', hj']

@[simp] lemma blockMat_apply_12 (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K)
    (i : Fin 5) (j : Fin 2) :
    blockMat C A B D (fin5to7 i) (fin2to7 j) = A i j := by
  have hi : (fin5to7 i).val < 5 := i.isLt
  have hj : ¬ (fin2to7 j).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt_of_le (Nat.le_add_left 5 j.val)
  unfold blockMat
  rw [dif_pos hi, dif_neg hj]
  have hval : fin2Of7 (fin2to7 j) hj = j := by
    apply Fin.ext
    simp only [fin2Of7_val, fin2to7_val, Nat.add_sub_cancel]
  rw [hval]
  rfl

@[simp] lemma blockMat_apply_21 (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K)
    (i : Fin 2) (j : Fin 5) :
    blockMat C A B D (fin2to7 i) (fin5to7 j) = B i j := by
  have hi : ¬ (fin2to7 i).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt_of_le (Nat.le_add_left 5 i.val)
  have hj : (fin5to7 j).val < 5 := j.isLt
  unfold blockMat
  rw [dif_neg hi, dif_pos hj]
  have hval : fin2Of7 (fin2to7 i) hi = i := by
    apply Fin.ext
    simp only [fin2Of7_val, fin2to7_val, Nat.add_sub_cancel]
  rw [hval]
  rfl

@[simp] lemma blockMat_apply_22 (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K)
    (i j : Fin 2) :
    blockMat C A B D (fin2to7 i) (fin2to7 j) = D i j := by
  have hi : ¬ (fin2to7 i).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt_of_le (Nat.le_add_left 5 i.val)
  have hj : ¬ (fin2to7 j).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt_of_le (Nat.le_add_left 5 j.val)
  unfold blockMat
  rw [dif_neg hi, dif_neg hj]
  have hvali : fin2Of7 (fin2to7 i) hi = i := by
    apply Fin.ext
    simp only [fin2Of7_val, fin2to7_val, Nat.add_sub_cancel]
  have hvalj : fin2Of7 (fin2to7 j) hj = j := by
    apply Fin.ext
    simp only [fin2Of7_val, fin2to7_val, Nat.add_sub_cancel]
  rw [hvali, hvalj]

lemma blockMat_ext {C C' : Mat5 K} {A A' : Mat52 K} {B B' : Mat25 K} {D D' : Mat2 K}
    (hC : C = C') (hA : A = A') (hB : B = B') (hD : D = D') :
    blockMat C A B D = blockMat C' A' B' D' := by
  subst hC; subst hA; subst hB; subst hD; rfl

@[simp] lemma topLeft_blockMat (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) :
    topLeftLin K (blockMat C A B D) = C := by
  ext i j
  exact blockMat_apply_11 C A B D i j

@[simp] lemma emb5_apply_fin5to7_fin5to7 (C : Mat5 K) (i j : Fin 5) :
    emb5 K C (fin5to7 i) (fin5to7 j) = C i j := by
  have h : (fin5to7 i).val < 5 ∧ (fin5to7 j).val < 5 :=
    ⟨i.isLt, j.isLt⟩
  simp only [emb5, dif_pos h]
  rfl

@[simp] lemma emb5_apply_fin5to7_fin2to7 (C : Mat5 K) (i : Fin 5) (j : Fin 2) :
    emb5 K C (fin5to7 i) (fin2to7 j) = 0 := by
  have h : ¬ ((fin5to7 i).val < 5 ∧ (fin2to7 j).val < 5) := by
    intro hh
    exact Nat.not_lt_of_le (Nat.le_add_left 5 j.val) hh.2
  simp only [emb5, dif_neg h]

@[simp] lemma emb5_apply_fin2to7_fin5to7 (C : Mat5 K) (i : Fin 2) (j : Fin 5) :
    emb5 K C (fin2to7 i) (fin5to7 j) = 0 := by
  have h : ¬ ((fin2to7 i).val < 5 ∧ (fin5to7 j).val < 5) := by
    intro hh
    exact Nat.not_lt_of_le (Nat.le_add_left 5 i.val) hh.1
  simp only [emb5, dif_neg h]

@[simp] lemma emb5_apply_fin2to7_fin2to7 (C : Mat5 K) (i j : Fin 2) :
    emb5 K C (fin2to7 i) (fin2to7 j) = 0 := by
  have h : ¬ ((fin2to7 i).val < 5 ∧ (fin2to7 j).val < 5) := by
    intro hh
    exact Nat.not_lt_of_le (Nat.le_add_left 5 i.val) hh.1
  simp only [emb5, dif_neg h]

lemma blockMat_zero_left_eq_emb5 (C : Mat5 K) :
    blockMat C 0 0 0 = emb5 K C := by
  ext i j
  by_cases hi : i.val < 5
  · by_cases hj : j.val < 5
    · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := eq_fin5to7_of_lt hi
      have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := eq_fin5to7_of_lt hj
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_11, Matrix.zero_apply, emb5_apply_fin5to7_fin5to7]
    · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := eq_fin5to7_of_lt hi
      have hj_eq : j = fin2to7 (fin2Of7 j hj) := eq_fin2to7_of_not_lt hj
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_12, Matrix.zero_apply, emb5_apply_fin5to7_fin2to7]
  · by_cases hj : j.val < 5
    · have hi_eq : i = fin2to7 (fin2Of7 i hi) := eq_fin2to7_of_not_lt hi
      have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := eq_fin5to7_of_lt hj
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_21, Matrix.zero_apply, emb5_apply_fin2to7_fin5to7]
    · have hi_eq : i = fin2to7 (fin2Of7 i hi) := eq_fin2to7_of_not_lt hi
      have hj_eq : j = fin2to7 (fin2Of7 j hj) := eq_fin2to7_of_not_lt hj
      rw [hi_eq, hj_eq]
      simp only [blockMat_apply_22, Matrix.zero_apply, emb5_apply_fin2to7_fin2to7]

lemma blockMat_eq_emb5_add (C : Mat5 K) (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) :
    blockMat C A B D = emb5 K C + blockMat 0 A B D := by
  ext i j
  by_cases hi : i.val < 5
  · by_cases hj : j.val < 5
    · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := eq_fin5to7_of_lt hi
      have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := eq_fin5to7_of_lt hj
      rw [hi_eq, hj_eq]
      simp only [Matrix.add_apply, blockMat_apply_11, Matrix.zero_apply,
        emb5_apply_fin5to7_fin5to7, add_zero]
    · have hi_eq : i = fin5to7 ⟨i.val, hi⟩ := eq_fin5to7_of_lt hi
      have hj_eq : j = fin2to7 (fin2Of7 j hj) := eq_fin2to7_of_not_lt hj
      rw [hi_eq, hj_eq]
      simp only [Matrix.add_apply, blockMat_apply_12, Matrix.zero_apply,
        emb5_apply_fin5to7_fin2to7, zero_add]
  · by_cases hj : j.val < 5
    · have hi_eq : i = fin2to7 (fin2Of7 i hi) := eq_fin2to7_of_not_lt hi
      have hj_eq : j = fin5to7 ⟨j.val, hj⟩ := eq_fin5to7_of_lt hj
      rw [hi_eq, hj_eq]
      simp only [Matrix.add_apply, blockMat_apply_21, Matrix.zero_apply,
        emb5_apply_fin2to7_fin5to7, zero_add]
    · have hi_eq : i = fin2to7 (fin2Of7 i hi) := eq_fin2to7_of_not_lt hi
      have hj_eq : j = fin2to7 (fin2Of7 j hj) := eq_fin2to7_of_not_lt hj
      rw [hi_eq, hj_eq]
      simp only [Matrix.add_apply, blockMat_apply_22, Matrix.zero_apply,
        emb5_apply_fin2to7_fin2to7, zero_add]

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- Embedding of the top-right block into a border matrix. -/
def embALin (K : Type*) [Field K] : Mat52 K →ₗ[K] Mat7 K where
  toFun A := blockMat 0 A 0 0
  map_add' A A' := by
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_11, Matrix.zero_apply, add_zero]
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_12, Matrix.add_apply]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_21, Matrix.zero_apply, add_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_22, Matrix.zero_apply, add_zero]
  map_smul' a A := by
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_11,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_12,
        smul_eq_mul]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_21,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_22,
        Matrix.zero_apply, smul_zero]

/-- Embedding of the bottom-left block into a border matrix. -/
def embBLin (K : Type*) [Field K] : Mat25 K →ₗ[K] Mat7 K where
  toFun B := blockMat 0 0 B 0
  map_add' B B' := by
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_11, Matrix.zero_apply, add_zero]
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_12, Matrix.zero_apply, add_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_21, Matrix.add_apply]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_22, Matrix.zero_apply, add_zero]
  map_smul' a B := by
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_11,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_12,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_21,
        smul_eq_mul]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_22,
        Matrix.zero_apply, smul_zero]

/-- Embedding of the bottom-right block into a border matrix. -/
def embDLin (K : Type*) [Field K] : Mat2 K →ₗ[K] Mat7 K where
  toFun D := blockMat 0 0 0 D
  map_add' D D' := by
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_11, Matrix.zero_apply, add_zero]
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_12, Matrix.zero_apply, add_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_21, Matrix.zero_apply, add_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [Matrix.add_apply, blockMat_apply_22, Matrix.add_apply]
  map_smul' a D := by
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_11,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_12,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_21,
        Matrix.zero_apply, smul_zero]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
      simp only [RingHom.id_apply, Matrix.smul_apply, blockMat_apply_22,
        smul_eq_mul]

lemma blockMat_zero_mem_borderU (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) :
    blockMat 0 A B D ∈ borderU K := by
  rw [mem_borderU]
  intro i j
  change blockMat 0 A B D (fin5to7 i) (fin5to7 j) = 0
  simp only [blockMat_apply_11, Matrix.zero_apply]

noncomputable def embAInV (K : Type*) [Field K] : Mat52 K →ₗ[K] Vmon K :=
  (embALin K).codRestrict (Vmon K)
    (fun A => borderU_le_Vmon (blockMat_zero_mem_borderU A 0 0))

noncomputable def embBInV (K : Type*) [Field K] : Mat25 K →ₗ[K] Vmon K :=
  (embBLin K).codRestrict (Vmon K)
    (fun B => borderU_le_Vmon (blockMat_zero_mem_borderU 0 B 0))

noncomputable def embDInV (K : Type*) [Field K] : Mat2 K →ₗ[K] Vmon K :=
  (embDLin K).codRestrict (Vmon K)
    (fun D => borderU_le_Vmon (blockMat_zero_mem_borderU 0 0 D))

@[simp] lemma embAInV_val (A : Mat52 K) :
    (embAInV K A : Mat7 K) = blockMat 0 A 0 0 := rfl
@[simp] lemma embBInV_val (B : Mat25 K) :
    (embBInV K B : Mat7 K) = blockMat 0 0 B 0 := rfl
@[simp] lemma embDInV_val (D : Mat2 K) :
    (embDInV K D : Mat7 K) = blockMat 0 0 0 D := rfl

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- The left factor `[[I_5], [Ψ]]` of a rank-two completion. -/
def blockLeft (Ψ : Mat25 K) : Matrix (Fin 7) (Fin 5) K :=
  fun i j =>
    if hi : i.val < 5 then
      if (⟨i.val, hi⟩ : Fin 5) = j then (1 : K) else 0
    else
      Ψ (fin2Of7 i hi) j

/-- The right factor `[[I_5, Φ]]` of a rank-two completion. -/
def blockRightBase (Φ : Mat52 K) : Matrix (Fin 5) (Fin 7) K :=
  fun i j =>
    if hj : j.val < 5 then
      if i = (⟨j.val, hj⟩ : Fin 5) then (1 : K) else 0
    else
      Φ i (fin2Of7 j hj)

@[simp] lemma blockLeft_apply_fin5to7 (Ψ : Mat25 K) (a k : Fin 5) :
    blockLeft Ψ (fin5to7 a) k = if a = k then (1 : K) else 0 := by
  unfold blockLeft
  have hi : (fin5to7 a).val < 5 := a.isLt
  rw [dif_pos hi]
  have ha : (⟨(fin5to7 a).val, hi⟩ : Fin 5) = a := Fin.ext rfl
  rw [ha]

@[simp] lemma blockLeft_apply_fin2to7 (Ψ : Mat25 K) (a : Fin 2) (k : Fin 5) :
    blockLeft Ψ (fin2to7 a) k = Ψ a k := by
  unfold blockLeft
  have hi : ¬ (fin2to7 a).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt_of_le (Nat.le_add_left 5 a.val)
  rw [dif_neg hi]
  have ha : fin2Of7 (fin2to7 a) hi = a := by
    apply Fin.ext
    simp only [fin2Of7_val, fin2to7_val, Nat.add_sub_cancel]
  rw [ha]

@[simp] lemma blockRightBase_apply_fin5to7 (Φ : Mat52 K) (i b : Fin 5) :
    blockRightBase Φ i (fin5to7 b) = if i = b then (1 : K) else 0 := by
  unfold blockRightBase
  have hj : (fin5to7 b).val < 5 := b.isLt
  rw [dif_pos hj]
  have hb : (⟨(fin5to7 b).val, hj⟩ : Fin 5) = b := Fin.ext rfl
  rw [hb]

@[simp] lemma blockRightBase_apply_fin2to7 (Φ : Mat52 K) (i : Fin 5) (b : Fin 2) :
    blockRightBase Φ i (fin2to7 b) = Φ i b := by
  unfold blockRightBase
  have hj : ¬ (fin2to7 b).val < 5 := by
    simp only [fin2to7_val]
    exact Nat.not_lt_of_le (Nat.le_add_left 5 b.val)
  rw [dif_neg hj]
  have hb : fin2Of7 (fin2to7 b) hj = b := by
    apply Fin.ext
    simp only [fin2Of7_val, fin2to7_val, Nat.add_sub_cancel]
  rw [hb]

/-- The rank-two block completion `[[C, CΦ], [ΨC, Ψ(CΦ)]]`. -/
def completionMat (C : Mat5 K) (Φ : Mat52 K) (Ψ : Mat25 K) : Mat7 K :=
  blockMat C (C * Φ) (Ψ * C) (Ψ * (C * Φ))

lemma sum_left_delta (a : Fin 5) (f : Fin 5 → K) :
    (∑ k : Fin 5, (if a = k then (1 : K) else 0) * f k) = f a := by
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl]
    exact one_mul (f a)
  · intro k _ hka
    have hne : ¬ (a = k) := fun h => hka h.symm
    rw [if_neg hne]
    exact zero_mul (f k)
  · intro ha
    exact absurd (Finset.mem_univ a) ha

lemma sum_left_delta' (b : Fin 5) (f : Fin 5 → K) :
    (∑ k : Fin 5, (if k = b then (1 : K) else 0) * f k) = f b := by
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
    exact one_mul (f b)
  · intro k _ hkb
    rw [if_neg hkb]
    exact zero_mul (f k)
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma sum_right_delta (f : Fin 5 → K) (b : Fin 5) :
    (∑ l : Fin 5, f l * (if l = b then (1 : K) else 0)) = f b := by
  rw [Finset.sum_eq_single b]
  · rw [if_pos rfl]
    exact mul_one (f b)
  · intro l _ hlb
    rw [if_neg hlb]
    exact mul_zero (f l)
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma mul_blockRightBase_top (C : Mat5 K) (Φ : Mat52 K) (i b : Fin 5) :
    (C * blockRightBase Φ) i (fin5to7 b) = C i b := by
  rw [Matrix.mul_apply]
  simp only [blockRightBase_apply_fin5to7]
  exact sum_right_delta (fun l => C i l) b

lemma mul_blockRightBase_bottom (C : Mat5 K) (Φ : Mat52 K) (i : Fin 5) (b : Fin 2) :
    (C * blockRightBase Φ) i (fin2to7 b) = (C * Φ) i b := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [blockRightBase_apply_fin2to7]

lemma completionMat_eq_mul (C : Mat5 K) (Φ : Mat52 K) (Ψ : Mat25 K) :
    completionMat C Φ Ψ = blockLeft Ψ * (C * blockRightBase Φ) := by
  unfold completionMat
  ext i j
  by_cases hi : i.val < 5
  · let a : Fin 5 := ⟨i.val, hi⟩
    have hi_eq : i = fin5to7 a := Fin.ext rfl
    rw [hi_eq]
    by_cases hj : j.val < 5
    · let b : Fin 5 := ⟨j.val, hj⟩
      have hj_eq : j = fin5to7 b := Fin.ext rfl
      rw [hj_eq, blockMat_apply_11]
      conv_rhs => rw [Matrix.mul_apply]
      simp only [blockLeft_apply_fin5to7]
      rw [sum_left_delta a (fun k => (C * blockRightBase Φ) k (fin5to7 b))]
      exact (mul_blockRightBase_top C Φ a b).symm
    · let b : Fin 2 := fin2Of7 j hj
      have hj_eq : j = fin2to7 b := eq_fin2to7_of_not_lt hj
      rw [hj_eq, blockMat_apply_12]
      conv_rhs => rw [Matrix.mul_apply]
      simp only [blockLeft_apply_fin5to7]
      rw [sum_left_delta a (fun k => (C * blockRightBase Φ) k (fin2to7 b))]
      exact (mul_blockRightBase_bottom C Φ a b).symm
  · let a : Fin 2 := fin2Of7 i hi
    have hi_eq : i = fin2to7 a := eq_fin2to7_of_not_lt hi
    rw [hi_eq]
    by_cases hj : j.val < 5
    · let b : Fin 5 := ⟨j.val, hj⟩
      have hj_eq : j = fin5to7 b := Fin.ext rfl
      rw [hj_eq, blockMat_apply_21]
      conv_rhs => rw [Matrix.mul_apply]
      simp only [blockLeft_apply_fin2to7]
      simp only [mul_blockRightBase_top]
      rw [Matrix.mul_apply]
    · let b : Fin 2 := fin2Of7 j hj
      have hj_eq : j = fin2to7 b := eq_fin2to7_of_not_lt hj
      rw [hj_eq, blockMat_apply_22]
      conv_rhs => rw [Matrix.mul_apply]
      simp only [blockLeft_apply_fin2to7]
      simp only [mul_blockRightBase_bottom]
      rw [Matrix.mul_apply]

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- The top-left block as a linear map from `V_K` to `K_S`. -/
def topLeftV (K : Type*) [Field K] : Vmon K →ₗ[K] KSpace K where
  toFun z := ⟨topLeftLin K z.1, (mem_Vmon_iff z.1).mp z.2⟩
  map_add' z w := by
    apply Subtype.ext
    exact map_add (topLeftLin K) z.1 w.1
  map_smul' a z := by
    apply Subtype.ext
    exact map_smul (topLeftLin K) a z.1

/-- Embedding of `K_S` into `V_K` as the top-left block. -/
noncomputable def embKSToV (K : Type*) [Field K] : KSpace K →ₗ[K] Vmon K where
  toFun C := ⟨emb5 K C.1, (emb5_mem_Vmon_iff C.1).mpr C.2⟩
  map_add' A B := by
    apply Subtype.ext
    change emb5 K (A.1 + B.1) = emb5 K A.1 + emb5 K B.1
    rw [← emb5Linear_apply, ← emb5Linear_apply, ← emb5Linear_apply]
    exact map_add (emb5Linear K) A.1 B.1
  map_smul' a A := by
    apply Subtype.ext
    change emb5 K (a • A.1) = a • emb5 K A.1
    rw [← emb5Linear_apply, ← emb5Linear_apply]
    exact map_smul (emb5Linear K) a A.1

@[simp] lemma topLeft_completionMat (C : Mat5 K) (Φ : Mat52 K) (Ψ : Mat25 K) :
    topLeftLin K (completionMat C Φ Ψ) = C := by
  unfold completionMat
  exact topLeft_blockMat C (C * Φ) (Ψ * C) (Ψ * (C * Φ))

lemma rank_completionMat_le (C : Mat5 K) (Φ : Mat52 K) (Ψ : Mat25 K) :
    (completionMat C Φ Ψ).rank ≤ C.rank := by
  rw [completionMat_eq_mul]
  calc
    (blockLeft Ψ * (C * blockRightBase Φ)).rank ≤ (C * blockRightBase Φ).rank :=
      Matrix.rank_mul_le_right _ _
    _ ≤ C.rank := Matrix.rank_mul_le_left _ _

/-- The rank-at-most-two completion of `C` as an element of `V_K`. -/
noncomputable def completionInV (C : KSpace K) (Φ : Mat52 K) (Ψ : Mat25 K) : Vmon K :=
  ⟨completionMat C.1 Φ Ψ, (mem_Vmon_iff _).mpr (by
    rw [topLeft_completionMat]
    exact C.2)⟩

@[simp] lemma completionInV_val (C : KSpace K) (Φ : Mat52 K) (Ψ : Mat25 K) :
    (completionInV C Φ Ψ : Mat7 K) = completionMat C.1 Φ Ψ := rfl

@[simp] lemma topLeftV_completionInV (C : KSpace K) (Φ : Mat52 K) (Ψ : Mat25 K) :
    topLeftV K (completionInV C Φ Ψ) = C := by
  apply Subtype.ext
  exact topLeft_completionMat C.1 Φ Ψ

lemma completionInV_mem_Zsigma (σ : Module.Dual K (KSpace K)) {C : KSpace K}
    (hC : C ∈ Ssigma σ) (Φ : Mat52 K) (Ψ : Mat25 K) :
    completionInV C Φ Ψ ∈ Zsigma σ := by
  change (completionInV C Φ Ψ).1.rank ≤ 2 ∧ σ (topLeftV K (completionInV C Φ Ψ)) = 1
  constructor
  · exact le_trans (rank_completionMat_le C.1 Φ Ψ) hC.2
  · rw [topLeftV_completionInV]
    exact hC.1

@[simp] lemma embKSToV_val (C : KSpace K) :
    (embKSToV K C : Mat7 K) = emb5 K C.1 := rfl

lemma completionInV_zero_zero (C : KSpace K) :
    completionInV C (0 : Mat52 K) (0 : Mat25 K) = embKSToV K C := by
  apply Subtype.ext
  simp only [completionInV_val, embKSToV_val, completionMat, Matrix.mul_zero,
    Matrix.zero_mul, blockMat_zero_left_eq_emb5]

lemma embKSToV_mem_Zsigma (σ : Module.Dual K (KSpace K)) {C : KSpace K}
    (hC : C ∈ Ssigma σ) :
    embKSToV K C ∈ Zsigma σ := by
  have h := completionInV_mem_Zsigma σ hC (0 : Mat52 K) (0 : Mat25 K)
  rwa [completionInV_zero_zero C] at h

lemma sub_mem_D1 (σ : Module.Dual K (KSpace K)) {z z' : Vmon K}
    (hz : z ∈ Zsigma σ) (hz' : z' ∈ Zsigma σ) :
    z - z' ∈ D1 σ :=
  Submodule.subset_span ⟨z, hz, z', hz', rfl⟩

lemma blockMat_zero_decomp (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) :
    blockMat 0 A B D =
      blockMat 0 A 0 0 + blockMat 0 0 B 0 + blockMat 0 0 0 D := by
  ext i j
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj]
    simp only [Matrix.add_apply, blockMat_apply_11, Matrix.zero_apply, add_zero]
  · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj]
    simp only [Matrix.add_apply, blockMat_apply_12, Matrix.zero_apply, add_zero]
  · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj]
    simp only [Matrix.add_apply, blockMat_apply_21, Matrix.zero_apply, zero_add, add_zero]
  · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj]
    simp only [Matrix.add_apply, blockMat_apply_22, Matrix.zero_apply, zero_add, add_zero]

/-- The combined border block `(A, B, D)` in `V_K`. -/
noncomputable def borderCombinedInV (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) : Vmon K :=
  embAInV K A + embBInV K B + embDInV K D

@[simp] lemma borderCombinedInV_val (A : Mat52 K) (B : Mat25 K) (D : Mat2 K) :
    (borderCombinedInV A B D : Mat7 K) = blockMat 0 A B D := by
  change (embALin K A + embBLin K B + embDLin K D : Mat7 K) = blockMat 0 A B D
  change blockMat 0 A 0 0 + blockMat 0 0 B 0 + blockMat 0 0 0 D = blockMat 0 A B D
  exact (blockMat_zero_decomp A B D).symm

lemma borderCombinedInV_mem_D1 (σ : Module.Dual K (KSpace K)) {C : KSpace K}
    (hC : C ∈ Ssigma σ) (Φ : Mat52 K) (Ψ : Mat25 K) :
    borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) ∈ D1 σ := by
  have hmem := sub_mem_D1 σ (completionInV_mem_Zsigma σ hC Φ Ψ)
    (embKSToV_mem_Zsigma σ hC)
  have heq : completionInV C Φ Ψ - embKSToV K C =
      borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, completionInV_val, embKSToV_val, borderCombinedInV_val]
    rw [completionMat, blockMat_eq_emb5_add C.1]
    abel
  rwa [heq] at hmem

lemma embA_mul_mem_D1 (σ : Module.Dual K (KSpace K)) {C : KSpace K}
    (hC : C ∈ Ssigma σ) (Φ : Mat52 K) :
    embAInV K (C.1 * Φ) ∈ D1 σ := by
  have h := borderCombinedInV_mem_D1 σ hC Φ (0 : Mat25 K)
  have hval : borderCombinedInV (C.1 * Φ) ((0 : Mat25 K) * C.1)
      ((0 : Mat25 K) * (C.1 * Φ)) =
      embAInV K (C.1 * Φ) := by
    apply Subtype.ext
    simp only [borderCombinedInV_val, embAInV_val, Matrix.zero_mul]
  rwa [hval] at h

lemma embB_mul_mem_D1 (σ : Module.Dual K (KSpace K)) {C : KSpace K}
    (hC : C ∈ Ssigma σ) (Ψ : Mat25 K) :
    embBInV K (Ψ * C.1) ∈ D1 σ := by
  have h := borderCombinedInV_mem_D1 σ hC (0 : Mat52 K) Ψ
  have hval : borderCombinedInV (C.1 * (0 : Mat52 K)) (Ψ * C.1)
      (Ψ * (C.1 * (0 : Mat52 K))) =
      embBInV K (Ψ * C.1) := by
    apply Subtype.ext
    simp only [borderCombinedInV_val, embBInV_val, Matrix.mul_zero]
  rwa [hval] at h

lemma embD_mul_mem_D1 (σ : Module.Dual K (KSpace K)) {C : KSpace K}
    (hC : C ∈ Ssigma σ) (Φ : Mat52 K) (Ψ : Mat25 K) :
    embDInV K (Ψ * (C.1 * Φ)) ∈ D1 σ := by
  have hfull := borderCombinedInV_mem_D1 σ hC Φ Ψ
  have hA := borderCombinedInV_mem_D1 σ hC Φ (0 : Mat25 K)
  have hB := borderCombinedInV_mem_D1 σ hC (0 : Mat52 K) Ψ
  have hmem : borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) -
      borderCombinedInV (C.1 * Φ) ((0 : Mat25 K) * C.1)
        ((0 : Mat25 K) * (C.1 * Φ)) -
      borderCombinedInV (C.1 * (0 : Mat52 K)) (Ψ * C.1)
        (Ψ * (C.1 * (0 : Mat52 K))) ∈ D1 σ :=
    Submodule.sub_mem (D1 σ) (Submodule.sub_mem (D1 σ) hfull hA) hB
  have hval : borderCombinedInV (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) -
      borderCombinedInV (C.1 * Φ) ((0 : Mat25 K) * C.1)
        ((0 : Mat25 K) * (C.1 * Φ)) -
      borderCombinedInV (C.1 * (0 : Mat52 K)) (Ψ * C.1)
        (Ψ * (C.1 * (0 : Mat52 K))) =
      embDInV K (Ψ * (C.1 * Φ)) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, borderCombinedInV_val, embDInV_val,
      Matrix.zero_mul, Matrix.mul_zero]
    have h1 : blockMat 0 (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ)) =
        blockMat 0 (C.1 * Φ) 0 0 + blockMat 0 0 (Ψ * C.1) 0 +
          blockMat 0 0 0 (Ψ * (C.1 * Φ)) :=
      blockMat_zero_decomp (C.1 * Φ) (Ψ * C.1) (Ψ * (C.1 * Φ))
    rw [h1]
    abel
  rwa [hval] at hmem

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma Ssigma_nonempty_of_span_top (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) : (Ssigma σ).Nonempty := by
  by_contra hne
  have hempty : Ssigma σ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  have hbot : (⊤ : Submodule K (KSpace K)) = ⊥ := by
    rw [← hspan, hempty, Submodule.span_empty]
  have hdim := congrArg (fun W : Submodule K (KSpace K) => Module.finrank K W) hbot
  simp only [finrank_top, finrank_bot, finrank_KSpace] at hdim
  exact Nat.noConfusion (show 20 = 0 from hdim)

/-- The span of differences of elements of `S_σ`. -/
def diffSpan (σ : Module.Dual K (KSpace K)) : Submodule K (KSpace K) :=
  Submodule.span K {d : KSpace K |
    ∃ A ∈ Ssigma σ, ∃ B ∈ Ssigma σ, d = A - B}

lemma ker_sigma_le_diffSpan (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) :
    LinearMap.ker σ ≤ diffSpan σ := by
  classical
  obtain ⟨s0, hs0⟩ := Ssigma_nonempty_of_span_top σ hspan
  have hmemW : ∀ x ∈ Submodule.span K (Ssigma σ), x - σ x • s0 ∈ diffSpan σ := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => x - σ x • s0 ∈ diffSpan σ) ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hdiff : y - s0 ∈ diffSpan σ := by
        apply Submodule.subset_span
        exact ⟨y, hy, s0, hs0, rfl⟩
      have hsy : σ y = 1 := hy.1
      simpa only [hsy, one_smul] using hdiff
    · simp only [map_zero, zero_smul, sub_self]
      exact (diffSpan σ).zero_mem
    · intro x y _ _ hxW hyW
      have hlin : x + y - σ (x + y) • s0 =
          (x - σ x • s0) + (y - σ y • s0) := by
        rw [map_add, add_smul]
        abel
      rw [hlin]
      exact (diffSpan σ).add_mem hxW hyW
    · intro a x _ hxW
      have hlin : a • x - σ (a • x) • s0 = a • (x - σ x • s0) := by
        simp only [map_smul, smul_eq_mul, smul_sub, smul_smul]
      rw [hlin]
      exact (diffSpan σ).smul_mem a hxW
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hxspan : x ∈ Submodule.span K (Ssigma σ) := by
    rw [hspan]
    exact Submodule.mem_top
  have hxW := hmemW x hxspan
  simpa only [hx, zero_smul, sub_zero] using hxW

lemma embKSToV_mem_D1_of_ker (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) {C : KSpace K} (hC : σ C = 0) :
    embKSToV K C ∈ D1 σ := by
  have hCW : C ∈ diffSpan σ := ker_sigma_le_diffSpan σ hspan hC
  have hWle : diffSpan σ ≤ Submodule.comap (embKSToV K) (D1 σ) := by
    apply Submodule.span_le.mpr
    rintro d ⟨A, hA, B, hB, rfl⟩
    change embKSToV K (A - B) ∈ D1 σ
    rw [map_sub]
    exact sub_mem_D1 σ (embKSToV_mem_Zsigma σ hA) (embKSToV_mem_Zsigma σ hB)
  exact hWle hCW

/-- If `L` is a linear map `K_S → V_K` carrying every element of `S_σ` into
`D_1(σ)`, then, when `span S_σ = K_S`, it carries all of `K_S` into `D_1(σ)`. -/
lemma map_mem_D1_of_span_top (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤)
    (L : KSpace K →ₗ[K] Vmon K)
    (hL : ∀ C ∈ Ssigma σ, L C ∈ D1 σ) (C : KSpace K) :
    L C ∈ D1 σ := by
  have hC : C ∈ Submodule.span K (Ssigma σ) := by
    rw [hspan]
    exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun x _ => L x ∈ D1 σ) ?_ ?_ ?_ ?_ hC
  · intro x hx
    exact hL x hx
  · rw [map_zero]
    exact (D1 σ).zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact (D1 σ).add_mem hx hy
  · intro a x _ hx
    rw [map_smul]
    exact (D1 σ).smul_mem a hx

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- A `5 × 2` selector matrix retaining column `col` in column `s`. -/
def selectPhi (s : Fin 2) (col : Fin 5) : Mat52 K :=
  fun i j => if j = s ∧ i = col then (1 : K) else 0

/-- A `2 × 5` selector matrix retaining row `row` in row `s`. -/
def selectPsi (s : Fin 2) (row : Fin 5) : Mat25 K :=
  fun i j => if i = s ∧ j = row then (1 : K) else 0

lemma mul_selectPsi {n : ℕ} (A : Matrix (Fin 5) (Fin n) K)
    (s : Fin 2) (row : Fin 5) (i : Fin 2) (j : Fin n) :
    (((selectPsi s row : Mat25 K) * A : Matrix (Fin 2) (Fin n) K)) i j =
      if i = s then A row j else 0 := by
  by_cases hi : i = s
  · rw [if_pos hi, Matrix.mul_apply]
    have hsel : ∀ k : Fin 5, (selectPsi (K := K) s row : Mat25 K) i k =
        if k = row then (1 : K) else 0 := by
      intro k
      simp only [selectPsi, hi, true_and]
    simp only [hsel]
    exact sum_left_delta' row (fun k => A k j)
  · rw [if_neg hi, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hsel : (selectPsi (K := K) s row : Mat25 K) i k = 0 := by
      simp only [selectPsi, hi, false_and, if_false]
    rw [hsel, zero_mul]

lemma mul_selectPhi (C : Mat5 K) (s : Fin 2) (col : Fin 5)
    (i : Fin 5) (j : Fin 2) :
    ((C * (selectPhi s col : Mat52 K) : Mat52 K)) i j =
      if j = s then C i col else 0 := by
  by_cases hj : j = s
  · rw [if_pos hj, Matrix.mul_apply]
    have hsel : ∀ k : Fin 5, (selectPhi (K := K) s col : Mat52 K) k j =
        if k = col then (1 : K) else 0 := by
      intro k
      simp only [selectPhi, hj, true_and]
    simp only [hsel]
    exact sum_right_delta (fun k => C i k) col
  · rw [if_neg hj, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hsel : (selectPhi (K := K) s col : Mat52 K) k j = 0 := by
      simp only [selectPhi, hj, false_and, if_false]
    rw [hsel, mul_zero]

/-- The free-coordinate matrix with value `1` at `(r, colOf4 j0)` and zero at
all other free coordinates. -/
noncomputable def freeDelta [CharP K 2] (r : Fin 5) (j0 : Fin 4) : KSpace K :=
  ⟨freeMat K (fun i j => if i = r ∧ j = j0 then (1 : K) else 0),
    freeMat_mem_KSpace _⟩

@[simp] lemma freeDelta_free_entry [CharP K 2] (r : Fin 5) (j0 : Fin 4)
    (i : Fin 5) (j : Fin 4) :
    (freeDelta (K := K) r j0).1 i (colOf4 j) =
      if i = r ∧ j = j0 then (1 : K) else 0 := by
  change freeMat K (fun i j => if i = r ∧ j = j0 then (1 : K) else 0)
    i (colOf4 j) = _
  rw [freeMat_free_entry]

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

noncomputable def mulRightPhi (Φ : Mat52 K) : KSpace K →ₗ[K] Mat52 K where
  toFun C := (C.1 * Φ : Mat52 K)
  map_add' A B := by
    rw [Submodule.coe_add, Matrix.add_mul]
  map_smul' a A := by
    rw [Submodule.coe_smul, Matrix.smul_mul]
    simp only [RingHom.id_apply]

noncomputable def mulLeftPsi5 (Ψ : Mat25 K) : KSpace K →ₗ[K] Mat25 K where
  toFun C := (Ψ * C.1 : Mat25 K)
  map_add' A B := by
    rw [Submodule.coe_add, Matrix.mul_add]
  map_smul' a A := by
    rw [Submodule.coe_smul, Matrix.mul_smul]
    simp only [RingHom.id_apply]

noncomputable def mulLeftPsi52 (Ψ : Mat25 K) : Mat52 K →ₗ[K] Mat2 K where
  toFun A := (Ψ * A : Mat2 K)
  map_add' A B := by
    rw [Matrix.mul_add]
  map_smul' a A := by
    rw [Matrix.mul_smul]
    simp only [RingHom.id_apply]

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma freeDelta_apply_col1 [CharP K 2] (r : Fin 5) (j0 : Fin 4) (i : Fin 5) :
    (freeDelta (K := K) r j0).1 i (1 : Fin 5) =
      if i = r ∧ (0 : Fin 4) = j0 then (1 : K) else 0 := by
  rw [← colOf4_zero, freeDelta_free_entry]

lemma freeDelta_apply_col2 [CharP K 2] (r : Fin 5) (j0 : Fin 4) (i : Fin 5) :
    (freeDelta (K := K) r j0).1 i (2 : Fin 5) =
      if i = r ∧ (1 : Fin 4) = j0 then (1 : K) else 0 := by
  rw [← colOf4_one, freeDelta_free_entry]

lemma freeDelta_apply_col3 [CharP K 2] (r : Fin 5) (j0 : Fin 4) (i : Fin 5) :
    (freeDelta (K := K) r j0).1 i (3 : Fin 5) =
      if i = r ∧ (2 : Fin 4) = j0 then (1 : K) else 0 := by
  rw [← colOf4_two, freeDelta_free_entry]

lemma freeDelta_apply_col4 [CharP K 2] (r : Fin 5) (j0 : Fin 4) (i : Fin 5) :
    (freeDelta (K := K) r j0).1 i (4 : Fin 5) =
      if i = r ∧ (3 : Fin 4) = j0 then (1 : K) else 0 := by
  rw [← colOf4_three, freeDelta_free_entry]

lemma freeDelta_zero_zero_first_col [CharP K 2] :
    (freeDelta (K := K) 0 (0 : Fin 4)).1 1 0 = 1 := by
  change freeMat K (fun i j => if i = (0 : Fin 5) ∧ j = (0 : Fin 4)
    then (1 : K) else 0) 1 0 = 1
  rw [freeMat_first_col_one]
  rw [if_pos]
  exact ⟨rfl, rfl⟩

lemma freeDelta_one_first_col_zero [CharP K 2] (j0 : Fin 4) :
    (freeDelta (K := K) 1 j0).1 1 0 = 0 := by
  change freeMat K (fun i j => if i = (1 : Fin 5) ∧ j = j0
    then (1 : K) else 0) 1 0 = 0
  rw [freeMat_first_col_one]
  rw [if_neg]
  intro h
  have hv : (0 : ℕ) = 1 := congrArg Fin.val h.1
  exact Nat.noConfusion hv

def fin4OfPos (k : Fin 5) (h : k.val ≠ 0) : Fin 4 :=
  ⟨k.val - 1, Nat.sub_lt_left_of_lt_add (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h))
    (by simpa using k.isLt)⟩

noncomputable def rowSeed [CharP K 2] (c : Fin 5) : KSpace K :=
  if h : c.val = 0 then freeDelta (K := K) 0 0
  else freeDelta (K := K) 1 (fin4OfPos c h)

lemma rowSeed_of_val_zero [CharP K 2] {c : Fin 5} (hc : c.val = 0) :
    rowSeed (K := K) c = freeDelta 0 0 := by
  unfold rowSeed
  rw [dif_pos hc]

lemma rowSeed_of_val_ne_zero [CharP K 2] {c : Fin 5} (hc : c.val ≠ 0) :
    rowSeed (K := K) c = freeDelta 1 (fin4OfPos c hc) := by
  unfold rowSeed
  rw [dif_neg hc]

lemma colOf4_fin4OfPos (k : Fin 5) (hk : k.val ≠ 0) :
    colOf4 (fin4OfPos k hk) = k := by
  apply Fin.ext
  simp only [colOf4_val, fin4OfPos]
  exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)

lemma rowSeed_one [CharP K 2] (c k : Fin 5) :
    (rowSeed (K := K) c).1 1 k = if k = c then (1 : K) else 0 := by
  by_cases hk : k.val = 0
  · have hk_eq : k = (0 : Fin 5) := Fin.ext (by simpa only [Fin.val_zero] using hk)
    rw [hk_eq]
    by_cases hc : c.val = 0
    · have hc_eq : c = (0 : Fin 5) := Fin.ext (by simpa only [Fin.val_zero] using hc)
      rw [rowSeed_of_val_zero hc, hc_eq, freeDelta_zero_zero_first_col]
      rw [if_pos rfl]
    · have hc_ne : c ≠ (0 : Fin 5) := by
        intro h
        apply hc
        rw [h]
        rfl
      rw [rowSeed_of_val_ne_zero hc, freeDelta_one_first_col_zero]
      rw [if_neg]
      intro h0c
      exact hc_ne h0c.symm
  · let j : Fin 4 := fin4OfPos k hk
    have hk_col : colOf4 j = k := colOf4_fin4OfPos k hk
    by_cases hc : c.val = 0
    · have hc_eq : c = (0 : Fin 5) := Fin.ext (by simpa only [Fin.val_zero] using hc)
      rw [rowSeed_of_val_zero hc, hc_eq]
      rw [← hk_col, freeDelta_free_entry]
      have h1 : ¬ ((1 : Fin 5) = 0) := by
        intro h
        have hv : (1 : ℕ) = 0 := congrArg Fin.val h
        exact Nat.noConfusion hv
      rw [if_neg (by intro hc1; exact h1 hc1.1)]
      have hcol0 : ¬ colOf4 j = (0 : Fin 5) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [colOf4_val, Fin.val_zero] at hv
        exact Nat.succ_ne_zero j.val hv
      rw [if_neg hcol0]
    · let jc : Fin 4 := fin4OfPos c hc
      have hc_col : colOf4 jc = c := colOf4_fin4OfPos c hc
      rw [rowSeed_of_val_ne_zero hc]
      rw [← hk_col, freeDelta_free_entry]
      simp only [eq_self_iff_true, true_and]
      by_cases hjeq : j = jc
      · have hcol_eq : colOf4 j = c :=
          (congrArg colOf4 hjeq).trans hc_col
        rw [if_pos hjeq, if_pos hcol_eq]
      · have hcol_ne : ¬ colOf4 j = c := by
          intro hcol
          apply hjeq
          apply Fin.ext
          have hcol' : colOf4 j = colOf4 jc := hcol.trans hc_col.symm
          have hv := congrArg Fin.val hcol'
          simp only [colOf4_val] at hv
          exact Nat.succ.inj hv
        rw [if_neg hjeq, if_neg hcol_ne]

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma freeDelta_mul_selectPhi [CharP K 2] (r : Fin 5) (s : Fin 2) :
    ((freeDelta (K := K) r 0).1 *
        (selectPhi s (colOf4 (0 : Fin 4)) : Mat52 K) : Mat52 K) =
      Matrix.single r s (1 : K) := by
  ext i j
  rw [mul_selectPhi (C := (freeDelta r 0).1)]
  by_cases hj : j = s
  · rw [if_pos hj, freeDelta_free_entry, Matrix.single_apply]
    by_cases hir : i = r
    · rw [if_pos (show i = r ∧ (0 : Fin 4) = 0 from ⟨hir, rfl⟩)]
      rw [if_pos (show r = i ∧ s = j from ⟨hir.symm, hj.symm⟩)]
    · rw [if_neg (by intro h; exact hir h.1)]
      rw [if_neg (by intro h; exact hir h.1.symm)]
  · rw [if_neg hj, Matrix.single_apply]
    rw [if_neg]
    intro h
    exact hj h.2.symm

lemma rowSeed_mul_selectPsi [CharP K 2] (c : Fin 5) (s : Fin 2) :
    ((selectPsi (K := K) s (1 : Fin 5) : Mat25 K) *
        ((rowSeed c).1 : Mat5 K) : Mat25 K) =
      Matrix.single s c (1 : K) := by
  ext i j
  rw [mul_selectPsi (A := (rowSeed c).1)]
  by_cases hi : i = s
  · rw [if_pos hi, rowSeed_one, Matrix.single_apply]
    by_cases hjc : j = c
    · rw [if_pos hjc]
      rw [if_pos (show s = i ∧ c = j from ⟨hi.symm, hjc.symm⟩)]
    · rw [if_neg hjc]
      rw [if_neg (by intro h; exact hjc h.2.symm)]
  · rw [if_neg hi, Matrix.single_apply]
    rw [if_neg]
    intro h
    exact hi h.1.symm

lemma freeDelta_selectPsi_selectPhi [CharP K 2] (s t : Fin 2) :
    ((selectPsi (K := K) s (0 : Fin 5) : Mat25 K) *
        (((freeDelta (K := K) 0 0).1 *
          (selectPhi t (colOf4 (0 : Fin 4)) : Mat52 K) : Mat52 K)) : Mat2 K) =
      Matrix.single s t (1 : K) := by
  ext i j
  rw [mul_selectPsi (A := ((freeDelta (K := K) 0 0).1 *
    (selectPhi t (colOf4 (0 : Fin 4)) : Mat52 K) : Mat52 K))]
  by_cases hi : i = s
  · rw [if_pos hi, mul_selectPhi (C := (freeDelta 0 0).1)]
    by_cases hj : j = t
    · rw [if_pos hj, freeDelta_free_entry, Matrix.single_apply]
      rw [if_pos (show (0 : Fin 5) = 0 ∧ (0 : Fin 4) = 0 from ⟨rfl, rfl⟩)]
      rw [if_pos (show s = i ∧ t = j from ⟨hi.symm, hj.symm⟩)]
    · rw [if_neg hj, Matrix.single_apply]
      rw [if_neg]
      intro h
      exact hj h.2.symm
  · rw [if_neg hi, Matrix.single_apply]
    rw [if_neg]
    intro h
    exact hi h.1.symm

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma embA_basis_mem_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) (r : Fin 5) (s : Fin 2) :
    embAInV K (Matrix.single r s (1 : K)) ∈ D1 σ := by
  let Φ : Mat52 K := selectPhi s (colOf4 (0 : Fin 4))
  let L : KSpace K →ₗ[K] Vmon K := (embAInV K).comp (mulRightPhi (K := K) Φ)
  have hL : ∀ C ∈ Ssigma σ, L C ∈ D1 σ := by
    intro C hC
    change embAInV K ((C.1 * Φ : Mat52 K)) ∈ D1 σ
    exact embA_mul_mem_D1 σ hC Φ
  have hseed := map_mem_D1_of_span_top σ hspan L hL (freeDelta (K := K) r 0)
  have hEq : L (freeDelta (K := K) r 0) =
      embAInV K (Matrix.single r s (1 : K)) := by
    apply congrArg (embAInV K)
    change (((freeDelta (K := K) r 0).1 * Φ : Mat52 K)) =
      Matrix.single r s (1 : K)
    exact freeDelta_mul_selectPhi r s
  rwa [hEq] at hseed

lemma embB_basis_mem_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) (c : Fin 5) (s : Fin 2) :
    embBInV K (Matrix.single s c (1 : K)) ∈ D1 σ := by
  let Ψ : Mat25 K := selectPsi (K := K) s (1 : Fin 5)
  let L : KSpace K →ₗ[K] Vmon K := (embBInV K).comp (mulLeftPsi5 (K := K) Ψ)
  have hL : ∀ C ∈ Ssigma σ, L C ∈ D1 σ := by
    intro C hC
    change embBInV K ((Ψ * C.1 : Mat25 K)) ∈ D1 σ
    exact embB_mul_mem_D1 σ hC Ψ
  have hseed := map_mem_D1_of_span_top σ hspan L hL (rowSeed (K := K) c)
  have hEq : L (rowSeed (K := K) c) =
      embBInV K (Matrix.single s c (1 : K)) := by
    apply congrArg (embBInV K)
    change ((Ψ * ((rowSeed (K := K) c).1 : Mat5 K) : Mat25 K)) =
      Matrix.single s c (1 : K)
    exact rowSeed_mul_selectPsi c s
  rwa [hEq] at hseed

lemma embD_basis_mem_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) (s t : Fin 2) :
    embDInV K (Matrix.single s t (1 : K)) ∈ D1 σ := by
  let Ψ : Mat25 K := selectPsi (K := K) s (0 : Fin 5)
  let Φ : Mat52 K := selectPhi t (colOf4 (0 : Fin 4))
  let L : KSpace K →ₗ[K] Vmon K :=
    (embDInV K).comp ((mulLeftPsi52 (K := K) Ψ).comp (mulRightPhi (K := K) Φ))
  have hL : ∀ C ∈ Ssigma σ, L C ∈ D1 σ := by
    intro C hC
    change embDInV K ((Ψ * (C.1 * Φ : Mat52 K) : Mat2 K)) ∈ D1 σ
    exact embD_mul_mem_D1 σ hC Φ Ψ
  have hseed := map_mem_D1_of_span_top σ hspan L hL (freeDelta (K := K) 0 0)
  have hEq : L (freeDelta (K := K) 0 0) =
      embDInV K (Matrix.single s t (1 : K)) := by
    apply congrArg (embDInV K)
    change ((Ψ * (((freeDelta (K := K) 0 0).1 *
      (selectPhi t (colOf4 (0 : Fin 4)) : Mat52 K) : Mat52 K)) : Mat2 K)) =
      Matrix.single s t (1 : K)
    exact freeDelta_selectPsi_selectPhi s t
  rwa [hEq] at hseed

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

lemma single_eq_smul_one {m n : ℕ} (i : Fin m) (j : Fin n) (a : K) :
    Matrix.single i j a = a • Matrix.single i j (1 : K) := by
  ext r c
  simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = r ∧ j = c
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

lemma embA_mem_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) (A : Mat52 K) :
    embAInV K A ∈ D1 σ := by
  have hsum : A = ∑ i : Fin 5, ∑ j : Fin 2,
      A i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact single_eq_smul_one i j (A i j)
  rw [hsum]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem (D1 σ) (A i j)
    (embA_basis_mem_D1 σ hspan i j)

lemma embB_mem_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) (B : Mat25 K) :
    embBInV K B ∈ D1 σ := by
  have hsum : B = ∑ i : Fin 2, ∑ j : Fin 5,
      B i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact single_eq_smul_one i j (B i j)
  rw [hsum]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem (D1 σ) (B i j)
    (embB_basis_mem_D1 σ hspan j i)

lemma embD_mem_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) (D : Mat2 K) :
    embDInV K D ∈ D1 σ := by
  have hsum : D = ∑ i : Fin 2, ∑ j : Fin 2,
      D i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single D]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact single_eq_smul_one i j (D i j)
  rw [hsum]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem (D1 σ) (D i j)
    (embD_basis_mem_D1 σ hspan i j)

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- The border subspace `U` viewed as a subspace of `V_K`. -/
def borderUInVSub (K : Type*) [Field K] : Submodule K (Vmon K) :=
  Submodule.comap (Submodule.subtype (Vmon K)) (borderU K)

lemma mem_borderUInVSub (z : Vmon K) :
    z ∈ borderUInVSub K ↔ z.1 ∈ borderU K := Iff.rfl

lemma borderUInV_le_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) :
    borderUInVSub K ≤ D1 σ := by
  intro z hz
  have hzU : z.1 ∈ borderU K := hz
  let A : Mat52 K := fun i j => z.1 (fin5to7 i) (fin2to7 j)
  let B : Mat25 K := fun i j => z.1 (fin2to7 i) (fin5to7 j)
  let D : Mat2 K := fun i j => z.1 (fin2to7 i) (fin2to7 j)
  have hEq : z = borderCombinedInV A B D := by
    apply Subtype.ext
    rw [borderCombinedInV_val]
    ext i j
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · rw [eq_fin5to7_of_lt hi, eq_fin5to7_of_lt hj, blockMat_apply_11]
      change z.1 (fin5to7 _) (fin5to7 _) = 0
      exact (mem_borderU z.1).mp hzU _ _
    · rw [eq_fin5to7_of_lt hi, eq_fin2to7_of_not_lt hj, blockMat_apply_12]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin5to7_of_lt hj, blockMat_apply_21]
    · rw [eq_fin2to7_of_not_lt hi, eq_fin2to7_of_not_lt hj, blockMat_apply_22]
  rw [hEq]
  change embAInV K A + embBInV K B + embDInV K D ∈ D1 σ
  exact (D1 σ).add_mem ((D1 σ).add_mem (embA_mem_D1 σ hspan A)
    (embB_mem_D1 σ hspan B)) (embD_mem_D1 σ hspan D)

/-- The top-left functional `σ` extended by zero on the border. -/
noncomputable def sigmaV (σ : Module.Dual K (KSpace K)) : Vmon K →ₗ[K] K :=
  σ.comp (topLeftV K)

@[simp] lemma topLeftV_embKSToV (C : KSpace K) :
    topLeftV K (embKSToV K C) = C := by
  apply Subtype.ext
  exact topLeft_emb5 C.1

lemma D1_le_ker_sigmaV (σ : Module.Dual K (KSpace K)) :
    D1 σ ≤ LinearMap.ker (sigmaV σ) := by
  rw [D1]
  apply Submodule.span_le.mpr
  rintro v ⟨z, hz, z', hz', rfl⟩
  change sigmaV σ (z - z') = 0
  rw [map_sub]
  have hz1 : sigmaV σ z = 1 := by
    change σ (topLeftV K z) = 1
    exact hz.2
  have hz'1 : sigmaV σ z' = 1 := by
    change σ (topLeftV K z') = 1
    exact hz'.2
  rw [hz1, hz'1, sub_self]

lemma ker_sigmaV_le_D1 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) :
    LinearMap.ker (sigmaV σ) ≤ D1 σ := by
  intro M hM
  have hσM : σ (topLeftV K M) = 0 := hM
  let C : KSpace K := topLeftV K M
  have hC : σ C = 0 := hσM
  have hEmb : embKSToV K C ∈ D1 σ := embKSToV_mem_D1_of_ker σ hspan hC
  have hR : M - embKSToV K C ∈ borderUInVSub K := by
    change (M - embKSToV K C).1 ∈ borderU K
    change topLeftLin K (M.1 - (embKSToV K C).1) = 0
    rw [map_sub]
    have htop : topLeftLin K M.1 = C.1 := rfl
    have hembtop : topLeftLin K (embKSToV K C).1 = C.1 := topLeft_emb5 C.1
    rw [htop, hembtop, sub_self]
  have hRmem : M - embKSToV K C ∈ D1 σ :=
    borderUInV_le_D1 σ hspan hR
  have hsum : (M - embKSToV K C) + embKSToV K C = M := by abel
  rw [← hsum]
  exact (D1 σ).add_mem hRmem hEmb

theorem D1_eq_ker_sigmaV [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) :
    D1 σ = LinearMap.ker (sigmaV σ) :=
  le_antisymm (D1_le_ker_sigmaV σ) (ker_sigmaV_le_D1 σ hspan)

theorem finrank_D1_eq_43 [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hspan : Submodule.span K (Ssigma σ) = ⊤) :
    Module.finrank K (D1 σ) = 43 := by
  rw [D1_eq_ker_sigmaV σ hspan]
  obtain ⟨C, hC⟩ := Ssigma_nonempty_of_span_top σ hspan
  have hsurj : Function.Surjective (sigmaV σ) := by
    intro a
    refine ⟨a • embKSToV K C, ?_⟩
    have hemb : sigmaV σ (embKSToV K C) = 1 := by
      change σ (topLeftV K (embKSToV K C)) = 1
      rw [topLeftV_embKSToV]
      exact hC.1
    rw [map_smul, hemb, smul_eq_mul, mul_one]
  have h := finrank_ker_of_surjective (K := K) (sigmaV σ) hsurj
  rw [finrank_Vmon, Module.finrank_self] at h
  exact h

end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

/-- Assembling the dimension half of `lem:cover11` into `Cover11Statement`,
given the spanning half for every nonzero functional killing `K^{(1)}`. -/
theorem cover11_from_span [CharP K 2]
    (hspanAll : ∀ σ : Module.Dual K (KSpace K), σ ≠ 0 → KillsKOne σ →
      Submodule.span K (Ssigma σ) = ⊤) :
    Cover11Statement K := by
  intro σ hne hkill
  have hspan := hspanAll σ hne hkill
  exact ⟨hspan, finrank_D1_eq_43 σ hspan⟩

theorem cover11_dim_half [CharP K 2] (σ : Module.Dual K (KSpace K))
    (hkill : KillsKOne σ) (hspan : Submodule.span K (Ssigma σ) = ⊤) :
    Module.finrank K (D1 σ) = 43 :=
  finrank_D1_eq_43 σ hspan

end Monomial
end ZpdAffineRank
