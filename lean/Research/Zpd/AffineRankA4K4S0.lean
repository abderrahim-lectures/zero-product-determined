import Research.Zpd.AffineRankA4Statements
import Research.Zpd.AffineRankA4TwoSpace
import Research.Zpd.AffineRankA4Bound
import Research.Zpd.AffineRankA4RankOnePlane
import Research.Zpd.AffineRankA4Integrate

/-!
# `thm:a4-s0` for `K₄` over fields with at least three elements

This file develops the elementary linear-algebraic proof of Theorem
`thm:a4-s0` of `zpd-affine-rank-a4.tex` (equivalently §3.2 of the p38
repair report), conditional on the rank-one plane lemma
`Statement_lem_rank_one_plane`.  The proof is stated for fields containing
at least three elements, expressed as the existence of `c : K` with
`c ≠ 0` and `c ≠ 1`; this covers both finite fields `|K| ≥ 3` and all
infinite fields.
-/

open Matrix ZpdPaperAudit
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

namespace ZpdA4S0

variable {K : Type*} [Field K]

abbrev Mat33 (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Mat42 (K : Type*) := Matrix (Fin 4) (Fin 2) K

/-! ## Dot products and coordinate embeddings -/

/-- Standard dot product on `K^n`. -/
def dprod {n : ℕ} (a b : Fin n → K) : K :=
  ∑ i : Fin n, a i * b i

@[simp] lemma dprod_zero_left {n : ℕ} (b : Fin n → K) :
    dprod (0 : Fin n → K) b = 0 := by
  simp only [dprod, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

@[simp] lemma dprod_zero_right {n : ℕ} (a : Fin n → K) :
    dprod a (0 : Fin n → K) = 0 := by
  simp only [dprod, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma dprod_add_left {n : ℕ} (a a' b : Fin n → K) :
    dprod (a + a') b = dprod a b + dprod a' b := by
  simp only [dprod, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dprod_add_right {n : ℕ} (a b b' : Fin n → K) :
    dprod a (b + b') = dprod a b + dprod a b' := by
  simp only [dprod, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dprod_smul_left {n : ℕ} (c : K) (a b : Fin n → K) :
    dprod (c • a) b = c * dprod a b := by
  simp only [dprod, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dprod_smul_right {n : ℕ} (c : K) (a b : Fin n → K) :
    dprod a (c • b) = c * dprod a b := by
  simp only [dprod, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dprod_single_left {n : ℕ} (i : Fin n) (c : K) (b : Fin n → K) :
    dprod (Pi.single i c) b = c * b i := by
  rw [dprod, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
  · intro j _ hj
    simp only [Pi.single_eq_of_ne hj, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma dprod_single_right {n : ℕ} (i : Fin n) (c : K) (b : Fin n → K) :
    dprod b (Pi.single i c) = b i * c := by
  have hcomm : dprod b (Pi.single i c) = dprod (Pi.single i c) b := by
    simp only [dprod]
    congr 1
    ext k
    exact mul_comm _ _
  rw [hcomm, dprod_single_left]
  exact mul_comm c (b i)

lemma dprod_eq_zero_of_forall {n : ℕ} {a : Fin n → K}
    (h : ∀ b : Fin n → K, dprod a b = 0) : a = 0 := by
  funext i
  have hi := h (Pi.single i 1)
  rw [dprod_single_right] at hi
  rw [mul_one] at hi
  exact hi

lemma exists_dprod_ne_zero_of_ne_zero {n : ℕ} {a : Fin n → K} (ha : a ≠ 0) :
    ∃ b : Fin n → K, dprod a b ≠ 0 := by
  by_contra h
  push Not at h
  exact ha (dprod_eq_zero_of_forall h)

/-- Row embedding `Fin 4 → Fin 7`. -/
def row4to7 (i : Fin 4) : Fin 7 := Fin.castLE (by norm_num : 4 ≤ 7) i

/-- Row embedding `Fin 3 → Fin 7` placing rows in positions `4,5,6`. -/
def row3to7 (i : Fin 3) : Fin 7 := Fin.natAdd 4 i

/-- Column embedding `Fin 2 → Fin 3` placing columns in positions `1,2`. -/
def col2to3 (j : Fin 2) : Fin 3 := Fin.succ j

@[simp] lemma row4to7_val (i : Fin 4) : (row4to7 i : ℕ) = (i : ℕ) := rfl
@[simp] lemma row3to7_val (i : Fin 3) : (row3to7 i : ℕ) = 4 + (i : ℕ) := rfl
@[simp] lemma col2to3_val (j : Fin 2) : (col2to3 j : ℕ) = (j : ℕ) + 1 := rfl

lemma row4to7_lt4 (i : Fin 4) : (row4to7 i : ℕ) < 4 := i.isLt
lemma row3to7_ge4 (i : Fin 3) : 4 ≤ (row3to7 i : ℕ) := Nat.le_add_right 4 (i : ℕ)
lemma row3to7_lt7 (i : Fin 3) : (row3to7 i : ℕ) < 7 := by
  simpa [row3to7_val] using Nat.add_lt_add_left i.isLt 4

/-! ## The `P ⊕ B` decomposition of `K₄` -/

/-- The `P`-component `X : M_{4×2}` of a `7 × 3` matrix: rows `0..3`, columns `1,2`. -/
def K4P (A : Mat73 K) : Mat42 K :=
  fun i j => A (row4to7 i) (col2to3 j)

/-- The `B`-component `Y : M_{3×3}` of a `7 × 3` matrix: rows `4..6`, columns `0..2`. -/
def K4B (A : Mat73 K) : Mat33 K :=
  fun i j => A (row3to7 i) j

/-- Embedding of `M_{4×2}` into the top-right `P`-block of `M_{7×3}`. -/
def embP (X : Mat42 K) : Mat73 K :=
  fun i j =>
    if hi : (i : ℕ) < 4 then
      if hj : (j : ℕ) = 1 then X ⟨(i : ℕ), hi⟩ 0
      else if hj2 : (j : ℕ) = 2 then X ⟨(i : ℕ), hi⟩ 1
      else 0
    else 0

/-- Embedding of `M_{3×3}` into the bottom `B`-block of `M_{7×3}`. -/
def embB (Y : Mat33 K) : Mat73 K :=
  fun i j =>
    if hi : 4 ≤ (i : ℕ) then
      Y ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ j
    else 0

/-- Linear map `X ↦ embP X`. -/
def embPLinear : Mat42 K →ₗ[K] Mat73 K where
  toFun := embP
  map_add' X Z := by
    funext i j
    simp only [embP, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c X := by
    funext i j
    simp only [embP, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

/-- Linear map `Y ↦ embB Y`. -/
def embBLinear : Mat33 K →ₗ[K] Mat73 K where
  toFun := embB
  map_add' Y Z := by
    funext i j
    simp only [embB, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Y := by
    funext i j
    simp only [embB, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp] lemma embPLinear_apply (X : Mat42 K) : embPLinear X = embP X := rfl
@[simp] lemma embBLinear_apply (Y : Mat33 K) : embBLinear Y = embB Y := rfl

lemma row4to7_mk (i : Fin 7) (hi : (i : ℕ) < 4) :
    row4to7 (⟨(i : ℕ), hi⟩ : Fin 4) = i := by
  apply Fin.ext
  rfl

lemma row3to7_mk (i : Fin 7) (hi : 4 ≤ (i : ℕ)) :
    row3to7 (⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ : Fin 3) = i := by
  apply Fin.ext
  simp only [row3to7_val]
  exact Nat.add_sub_of_le hi

@[simp] lemma K4P_embP (X : Mat42 K) : K4P (embP X) = X := by
  ext i j
  fin_cases j <;> simp [K4P, embP, col2to3, row4to7, Fin.castLE]

@[simp] lemma K4P_embB (Y : Mat33 K) : K4P (embB Y) = 0 := by
  ext i j
  change embB Y (row4to7 i) (col2to3 j) = 0
  unfold embB
  have hnot : ¬ 4 ≤ (row4to7 i : ℕ) := Nat.not_le.mpr (row4to7_lt4 i)
  rw [dif_neg hnot]

@[simp] lemma K4B_embP (X : Mat42 K) : K4B (embP X) = 0 := by
  ext i j
  change embP X (row3to7 i) j = 0
  unfold embP
  have hnot : ¬ ((row3to7 i : ℕ) < 4) := Nat.not_lt.mpr (row3to7_ge4 i)
  rw [dif_neg hnot]

@[simp] lemma K4B_embB (Y : Mat33 K) : K4B (embB Y) = Y := by
  ext i j
  change embB Y (row3to7 i) j = Y i j
  unfold embB
  have hle : 4 ≤ (row3to7 i : ℕ) := row3to7_ge4 i
  rw [dif_pos hle]
  have hidx : (⟨(row3to7 i : ℕ) - 4,
      Nat.sub_lt_left_of_lt_add hle (row3to7 i).isLt⟩ : Fin 3) = i := by
    apply Fin.ext
    simp only [row3to7_val]
    exact Nat.add_sub_cancel_left 4 (i : ℕ)
  rw [hidx]

lemma mem_paperK4_iff (A : Mat73 K) :
    A ∈ paperK4 (K := K) ↔
      A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 3 0 = 0 ∧
        A 4 0 + A 5 1 + A 6 2 = 0 := by
  simpa [paperK4] using ZpdAffineRankA4.mem_K4_iff (K := K) A

lemma K4_top_col_zero {A : Mat73 K} (hA : A ∈ paperK4 (K := K)) (i : Fin 4) :
    A (row4to7 i) 0 = 0 := by
  rw [mem_paperK4_iff] at hA
  fin_cases i
  · simpa [row4to7] using hA.1
  · simpa [row4to7] using hA.2.1
  · simpa [row4to7] using hA.2.2.1
  · simpa [row4to7] using hA.2.2.2.1

lemma K4_trace_B {A : Mat73 K} (hA : A ∈ paperK4 (K := K)) :
    Matrix.trace (K4B A) = 0 := by
  rw [mem_paperK4_iff] at hA
  have h4 : row3to7 (0 : Fin 3) = (4 : Fin 7) := by
    apply Fin.ext; norm_num [row3to7]
  have h5 : row3to7 (1 : Fin 3) = (5 : Fin 7) := by
    apply Fin.ext; norm_num [row3to7]
  have h6 : row3to7 (2 : Fin 3) = (6 : Fin 7) := by
    apply Fin.ext; norm_num [row3to7]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, K4B, h4, h5, h6]
  exact hA.2.2.2.2

lemma K4_decomp {A : Mat73 K} (hA : A ∈ paperK4 (K := K)) :
    A = embP (K4P A) + embB (K4B A) := by
  ext i j
  simp only [Matrix.add_apply]
  by_cases hi : (i : ℕ) < 4
  · have hzero_top : A i 0 = 0 := by
      have hfin : row4to7 (⟨(i : ℕ), hi⟩ : Fin 4) = i := row4to7_mk i hi
      have hmem := K4_top_col_zero hA (⟨(i : ℕ), hi⟩ : Fin 4)
      rw [hfin] at hmem
      exact hmem
    have hBzero : embB (K4B A) i j = 0 := by
      unfold embB
      have hnot : ¬ 4 ≤ (i : ℕ) := Nat.not_le.mpr hi
      rw [dif_neg hnot]
    have hP : embP (K4P A) i j = A i j := by
      unfold embP
      rw [dif_pos hi]
      have hfin : row4to7 (⟨(i : ℕ), hi⟩ : Fin 4) = i := row4to7_mk i hi
      fin_cases j <;> simp [col2to3, K4P, hfin, hzero_top]
    rw [hP, hBzero, add_zero]
  · have hPzero : embP (K4P A) i j = 0 := by
      unfold embP
      rw [dif_neg hi]
    have hB : embB (K4B A) i j = A i j := by
      unfold embB K4B
      have hle : 4 ≤ (i : ℕ) := Nat.le_of_not_gt hi
      rw [dif_pos hle]
      have hfin := row3to7_mk i hle
      rw [hfin]
    rw [hPzero, hB, zero_add]

lemma embP_mem_K4 (X : Mat42 K) : embP X ∈ paperK4 (K := K) := by
  rw [mem_paperK4_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [embP]

lemma embB_mem_K4 (Y : Mat33 K) (hY : Matrix.trace Y = 0) :
    embB Y ∈ paperK4 (K := K) := by
  rw [mem_paperK4_iff]
  have h0 : ¬ 4 ≤ ((0 : Fin 7) : ℕ) := by norm_num
  have h1 : ¬ 4 ≤ ((1 : Fin 7) : ℕ) := by norm_num
  have h2 : ¬ 4 ≤ ((2 : Fin 7) : ℕ) := by norm_num
  have h3 : ¬ 4 ≤ ((3 : Fin 7) : ℕ) := by norm_num
  have h4 : 4 ≤ ((4 : Fin 7) : ℕ) := by norm_num
  have h5 : 4 ≤ ((5 : Fin 7) : ℕ) := by norm_num
  have h6 : 4 ≤ ((6 : Fin 7) : ℕ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [embB, h0]
  · simp [embB, h1]
  · simp [embB, h2]
  · simp [embB, h3]
  · have h00 : (⟨((4 : Fin 7) : ℕ) - 4,
        Nat.sub_lt_left_of_lt_add h4 (4 : Fin 7).isLt⟩ : Fin 3) = 0 := by
      apply Fin.ext; norm_num
    have h11 : (⟨((5 : Fin 7) : ℕ) - 4,
        Nat.sub_lt_left_of_lt_add h5 (5 : Fin 7).isLt⟩ : Fin 3) = 1 := by
      apply Fin.ext; norm_num
    have h22 : (⟨((6 : Fin 7) : ℕ) - 4,
        Nat.sub_lt_left_of_lt_add h6 (6 : Fin 7).isLt⟩ : Fin 3) = 2 := by
      apply Fin.ext; norm_num
    simp only [embB, h4, h5, h6, dif_pos, h00, h11, h22]
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hY

/-- Solution set `C₀ = K_{e₀}`: first column of the bottom block vanishes. -/
def col0K4 (A : Mat73 K) : Fin 3 → K :=
  fun i => A (row3to7 i) 0

lemma mem_C0_iff (A : Mat73 K) :
    (A ∈ paperK4 (K := K) ∧ col0K4 A = 0) ↔
      A ∈ paperK4 (K := K) ∧ A 4 0 = 0 ∧ A 5 0 = 0 ∧ A 6 0 = 0 := by
  constructor
  · rintro ⟨hA, h0⟩
    refine ⟨hA, ?_, ?_, ?_⟩
    · have := congrFun h0 0
      simpa [col0K4, row3to7] using this
    · have := congrFun h0 1
      simpa [col0K4, row3to7] using this
    · have := congrFun h0 2
      simpa [col0K4, row3to7] using this
  · rintro ⟨hA, h0, h1, h2⟩
    refine ⟨hA, ?_⟩
    funext i
    fin_cases i <;> simp [col0K4, row3to7, h0, h1, h2]

/-! ## Matrix pairings and their dual equivalences -/

/-- Entrywise pairing of two matrices of the same shape. -/
def mPair {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : K :=
  ∑ i : m, ∑ j : n, A i j * B i j

lemma mPair_add_left {m n : Type*} [Fintype m] [Fintype n]
    (A A' B : Matrix m n K) :
    mPair (A + A') B = mPair A B + mPair A' B := by
  simp only [mPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma mPair_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B B' : Matrix m n K) :
    mPair A (B + B') = mPair A B + mPair A B' := by
  simp only [mPair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma mPair_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : K) (A B : Matrix m n K) :
    mPair (c • A) B = c * mPair A B := by
  simp only [mPair, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma mPair_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : K) (A B : Matrix m n K) :
    mPair A (c • B) = c * mPair A B := by
  simp only [mPair, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma mPair_zero_left {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n K) : mPair (0 : Matrix m n K) B = 0 := by
  simp only [mPair, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

lemma mPair_zero_right {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) : mPair A (0 : Matrix m n K) = 0 := by
  simp only [mPair, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

lemma matrix_single_eq_smul_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a : K) :
    Matrix.single i j a = a • (Matrix.single i j (1 : K)) := by
  ext p q
  by_cases hp : p = i <;> by_cases hq : q = j <;>
    simp [Matrix.single, hp, hq]

lemma mPair_single_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (i : m) (j : n) :
    mPair A (Matrix.single i j (1 : K)) = A i j := by
  classical
  rw [mPair, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Matrix.single_apply]
      simp only [and_self, if_true, mul_one]
    · intro q _ hq
      rw [Matrix.single_apply, if_neg (by intro h; exact hq h.2.symm), mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ j) hq
  · intro p _ hp
    have hsum : (∑ q : n, A p q * Matrix.single i j (1 : K) p q) = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      rw [Matrix.single_apply, if_neg (by intro h; exact hp h.1.symm), mul_zero]
    rw [hsum]
  · intro hp
    exact absurd (Finset.mem_univ i) hp

lemma mPair_single_right_of_ne {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (i : m) (j : n) {p : m} {q : n}
    (hp : p ≠ i) :
    mPair A (Matrix.single p q (1 : K)) = A p q := by
  exact mPair_single_right A p q

/-- The linear map `A ↦ (B ↦ mPair A B)`, a matrix-space analogue of the dot
product. -/
def mPairLeftLin {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n K →ₗ[K] Module.Dual K (Matrix m n K) where
  toFun A :=
    { toFun := fun B => mPair A B
      map_add' := mPair_add_right A
      map_smul' := fun c B => mPair_smul_right c A B }
  map_add' A A' := by
    apply LinearMap.ext
    intro B
    exact mPair_add_left A A' B
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    exact mPair_smul_left c A B

lemma mPairLeftLin_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    Function.Injective (mPairLeftLin (K := K) (m := m) (n := n)) := by
  intro A A' h
  have hsub : mPairLeftLin (K := K) (m := m) (n := n) (A - A') = 0 := by
    rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  ext i j
  have hval := congrArg (fun φ : Module.Dual K (Matrix m n K) =>
      φ (Matrix.single i j (1 : K))) hsub
  change mPair (A - A') (Matrix.single i j (1 : K)) = 0 at hval
  rw [mPair_single_right] at hval
  simpa using hval

lemma mPairLeftLin_surjective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    Function.Surjective (mPairLeftLin (K := K) (m := m) (n := n)) := by
  intro φ
  let A : Matrix m n K := fun i j => φ (Matrix.single i j (1 : K))
  refine ⟨A, ?_⟩
  apply LinearMap.ext
  intro B
  change mPair A B = φ B
  refine Matrix.induction_on' B ?_ ?_ ?_
  · rw [mPair_zero_right, map_zero]
  · intro P Q hP hQ
    rw [mPair_add_right, hP, hQ, map_add]
  · intro i j a
    have hsingle : mPair A (Matrix.single i j a) = a * A i j := by
      rw [matrix_single_eq_smul_one, mPair_smul_right, mPair_single_right]
    have hsm : Matrix.single i j a = a • (Matrix.single i j (1 : K)) :=
      matrix_single_eq_smul_one i j a
    rw [hsingle, hsm, map_smul]
    simp only [A, smul_eq_mul]

/-- Entrywise pairing identifies a finite matrix space with its dual. -/
noncomputable def matrixDualEquiv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    Matrix m n K ≃ₗ[K] Module.Dual K (Matrix m n K) :=
  LinearEquiv.ofBijective (mPairLeftLin (K := K) (m := m) (n := n))
    ⟨mPairLeftLin_injective, mPairLeftLin_surjective⟩

@[simp] lemma matrixDualEquiv_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A B : Matrix m n K) :
    matrixDualEquiv A B = mPair A B := rfl

/-- Orthogonal complement of a submodule under a nondegenerate pairing. -/
def orthoOfEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] Module.Dual K V) (S : Submodule K V) : Submodule K V :=
  S.dualAnnihilator.comap e.toLinearMap

lemma mem_orthoOfEquiv_iff {V : Type*} [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] Module.Dual K V) (S : Submodule K V) (x : V) :
    x ∈ orthoOfEquiv e S ↔ ∀ s ∈ S, e x s = 0 := by
  simp only [orthoOfEquiv, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  rfl

lemma finrank_orthoOfEquiv_add {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (e : V ≃ₗ[K] Module.Dual K V) (S : Submodule K V) :
    Module.finrank K (orthoOfEquiv e S) + Module.finrank K S =
      Module.finrank K V := by
  let O := orthoOfEquiv e S
  let T := S.dualAnnihilator
  -- The linear equivalence `O ≃ T` induced by `e`.
  let f : O →ₗ[K] T :=
    { toFun := fun x => ⟨e x.1, by
        have hx := (mem_orthoOfEquiv_iff e S x.1).mp x.2
        rw [Submodule.mem_dualAnnihilator]
        intro s hs
        exact hx s hs⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp only [Submodule.coe_add]
        exact map_add e x.1 y.1
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp only [Submodule.coe_smul]
        exact map_smul e c x.1 }
  have hf_inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    exact congrArg Subtype.val h
  have hf_surj : Function.Surjective f := by
    intro y
    refine ⟨⟨e.symm y.1, ?_⟩, ?_⟩
    · rw [mem_orthoOfEquiv_iff]
      intro s hs
      have hy : y.1 s = 0 := (Submodule.mem_dualAnnihilator y.1).mp y.2 s hs
      change e (e.symm y.1) s = 0
      rw [e.apply_symm_apply]
      exact hy
    · apply Subtype.ext
      change e (e.symm y.1) = y.1
      exact e.apply_symm_apply y.1
  let eqv : O ≃ₗ[K] T := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hdim : Module.finrank K T = Module.finrank K O := eqv.finrank_eq.symm
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := K) (V := V) S
  change Module.finrank K S + Module.finrank K T = Module.finrank K V at hdual
  rw [add_comm, ← hdim]
  exact hdual

/-! ## The dot product separation lemma -/

lemma eq_sum_single_fin {n : ℕ} (v : Fin n → K) :
    v = ∑ j : Fin n, v j • (Pi.single j (1 : K) : Fin n → K) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ hj
    simp only [Pi.smul_apply, Pi.single_apply, if_neg (Ne.symm hj), smul_eq_mul, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma dprod_eq_functional_rep {n : ℕ} (ψ : (Fin n → K) →ₗ[K] K) :
    ∃ c : Fin n → K, ∀ v : Fin n → K, dprod c v = ψ v := by
  refine ⟨fun i => ψ (Pi.single i (1 : K)), ?_⟩
  intro v
  calc
    dprod (fun i => ψ (Pi.single i (1 : K))) v
        = ∑ i : Fin n, v i * ψ (Pi.single i (1 : K)) := by
          simp only [dprod]
          apply Finset.sum_congr rfl
          intro i _
          exact mul_comm _ _
    _ = ∑ i : Fin n, ψ (v i • (Pi.single i (1 : K) : Fin n → K)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          simp only [smul_eq_mul, mul_one]
    _ = ψ (∑ i : Fin n, v i • (Pi.single i (1 : K) : Fin n → K)) := by
          rw [map_sum]
    _ = ψ v := by rw [← eq_sum_single_fin v]

lemma exists_dprod_separating {n : ℕ} {S : Submodule K (Fin n → K)}
    {b : Fin n → K} (hb : b ∉ S) :
    ∃ c : Fin n → K, (∀ s ∈ S, dprod c s = 0) ∧ dprod c b ≠ 0 := by
  obtain ⟨φ, hφb, hφS⟩ := Submodule.exists_le_ker_of_notMem hb
  obtain ⟨c, hc⟩ := dprod_eq_functional_rep (K := K) φ
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    rw [hc s]
    exact (LinearMap.mem_ker).mp (hφS hs)
  · rw [hc b]
    exact hφb

/-! ## Rank-one matrices, `rank ≤ 2`, and the trace-zero block `sl₃` -/

lemma tp3_def (A B : Mat33 K) : mPair A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := rfl
lemma tp42_def (A B : Mat42 K) : mPair A B = ∑ i : Fin 4, ∑ j : Fin 2, A i j * B i j := rfl

def outer3 (u v : Fin 3 → K) : Mat33 K := Matrix.vecMulVec u v
def outer42 (a u : Fin 4 → K) (v : Fin 2 → K) : Mat42 K := Matrix.vecMulVec a v

lemma mPair_outer3 (u v : Fin 3 → K) (Y : Mat33 K) :
    mPair (outer3 u v) Y = dprod u (Y.mulVec v) := by
  simp only [mPair, outer3, Matrix.vecMulVec_apply, dprod, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma mPair_outer42 (a : Fin 4 → K) (v : Fin 2 → K) (X : Mat42 K) :
    mPair (Matrix.vecMulVec a v) X = dprod a (X.mulVec v) := by
  simp only [mPair, Matrix.vecMulVec_apply, dprod, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A `7 × 3` matrix annihilating a nonzero vector has rank at most two. -/
lemma rank_le_two_of_mulVec_eq_zero (A : Mat73 K) {v : Fin 3 → K}
    (hv : v ≠ 0) (hAv : A.mulVec v = 0) : Matrix.rank A ≤ 2 := by
  let f : (Fin 3 → K) →ₗ[K] (Fin 7 → K) := A.mulVecLin
  have hmem : v ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    exact hAv
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have : v ∈ (⊥ : Submodule K (Fin 3 → K)) := by
      rw [← hbot]
      exact hmem
    exact hv (by simpa using this)
  have hpos : 0 < Module.finrank K (LinearMap.ker f) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, hmem⟩, by intro hv0; exact hv (congrArg Subtype.val hv0)⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank K f.range = Matrix.rank A := Matrix.finrank_range_mulVecLin A
  have hdom : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun (R := K) (n := 3)
  rw [hrange, hdom] at hrn
  linarith

/-- The trace-zero subspace `sl₃ ⊆ M₃(K)`. -/
def sl3 : Submodule K (Mat33 K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) K K)

lemma mem_sl3_iff (Y : Mat33 K) : Y ∈ sl3 (K := K) ↔ Matrix.trace Y = 0 := by
  simp only [sl3, LinearMap.mem_ker, Matrix.traceLinearMap_apply]

lemma finrank_sl3 : Module.finrank K (sl3 (K := K)) = 8 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin 3) K K) := by
    intro a
    refine ⟨Matrix.single 0 0 a, ?_⟩
    simp [Matrix.trace, Matrix.diag, Matrix.single]
  have hrange : LinearMap.range (Matrix.traceLinearMap (Fin 3) K K) = ⊤ :=
    LinearMap.range_eq_top_of_surjective _ hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 3) K K)
  rw [hrange, finrank_top, Module.finrank_self] at hrn
  have hMat : Module.finrank K (Mat33 K) = 9 := by
    rw [Module.finrank_matrix]
    norm_num
  rw [hMat] at hrn
  change 1 + Module.finrank K (sl3 (K := K)) = 9 at hrn
  linarith

/-- Multiplication of a `3 × 3` matrix by a fixed vector. -/
def mulVecRight3 (v : Fin 3 → K) : Mat33 K →ₗ[K] (Fin 3 → K) where
  toFun Y := Y.mulVec v
  map_add' Y Z := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c Y := by
    ext i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma mem_mulVecRight3_ker_iff (v : Fin 3 → K) (Y : Mat33 K) :
    Y ∈ LinearMap.ker (mulVecRight3 (K := K) v) ↔ Y.mulVec v = 0 := by
  simp only [LinearMap.mem_ker, mulVecRight3, LinearMap.coe_mk, AddHom.coe_mk]

/-- The block `B_λ = {Y ∈ sl₃ : Y λ = 0}`. -/
def Bblock (lam : Fin 3 → K) : Submodule K (Mat33 K) :=
  sl3 (K := K) ⊓ LinearMap.ker (mulVecRight3 (K := K) lam)

lemma mem_Bblock_iff (lam : Fin 3 → K) (Y : Mat33 K) :
    Y ∈ Bblock (K := K) lam ↔ Matrix.trace Y = 0 ∧ Y.mulVec lam = 0 := by
  constructor
  · intro h
    rw [Bblock, Submodule.mem_inf] at h
    exact ⟨(mem_sl3_iff Y).mp h.1, (mem_mulVecRight3_ker_iff lam Y).mp h.2⟩
  · rintro ⟨ht, hv⟩
    rw [Bblock, Submodule.mem_inf]
    exact ⟨(mem_sl3_iff Y).mpr ht, (mem_mulVecRight3_ker_iff lam Y).mpr hv⟩

/-- A matrix annihilating `λ` whose trace is `1`. -/
lemma exists_kill_trace_one {lam : Fin 3 → K} (hlam : lam ≠ 0) :
    ∃ T : Mat33 K, T.mulVec lam = 0 ∧ Matrix.trace T = 1 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hlam
  by_cases hq : ∃ q : Fin 3, q ≠ j ∧ lam q ≠ 0
  · obtain ⟨q, hqj, hqne⟩ := hq
    let c : K := lam j / lam q
    let T : Mat33 K := Matrix.single j j 1 - c • Matrix.single j q 1
    refine ⟨T, ?_, ?_⟩
    · have hmul : T.mulVec lam =
          (Matrix.single j j (1 : K)).mulVec lam -
            c • (Matrix.single j q (1 : K)).mulVec lam := by
        simp only [T, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hmul]
      have h1 : (Matrix.single j j (1 : K)).mulVec lam =
          lam j • (Pi.single j (1 : K) : Fin 3 → K) := by
        simpa using Matrix.single_mulVec_eq (α := K) j j (1 : K) lam
      have h2 : (Matrix.single j q (1 : K)).mulVec lam =
          lam q • (Pi.single j (1 : K) : Fin 3 → K) := by
        simpa using Matrix.single_mulVec_eq (α := K) j q (1 : K) lam
      rw [h1, h2, smul_smul]
      have hcq : c * lam q = lam j := by
        simp only [c]
        exact div_mul_cancel₀ (lam j) hqne
      rw [hcq, sub_self]
    · have ht1 : Matrix.trace (Matrix.single j j (1 : K)) = 1 := by
        simpa using Matrix.trace_single_eq_same j (1 : K)
      have ht2 : Matrix.trace (Matrix.single j q (1 : K)) = 0 :=
        Matrix.trace_single_eq_of_ne j q (1 : K) (Ne.symm hqj)
      simp only [T, Matrix.trace_sub, Matrix.trace_smul, ht1, ht2, smul_eq_mul,
        mul_zero, sub_zero]
  · push_neg at hq
    let p : Fin 3 := if j = (0 : Fin 3) then 1 else 0
    have hpj : p ≠ j := by
      fin_cases j <;> simp only [p]
      · norm_num
      · norm_num
      · norm_num
    have hlp : lam p = 0 := hq p hpj
    refine ⟨Matrix.single p p (1 : K), ?_, ?_⟩
    · have h1 : (Matrix.single p p (1 : K)).mulVec lam =
          lam p • (Pi.single p (1 : K) : Fin 3 → K) := by
        simpa using Matrix.single_mulVec_eq (α := K) p p (1 : K) lam
      rw [h1, hlp, zero_smul]
    · simpa using Matrix.trace_single_eq_same p (1 : K)

/-- The range of `Y ↦ Y λ` on `sl₃` is all of `K³` for `λ ≠ 0`. -/
lemma mulVecRight3_sl3_surjective {lam : Fin 3 → K} (hlam : lam ≠ 0) :
    ∀ v : Fin 3 → K, ∃ Y : Mat33 K, Matrix.trace Y = 0 ∧ Y.mulVec lam = v := by
  classical
  intro v
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hlam
  let Z : Mat33 K := fun i k => if k = j then v i / lam j else 0
  have hZ : Z.mulVec lam = v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Z]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      exact div_mul_cancel₀ (v i) hj
    · intro k _ hk
      simp only [if_neg hk, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  obtain ⟨T, hTlam, hTtr⟩ := exists_kill_trace_one (K := K) hlam
  let c := Matrix.trace Z
  refine ⟨Z - c • T, ?_, ?_⟩
  · rw [Matrix.trace_sub, Matrix.trace_smul, hTtr, smul_eq_mul, mul_one]
    exact sub_self _
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hZ, hTlam, smul_zero, sub_zero]

lemma finrank_Bblock {lam : Fin 3 → K} (hlam : lam ≠ 0) :
    Module.finrank K (Bblock (K := K) lam) = 5 := by
  let ψ : sl3 (K := K) →ₗ[K] (Fin 3 → K) :=
    (mulVecRight3 (K := K) lam).comp (sl3 (K := K)).subtype
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨Y, hYtrace, hYv⟩ := mulVecRight3_sl3_surjective (K := K) hlam v
    refine ⟨⟨Y, (mem_sl3_iff Y).mpr hYtrace⟩, ?_⟩
    exact hYv
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top_of_surjective ψ hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_top] at hrn
  have hdom : Module.finrank K (sl3 (K := K)) = 8 := finrank_sl3
  have hcod : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun (R := K) (n := 3)
  rw [hdom, hcod] at hrn
  let e : LinearMap.ker ψ ≃ₗ[K] Bblock (K := K) lam :=
    { toFun := fun X =>
        ⟨X.1.1, by
          rw [mem_Bblock_iff]
          refine ⟨?_, ?_⟩
          · exact (mem_sl3_iff X.1.1).mp X.1.2
          · have h0 : ψ X.1 = 0 := LinearMap.mem_ker.mp X.2
            change X.1.1.mulVec lam = 0 at h0
            exact h0⟩
      invFun := fun Y =>
        ⟨⟨Y.1, (mem_sl3_iff Y.1).mpr ((mem_Bblock_iff lam Y.1).mp Y.2).1⟩, by
          rw [LinearMap.mem_ker]
          change Y.1.mulVec lam = 0
          exact (mem_Bblock_iff lam Y.1).mp Y.2 |>.2⟩
      map_add' := by
        intro X X'
        rfl
      map_smul' := by
        intro c X
        rfl
      left_inv := by
        intro X
        rfl
      right_inv := by
        intro Y
        rfl }
  have hker : Module.finrank K (LinearMap.ker ψ) =
      Module.finrank K (Bblock (K := K) lam) := e.finrank_eq
  rw [hker] at hrn
  linarith

/-! ## The product decomposition of the dual and the `sl₃` dual -/

def K4PLinear : Mat73 K →ₗ[K] Mat42 K where
  toFun := K4P
  map_add' A A' := by
    ext i j
    simp only [K4P, Matrix.add_apply]
  map_smul' c A := by
    ext i j
    simp only [K4P, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

def K4BLinear : Mat73 K →ₗ[K] Mat33 K where
  toFun := K4B
  map_add' A A' := by
    ext i j
    simp only [K4B, Matrix.add_apply]
  map_smul' c A := by
    ext i j
    simp only [K4B, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

noncomputable def K4EquivProd :
    paperK4 (K := K) ≃ₗ[K] Mat42 K × sl3 (K := K) where
  toFun A :=
    (K4P A.1, ⟨K4B A.1, (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩)
  invFun X :=
    ⟨embP X.1 + embB X.2.1,
      add_mem (embP_mem_K4 (K := K) X.1)
        (embB_mem_K4 (K := K) X.2.1 ((mem_sl3_iff X.2.1).mp X.2.2))⟩
  map_add' A A' := by
    apply Prod.ext
    · exact K4PLinear.map_add A.1 A'.1
    · apply Subtype.ext
      exact K4BLinear.map_add A.1 A'.1
  map_smul' c A := by
    apply Prod.ext
    · exact K4PLinear.map_smul c A.1
    · apply Subtype.ext
      exact K4BLinear.map_smul c A.1
  left_inv A := by
    apply Subtype.ext
    change embP (K4P A.1) + embB (K4B A.1) = A.1
    exact (K4_decomp A.2).symm
  right_inv X := by
    apply Prod.ext
    · change K4P (embP X.1 + embB X.2.1) = X.1
      have h := K4PLinear.map_add (embP X.1) (embB X.2.1)
      change K4P (embP X.1 + embB X.2.1) =
        K4P (embP X.1) + K4P (embB X.2.1) at h
      rw [h, K4P_embP, K4P_embB, add_zero]
    · apply Subtype.ext
      change K4B (embP X.1 + embB X.2.1) = X.2.1
      have h := K4BLinear.map_add (embP X.1) (embB X.2.1)
      change K4B (embP X.1 + embB X.2.1) =
        K4B (embP X.1) + K4B (embB X.2.1) at h
      rw [h, K4B_embP, K4B_embB, zero_add]

lemma finrank_paperK4 : Module.finrank K (paperK4 (K := K)) = 16 := by
  have h := (K4EquivProd (K := K)).finrank_eq
  rw [Module.finrank_prod] at h
  have h42 : Module.finrank K (Mat42 K) = 8 := by
    rw [Module.finrank_matrix]
    norm_num
  have h33 : Module.finrank K (sl3 (K := K)) = 8 := finrank_sl3
  rw [h42, h33] at h
  norm_num at h
  exact h

/-- The dual of the trace-zero block, identified with a matrix quotient via `funSl3`. -/
abbrev Bdual (K : Type*) [Field K] := Module.Dual K (sl3 (K := K))

/-- The functional on `sl₃` induced by a `3 × 3` matrix. -/
def funSl3 (M : Mat33 K) : Bdual K where
  toFun Y := mPair M Y.1
  map_add' Y Z := by
    change mPair M (Y.1 + Z.1) = mPair M Y.1 + mPair M Z.1
    rw [mPair_add_right]
  map_smul' c Y := by
    change mPair M (c • Y.1) = c • mPair M Y.1
    rw [mPair_smul_right, smul_eq_mul]

def funSl3Lin : Mat33 K →ₗ[K] Bdual K where
  toFun := funSl3 (K := K)
  map_add' M N := by
    apply LinearMap.ext
    intro Y
    change mPair (M + N) Y.1 = mPair M Y.1 + mPair N Y.1
    rw [mPair_add_left]
  map_smul' c M := by
    apply LinearMap.ext
    intro Y
    change mPair (c • M) Y.1 = c • mPair M Y.1
    rw [mPair_smul_left, smul_eq_mul]

lemma mPair_one_eq_trace (Y : Mat33 K) :
    mPair (1 : Mat33 K) Y = Matrix.trace Y := by
  rw [mPair, Matrix.trace]
  simp only [Matrix.one_apply, Matrix.diag_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp only [if_true, one_mul]
  · intro i _ hij
    rw [if_neg hij, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma mem_sl3_ortho_iff (M : Mat33 K) :
    (∀ Y : Mat33 K, Matrix.trace Y = 0 → mPair M Y = 0) ↔
      ∃ c : K, M = c • (1 : Mat33 K) := by
  constructor
  · intro hM
    let O := orthoOfEquiv (matrixDualEquiv (K := K) (m := Fin 3) (n := Fin 3))
      (sl3 (K := K))
    have hMO : M ∈ O := by
      rw [mem_orthoOfEquiv_iff]
      intro Y hY
      rw [matrixDualEquiv_apply]
      exact hM Y ((mem_sl3_iff Y).mp hY)
    have hdimorth : Module.finrank K O = 1 := by
      have hsum := finrank_orthoOfEquiv_add
        (matrixDualEquiv (K := K) (m := Fin 3) (n := Fin 3)) (sl3 (K := K))
      rw [finrank_sl3] at hsum
      have hMat : Module.finrank K (Mat33 K) = 9 := by
        rw [Module.finrank_matrix]
        norm_num
      rw [hMat] at hsum
      linarith
    have hspan_le : Submodule.span K ({(1 : Mat33 K)} : Set (Mat33 K)) ≤ O := by
      apply Submodule.span_le.mpr
      rintro Q rfl
      change (1 : Mat33 K) ∈ orthoOfEquiv
        (matrixDualEquiv (K := K) (m := Fin 3) (n := Fin 3)) (sl3 (K := K))
      rw [mem_orthoOfEquiv_iff]
      intro Y hY
      rw [matrixDualEquiv_apply, mPair_one_eq_trace]
      exact (mem_sl3_iff Y).mp hY
    have hspan_finrank : Module.finrank K
        (Submodule.span K ({(1 : Mat33 K)} : Set (Mat33 K))) = 1 := by
      have hne : (1 : Mat33 K) ≠ 0 := by
        intro h
        have h00 := congrFun (congrFun h 0) 0
        simp only [Matrix.one_apply, Matrix.zero_apply, if_pos rfl] at h00
        exact one_ne_zero h00
      rw [finrank_span_singleton hne]
    have hspan_eq : Submodule.span K ({(1 : Mat33 K)} : Set (Mat33 K)) = O := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      rw [hdimorth, hspan_finrank]
    have hMspan : M ∈ Submodule.span K ({(1 : Mat33 K)} : Set (Mat33 K)) := by
      rw [hspan_eq]
      exact hMO
    rw [Submodule.mem_span_singleton] at hMspan
    obtain ⟨a, ha⟩ := hMspan
    exact ⟨a, ha.symm⟩
  · rintro ⟨c, rfl⟩ Y hY
    rw [mPair_smul_left, mPair_one_eq_trace, hY, mul_zero]

lemma funSl3_eq_iff (M N : Mat33 K) :
    funSl3 (K := K) M = funSl3 (K := K) N ↔
      ∃ c : K, M - N = c • (1 : Mat33 K) := by
  constructor
  · intro h
    have hsub : ∀ Y : Mat33 K, Matrix.trace Y = 0 → mPair (M - N) Y = 0 := by
      intro Y hY
      have h1 := congrArg (fun ψ : Bdual K => ψ ⟨Y, (mem_sl3_iff Y).mpr hY⟩) h
      change mPair M Y = mPair N Y at h1
      have hmul : mPair (M - N) Y = mPair M Y - mPair N Y := by
        simp only [mPair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hmul, h1, sub_self]
    exact (mem_sl3_ortho_iff (M - N)).mp hsub
  · rintro ⟨c, hc⟩
    apply LinearMap.ext
    intro Y
    change mPair M Y.1 = mPair N Y.1
    have hMN : M = N + c • (1 : Mat33 K) := by
      have h1 : M = (M - N) + N := (sub_add_cancel M N).symm
      rw [hc] at h1
      rw [h1, add_comm]
    have hYtr : Matrix.trace Y.1 = 0 := (mem_sl3_iff Y.1).mp Y.2
    rw [hMN, mPair_add_left, mPair_smul_left, mPair_one_eq_trace, hYtr,
      mul_zero, add_zero]

lemma funSl3_surjective : Function.Surjective (funSl3Lin (K := K)) := by
  intro ψ
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := sl3 (K := K)) ψ
  let e := matrixDualEquiv (K := K) (m := Fin 3) (n := Fin 3)
  let M : Mat33 K := e.symm g
  refine ⟨M, ?_⟩
  apply LinearMap.ext
  intro Y
  change mPair M Y.1 = ψ Y
  have hMe : e M = g := e.apply_symm_apply g
  have hm := congrArg (fun φ : Module.Dual K (Mat33 K) => φ Y.1) hMe
  change mPair M Y.1 = g Y.1 at hm
  rw [hm]
  have hgY := congrArg (fun f : sl3 (K := K) →ₗ[K] K => f Y) hg
  simpa using hgY

/-- The dual of `K₄`, identified with `P^* × B^* = M_{4×2} × Dual(sl₃)`. -/
noncomputable def dualK4ToProd :
    (Mat42 K × Bdual K) ≃ₗ[K] Module.Dual K (paperK4 (K := K)) :=
  ((matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2)).prodCongr
      (LinearEquiv.refl K (Bdual K))).trans
    ((Module.dualProdDualEquivDual K (Mat42 K) (sl3 (K := K))).trans
      (K4EquivProd (K := K)).dualMap)

noncomputable def dualK4Equiv :
    Module.Dual K (paperK4 (K := K)) ≃ₗ[K] Mat42 K × Bdual K :=
  (dualK4ToProd (K := K)).symm

lemma dualK4ToProd_apply (AP : Mat42 K) (ψ : Bdual K)
    (A : paperK4 (K := K)) :
    dualK4ToProd (K := K) (AP, ψ) A =
      mPair AP (K4P A.1) + ψ ⟨K4B A.1,
        (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ := by
  change (Module.dualProdDualEquivDual K (Mat42 K) (sl3 (K := K))
      (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2) AP, ψ))
      (K4EquivProd (K := K) A) = _
  rw [Module.dualProdDualEquivDual_apply]
  change (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2) AP) (K4P A.1) +
      ψ ⟨K4B A.1, _⟩ = _
  rw [matrixDualEquiv_apply]

lemma dualK4Equiv_symm_apply (AP : Mat42 K) (ψ : Bdual K)
    (A : paperK4 (K := K)) :
    (dualK4Equiv (K := K)).symm (AP, ψ) A =
      mPair AP (K4P A.1) + ψ ⟨K4B A.1,
        (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ :=
  dualK4ToProd_apply AP ψ A

/-! ## The `P`- and `B`-component subspaces -/

/-- The last two coordinates `(λ₁, λ₂)` of `λ ∈ K³`. -/
def uOf (lam : Fin 3 → K) : Fin 2 → K := fun j => lam (Fin.succ j)

/-- The vector `(a, u₀, u₁) ∈ K³`. -/
def lamOf (a : K) (u : Fin 2 → K) : Fin 3 → K := ![a, u 0, u 1]

@[simp] lemma uOf_lamOf (a : K) (u : Fin 2 → K) : uOf (lamOf a u) = u := by
  funext j
  fin_cases j <;> rfl

lemma lamOf_lam0_uOf (lam : Fin 3 → K) : lamOf (lam 0) (uOf lam) = lam := by
  funext i
  fin_cases i <;> rfl

lemma uOf_eq_zero_iff (lam : Fin 3 → K) :
    uOf lam = 0 ↔ lam 1 = 0 ∧ lam 2 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact ⟨by simpa [uOf] using h0, by simpa [uOf] using h1⟩
  · rintro ⟨h1, h2⟩
    funext j
    fin_cases j
    · change lam 1 = 0
      exact h1
    · change lam 2 = 0
      exact h2

lemma lamOf_eq_zero_iff (a : K) (u : Fin 2 → K) :
    lamOf a u = 0 ↔ a = 0 ∧ u = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    refine ⟨by simpa [lamOf] using h0, ?_⟩
    funext j
    fin_cases j <;> simp only [Pi.zero_apply]
    · simpa [lamOf] using h1
    · simpa [lamOf] using h2
  · rintro ⟨ha, hu⟩
    funext i
    fin_cases i <;> simp [lamOf, ha, hu]

/-- The standard first coordinate vector `e₀ = (1,0,0)`. -/
def e0v : Fin 3 → K := Pi.single 0 1

@[simp] lemma e0v_zero : e0v (K := K) 0 = 1 := by
  simp only [e0v, Pi.single_eq_same]
@[simp] lemma e0v_one : e0v (K := K) 1 = 0 := by
  simp only [e0v, Pi.single_eq_of_ne (by norm_num : (1 : Fin 3) ≠ 0)]
@[simp] lemma e0v_two : e0v (K := K) 2 = 0 := by
  simp only [e0v, Pi.single_eq_of_ne (by norm_num : (2 : Fin 3) ≠ 0)]

lemma uOf_e0v : uOf (K := K) e0v = 0 := by
  funext j
  fin_cases j
  · change e0v (1 : Fin 3) = 0
    exact e0v_one
  · change e0v (2 : Fin 3) = 0
    exact e0v_two

lemma e0v_ne_zero : e0v (K := K) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp only [e0v, Pi.single_eq_same, Pi.zero_apply] at this
  exact one_ne_zero this

/-- The map `X ↦ X u` from `M_{4×2}` to `K⁴`. -/
def mat42MulVec (u : Fin 2 → K) : Mat42 K →ₗ[K] (Fin 4 → K) where
  toFun X := X.mulVec u
  map_add' X Y := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext i
    simp only [Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma mat42MulVec_surjective {u : Fin 2 → K} (hu : u ≠ 0) :
    Function.Surjective (mat42MulVec (K := K) u) := by
  intro v
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  let X : Mat42 K := fun i k => if k = j then v i / u j else 0
  refine ⟨X, ?_⟩
  funext i
  change (X.mulVec u) i = v i
  simp only [Matrix.mulVec, dotProduct, X]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
    exact div_mul_cancel₀ (v i) hj
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

/-- The subspace `P_u^⟂ = {X : X u = 0}` of `M_{4×2}`. -/
def Psub (u : Fin 2 → K) : Submodule K (Mat42 K) :=
  LinearMap.ker (mat42MulVec (K := K) u)

lemma finrank_Psub_of_ne {u : Fin 2 → K} (hu : u ≠ 0) :
    Module.finrank K (Psub (K := K) u) = 4 := by
  have hsurj := mat42MulVec_surjective (K := K) hu
  have hrange : LinearMap.range (mat42MulVec (K := K) u) = ⊤ :=
    LinearMap.range_eq_top_of_surjective _ hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (mat42MulVec (K := K) u)
  rw [hrange, finrank_top] at hrn
  have hdom : Module.finrank K (Mat42 K) = 8 := by
    rw [Module.finrank_matrix]
    norm_num
  have hcod : Module.finrank K (Fin 4 → K) = 4 :=
    Module.finrank_fin_fun (R := K) (n := 4)
  rw [hdom, hcod] at hrn
  change 4 + Module.finrank K (Psub (K := K) u) = 8 at hrn
  linarith

lemma Psub_zero : Psub (K := K) (0 : Fin 2 → K) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro X
  change (mat42MulVec (K := K) 0) X = 0
  change X.mulVec (0 : Fin 2 → K) = 0
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

lemma finrank_Psub_zero :
    Module.finrank K (Psub (K := K) (0 : Fin 2 → K)) = 8 := by
  rw [Psub_zero, finrank_top]
  rw [Module.finrank_matrix]
  norm_num

lemma finrank_PLine2_of_ne {u : Fin 2 → K} (hu : u ≠ 0) :
    Module.finrank K (PLine2 (K := K) u) = 4 := by
  have hinj : Function.Injective (vecMulVecRight (K := K) u) := by
    intro a b hab
    have hzero : vecMulVecRight (K := K) u (a - b) = 0 := by
      rw [map_sub, hab, sub_self]
    funext i
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have hentry := congrFun (congrFun hzero i) j
    have hmul : (a i - b i) * u j = 0 := by
      simpa [vecMulVecRight, Matrix.vecMulVec_apply] using hentry
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hj)
  rw [PLine2, LinearMap.finrank_range_of_inj hinj]
  exact Module.finrank_fin_fun (R := K) (n := 4)

lemma PLine2_zero : PLine2 (K := K) (0 : Fin 2 → K) = ⊥ := by
  apply le_antisymm
  · rintro A ⟨a, rfl⟩
    rw [Submodule.mem_bot]
    ext i j
    change Matrix.vecMulVec a (0 : Fin 2 → K) i j = 0
    simp only [Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, Matrix.zero_apply]
  · intro A hA
    rw [Submodule.mem_bot] at hA
    subst hA
    refine ⟨0, ?_⟩
    ext i j
    change Matrix.vecMulVec (0 : Fin 4 → K) (0 : Fin 2 → K) i j = 0
    simp only [Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, Matrix.zero_apply]

/-- The annihilator `P_u ⊆ M_{4×2} ≃ (M_{4×2})^*` under `mPair`. -/
noncomputable def Porth (u : Fin 2 → K) : Submodule K (Mat42 K) :=
  orthoOfEquiv (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2)) (Psub (K := K) u)

lemma Porth_eq_PLine2 (u : Fin 2 → K) :
    Porth (K := K) u = PLine2 (K := K) u := by
  have hle : PLine2 (K := K) u ≤ Porth (K := K) u := by
    rintro A ⟨a, rfl⟩
    change vecMulVecRight (K := K) u a ∈
      orthoOfEquiv (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2))
        (Psub (K := K) u)
    rw [mem_orthoOfEquiv_iff]
    intro X hX
    rw [matrixDualEquiv_apply]
    change mPair (Matrix.vecMulVec a u) X = 0
    rw [mPair_outer42]
    have hXu : X.mulVec u = 0 := by
      have := hX
      change (mat42MulVec (K := K) u) X = 0 at this
      exact this
    rw [hXu, dprod_zero_right]
  by_cases hu : u = 0
  · subst hu
    rw [PLine2_zero]
    have htop : Porth (K := K) (0 : Fin 2 → K) ≤ ⊥ := by
      intro A hA
      rw [Submodule.mem_bot]
      apply (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2)).injective
      apply LinearMap.ext
      intro X
      have hmem := (mem_orthoOfEquiv_iff _ _ _).mp hA X (by
        rw [Psub_zero]; exact Submodule.mem_top)
      simpa [matrixDualEquiv_apply, mPair_zero_left] using hmem
    exact eq_bot_iff.mpr htop
  · have hdimP : Module.finrank K (Psub (K := K) u) = 4 := finrank_Psub_of_ne (K := K) hu
    have hdimL : Module.finrank K (PLine2 (K := K) u) = 4 := finrank_PLine2_of_ne (K := K) hu
    have hsum := finrank_orthoOfEquiv_add
      (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2)) (Psub (K := K) u)
    have hMat : Module.finrank K (Mat42 K) = 8 := by
      rw [Module.finrank_matrix]
      norm_num
    rw [hdimP, hMat] at hsum
    have hdimO : Module.finrank K (Porth (K := K) u) = 4 := by
      change Module.finrank K (Porth (K := K) u) + 4 = 8 at hsum
      linarith
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdimL, hdimO])).symm

/-- The linear map `w ↦ funSl3 (w λᵀ)`. -/
def outer3Left (lam : Fin 3 → K) : (Fin 3 → K) →ₗ[K] Mat33 K where
  toFun w := outer3 w lam
  map_add' w w' := by
    ext i j
    simp only [outer3, Matrix.vecMulVec_apply, Pi.add_apply, add_mul, Matrix.add_apply]
  map_smul' c w := by
    ext i j
    simp only [outer3, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Matrix.smul_apply]
    ring

/-- The subspace `R_λ = {overline{w λᵀ}}` of `B^*`. -/
def Rlam (lam : Fin 3 → K) : Submodule K (Bdual K) :=
  LinearMap.range (funSl3Lin (K := K) ∘ₗ outer3Left (K := K) lam)

lemma Rlam_finrank {lam : Fin 3 → K} (hlam : lam ≠ 0) :
    Module.finrank K (Rlam (K := K) lam) = 3 := by
  have hinj : Function.Injective (funSl3Lin (K := K) ∘ₗ outer3Left (K := K) lam) := by
    intro w w' h
    have heq : funSl3 (K := K) (outer3 w lam) = funSl3 (K := K) (outer3 w' lam) := h
    obtain ⟨c, hc⟩ := (funSl3_eq_iff (K := K) (outer3 w lam) (outer3 w' lam)).mp heq
    have hdiff : outer3 (K := K) w lam - outer3 w' lam = outer3 (w - w') lam := by
      ext i j
      simp only [outer3, Matrix.vecMulVec_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul]
    have hc' : outer3 (K := K) (w - w') lam = c • (1 : Mat33 K) := by
      rw [← hdiff, hc]
    have hzero : w - w' = 0 := by
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul] at hc'
        funext i
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hlam
        have hentry := congrFun (congrFun hc' i) j
        simp only [outer3, Matrix.vecMulVec_apply, Matrix.zero_apply] at hentry
        exact (mul_eq_zero.mp hentry).resolve_right hj
      · exfalso
        have hrank_le : Matrix.rank (outer3 (K := K) (w - w') lam) ≤ 1 :=
          Matrix.rank_vecMulVec_le w w' |> fun h => by
            have h2 : outer3 (K := K) (w - w') lam = Matrix.vecMulVec (w - w') lam := rfl
            rw [h2]
            exact Matrix.rank_vecMulVec_le (w - w') lam
        have hrank_eq : Matrix.rank (c • (1 : Mat33 K)) = 3 := by
          have hc_nz : c ∈ nonZeroDivisors K := mem_nonZeroDivisors_of_ne_zero hc0
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors (1 : Mat33 K) hc_nz]
          simpa using (Matrix.rank_one (R := K) (n := Fin 3))
        rw [hc'] at hrank_le
        rw [hrank_eq] at hrank_le
        norm_num at hrank_le
    exact sub_eq_zero.mp hzero
  rw [Rlam]
  rw [LinearMap.finrank_range_of_inj hinj]
  exact Module.finrank_fin_fun (R := K) (n := 3)

/-- The subspace `B_λ = {Y ∈ sl₃ : Y λ = 0}` as a subspace of `sl₃`. -/
def Bsub (lam : Fin 3 → K) : Submodule K (sl3 (K := K)) :=
  LinearMap.ker ((mulVecRight3 (K := K) lam).comp (sl3 (K := K)).subtype)

lemma finrank_Bsub {lam : Fin 3 → K} (hlam : lam ≠ 0) :
    Module.finrank K (Bsub (K := K) lam) = 5 := by
  let ψ : sl3 (K := K) →ₗ[K] (Fin 3 → K) :=
    (mulVecRight3 (K := K) lam).comp (sl3 (K := K)).subtype
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨Y, hYtrace, hYv⟩ := mulVecRight3_sl3_surjective (K := K) hlam v
    refine ⟨⟨Y, (mem_sl3_iff Y).mpr hYtrace⟩, ?_⟩
    exact hYv
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top_of_surjective ψ hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_top] at hrn
  have hdom : Module.finrank K (sl3 (K := K)) = 8 := finrank_sl3
  have hcod : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun (R := K) (n := 3)
  rw [hdom, hcod] at hrn
  change 3 + Module.finrank K (Bsub (K := K) lam) = 8 at hrn
  linarith

lemma Rlam_eq_dualAnnihilator {lam : Fin 3 → K} (hlam : lam ≠ 0) :
    Rlam (K := K) lam = (Bsub (K := K) lam).dualAnnihilator := by
  have hle : Rlam (K := K) lam ≤ (Bsub (K := K) lam).dualAnnihilator := by
    rintro ψ ⟨w, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro Y hY
    change mPair (outer3 (K := K) w lam) Y.1 = 0
    rw [mPair_outer3]
    have hY' : ((mulVecRight3 (K := K) lam).comp (sl3 (K := K)).subtype) Y = 0 := hY
    change Y.1.mulVec lam = 0 at hY'
    rw [hY', dprod_zero_right]
  have hR : Module.finrank K (Rlam (K := K) lam) = 3 := Rlam_finrank (K := K) hlam
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := K)
    (V := sl3 (K := K)) (Bsub (K := K) lam)
  rw [finrank_Bsub (K := K) hlam] at hsum
  have hdual : Module.finrank K (Bsub (K := K) lam).dualAnnihilator = 3 := by
    rw [finrank_sl3] at hsum
    linarith
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [hR, hdual]

lemma finrank_Bdual : Module.finrank K (Bdual K) = 8 := by
  rw [Subspace.dual_finrank_eq]
  exact finrank_sl3

/-! ## The `K_λ` subspaces and their orthogonality in product coordinates -/

@[simp] lemma row4to7_zero : row4to7 (0 : Fin 4) = 0 := rfl
@[simp] lemma row4to7_one : row4to7 (1 : Fin 4) = 1 := rfl
@[simp] lemma row4to7_two : row4to7 (2 : Fin 4) = 2 := rfl
@[simp] lemma row4to7_three : row4to7 (3 : Fin 4) = 3 := rfl
@[simp] lemma row3to7_zero : row3to7 (0 : Fin 3) = 4 := rfl
@[simp] lemma row3to7_one : row3to7 (1 : Fin 3) = 5 := rfl
@[simp] lemma row3to7_two : row3to7 (2 : Fin 3) = 6 := rfl

lemma paperK4_mulVec_top {A : Mat73 K} (hA : A ∈ paperK4 (K := K))
    (lam : Fin 3 → K) (i : Fin 4) :
    (A.mulVec lam) (row4to7 i) = ((K4P A).mulVec (uOf lam)) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have h0 : A (row4to7 i) 0 = 0 := K4_top_col_zero hA i
  have h1 : A (row4to7 i) 1 = K4P A i 0 := rfl
  have h2 : A (row4to7 i) 2 = K4P A i 1 := rfl
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2, zero_mul,
    zero_add, uOf]
  have hu0 : lam (Fin.succ (0 : Fin 2)) = lam 1 := rfl
  have hu1 : lam (Fin.succ (1 : Fin 2)) = lam 2 := rfl
  rw [hu0, hu1]

lemma paperK4_mulVec_bottom {A : Mat73 K} (lam : Fin 3 → K) (i : Fin 3) :
    (A.mulVec lam) (row3to7 i) = ((K4B A).mulVec lam) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rfl

lemma paperK4_mulVec_zero_iff {A : paperK4 (K := K)} (lam : Fin 3 → K) :
    A.1.mulVec lam = 0 ↔
      (K4P A.1).mulVec (uOf lam) = 0 ∧ (K4B A.1).mulVec lam = 0 := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h (row4to7 i)
      rw [paperK4_mulVec_top A.2 lam i] at hi
      exact hi
    · funext i
      have hi := congrFun h (row3to7 i)
      rw [paperK4_mulVec_bottom lam i] at hi
      exact hi
  · rintro ⟨hP, hB⟩
    funext k
    fin_cases k
    · change (A.1.mulVec lam) (0 : Fin 7) = 0
      have h0 := congrFun hP (0 : Fin 4)
      have ht := paperK4_mulVec_top (lam := lam) A.2 (0 : Fin 4)
      change (A.1.mulVec lam) (0 : Fin 7) =
        ((K4P A.1).mulVec (uOf lam)) (0 : Fin 4) at ht
      rw [ht]
      exact h0
    · change (A.1.mulVec lam) (1 : Fin 7) = 0
      have h0 := congrFun hP (1 : Fin 4)
      have ht := paperK4_mulVec_top (lam := lam) A.2 (1 : Fin 4)
      change (A.1.mulVec lam) (1 : Fin 7) =
        ((K4P A.1).mulVec (uOf lam)) (1 : Fin 4) at ht
      rw [ht]
      exact h0
    · change (A.1.mulVec lam) (2 : Fin 7) = 0
      have h0 := congrFun hP (2 : Fin 4)
      have ht := paperK4_mulVec_top (lam := lam) A.2 (2 : Fin 4)
      change (A.1.mulVec lam) (2 : Fin 7) =
        ((K4P A.1).mulVec (uOf lam)) (2 : Fin 4) at ht
      rw [ht]
      exact h0
    · change (A.1.mulVec lam) (3 : Fin 7) = 0
      have h0 := congrFun hP (3 : Fin 4)
      have ht := paperK4_mulVec_top (lam := lam) A.2 (3 : Fin 4)
      change (A.1.mulVec lam) (3 : Fin 7) =
        ((K4P A.1).mulVec (uOf lam)) (3 : Fin 4) at ht
      rw [ht]
      exact h0
    · change (A.1.mulVec lam) (4 : Fin 7) = 0
      have h0 := congrFun hB (0 : Fin 3)
      have ht := paperK4_mulVec_bottom (A := A.1) lam (0 : Fin 3)
      change (A.1.mulVec lam) (4 : Fin 7) =
        ((K4B A.1).mulVec lam) (0 : Fin 3) at ht
      rw [ht]
      exact h0
    · change (A.1.mulVec lam) (5 : Fin 7) = 0
      have h0 := congrFun hB (1 : Fin 3)
      have ht := paperK4_mulVec_bottom (A := A.1) lam (1 : Fin 3)
      change (A.1.mulVec lam) (5 : Fin 7) =
        ((K4B A.1).mulVec lam) (1 : Fin 3) at ht
      rw [ht]
      exact h0
    · change (A.1.mulVec lam) (6 : Fin 7) = 0
      have h0 := congrFun hB (2 : Fin 3)
      have ht := paperK4_mulVec_bottom (A := A.1) lam (2 : Fin 3)
      change (A.1.mulVec lam) (6 : Fin 7) =
        ((K4B A.1).mulVec lam) (2 : Fin 3) at ht
      rw [ht]
      exact h0

/-- The subspace `K_λ = {A ∈ K₄ : A λ = 0}`. -/
def Klam (lam : Fin 3 → K) : Submodule K (paperK4 (K := K)) where
  carrier := {A | A.1.mulVec lam = 0}
  add_mem' := by
    intro A B hA hB
    change (A.1 + B.1).mulVec lam = 0
    rw [Matrix.add_mulVec, hA, hB, add_zero]
  zero_mem' := by
    change ((0 : Mat73 K)).mulVec lam = 0
    simp only [Matrix.zero_mulVec]
  smul_mem' := by
    intro c A hA
    change (c • A.1).mulVec lam = 0
    rw [Matrix.smul_mulVec, hA, smul_zero]

lemma mem_Klam_iff (lam : Fin 3 → K) (A : paperK4 (K := K)) :
    A ∈ Klam (K := K) lam ↔
      (K4P A.1).mulVec (uOf lam) = 0 ∧ (K4B A.1).mulVec lam = 0 := by
  constructor
  · intro h
    exact (paperK4_mulVec_zero_iff lam).mp h
  · intro h
    exact (paperK4_mulVec_zero_iff lam).mpr h

lemma rank_le_two_of_mem_Klam {lam : Fin 3 → K} (hlam : lam ≠ 0)
    {A : paperK4 (K := K)} (hA : A ∈ Klam (K := K) lam) :
    Matrix.rank A.1 ≤ 2 := by
  apply rank_le_two_of_mulVec_eq_zero A.1 hlam
  exact hA

lemma mem_Bsub_iff (lam : Fin 3 → K) (Y : sl3 (K := K)) :
    Y ∈ Bsub (K := K) lam ↔ Y.1.mulVec lam = 0 := by
  change ((mulVecRight3 (K := K) lam).comp (sl3 (K := K)).subtype) Y = 0 ↔ _
  rw [LinearMap.comp_apply]
  change (mulVecRight3 (K := K) lam) Y.1 = 0 ↔ _
  simp only [LinearMap.mem_ker, mulVecRight3, LinearMap.coe_mk, AddHom.coe_mk]

lemma dualK4ToProd_mem_Klam_dualAnnihilator_iff {lam : Fin 3 → K} (hlam : lam ≠ 0)
    (AP : Mat42 K) (ψ : Bdual K) :
    dualK4ToProd (K := K) (AP, ψ) ∈ (Klam (K := K) lam).dualAnnihilator ↔
      AP ∈ Porth (uOf lam) ∧ ψ ∈ Rlam lam := by
  constructor
  · intro h
    have hAP : AP ∈ Porth (uOf lam) := by
      change AP ∈ orthoOfEquiv (matrixDualEquiv (K := K) (m := Fin 4) (n := Fin 2))
        (Psub (K := K) (uOf lam))
      rw [mem_orthoOfEquiv_iff]
      intro X hX
      rw [matrixDualEquiv_apply]
      let A : paperK4 (K := K) := ⟨embP X, embP_mem_K4 (K := K) X⟩
      have hAK : A ∈ Klam (K := K) lam := by
        rw [mem_Klam_iff]
        constructor
        · have hX' : (mat42MulVec (K := K) (uOf lam)) X = 0 := hX
          change X.mulVec (uOf lam) = 0 at hX'
          change (K4P (A.1)).mulVec (uOf lam) = 0
          simpa [A] using hX'
        · change (K4B (A.1)).mulVec lam = 0
          simp only [A, K4B_embP, Matrix.zero_mulVec]
      have h0 := (Submodule.mem_dualAnnihilator (dualK4ToProd (K := K) (AP, ψ))).mp h A hAK
      have hval := dualK4ToProd_apply (K := K) AP ψ A
      rw [hval] at h0
      have hA_p : K4P A.1 = X := by
        change K4P (embP X) = X
        exact K4P_embP (K := K) X
      have hA_b : K4B A.1 = 0 := by
        change K4B (embP X) = 0
        exact K4B_embP (K := K) X
      have hψ0 : ψ ⟨K4B A.1, (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ = 0 := by
        have harg : (⟨K4B A.1, (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ : sl3 (K := K)) = 0 := by
          apply Subtype.ext
          exact hA_b
        rw [harg]
        exact map_zero ψ
      rw [hA_p, hψ0, add_zero] at h0
      exact h0
    have hψ : ψ ∈ Rlam lam := by
      rw [Rlam_eq_dualAnnihilator (K := K) hlam]
      rw [Submodule.mem_dualAnnihilator]
      intro Y hY
      let A : paperK4 (K := K) :=
        ⟨embB Y.1, embB_mem_K4 (K := K) Y.1 ((mem_sl3_iff Y.1).mp Y.2)⟩
      have hAK : A ∈ Klam (K := K) lam := by
        rw [mem_Klam_iff]
        constructor
        · change (K4P (A.1)).mulVec (uOf lam) = 0
          simp only [A, K4P_embB, Matrix.zero_mulVec]
        · change (K4B (A.1)).mulVec lam = 0
          have hY' : Y.1.mulVec lam = 0 := (mem_Bsub_iff lam Y).mp hY
          simpa [A, K4B_embB] using hY'
      have h0 := (Submodule.mem_dualAnnihilator (dualK4ToProd (K := K) (AP, ψ))).mp h A hAK
      have hval := dualK4ToProd_apply (K := K) AP ψ A
      rw [hval] at h0
      have hAp : K4P A.1 = 0 := by
        change K4P (embB Y.1) = 0
        exact K4P_embB (K := K) Y.1
      have hAb : K4B A.1 = Y.1 := by
        change K4B (embB Y.1) = Y.1
        exact K4B_embB (K := K) Y.1
      rw [hAp, mPair_zero_right, zero_add] at h0
      have hsub : (⟨K4B A.1, (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ : sl3 (K := K)) = Y := by
        apply Subtype.ext
        exact hAb
      rw [hsub] at h0
      exact h0
    exact ⟨hAP, hψ⟩
  · rintro ⟨hAP, hψ⟩
    rw [Submodule.mem_dualAnnihilator]
    intro A hA
    have hP : (K4P A.1).mulVec (uOf lam) = 0 := ((mem_Klam_iff lam A).mp hA).1
    have hB : (K4B A.1).mulVec lam = 0 := ((mem_Klam_iff lam A).mp hA).2
    have hAP' : mPair AP (K4P A.1) = 0 := by
      have hPsub : K4P A.1 ∈ Psub (K := K) (uOf lam) := hP
      have horth := (mem_orthoOfEquiv_iff _ _ _).mp hAP (K4P A.1) hPsub
      rwa [matrixDualEquiv_apply] at horth
    have hψ' : ψ ⟨K4B A.1, (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ = 0 := by
      have hmemB : (⟨K4B A.1, (mem_sl3_iff (K4B A.1)).mpr (K4_trace_B A.2)⟩ : sl3 (K := K)) ∈
          Bsub (K := K) lam := by
        rw [mem_Bsub_iff]
        exact hB
      have hψann : ψ ∈ (Bsub (K := K) lam).dualAnnihilator := by
        rw [← Rlam_eq_dualAnnihilator (K := K) hlam]
        exact hψ
      exact (Submodule.mem_dualAnnihilator ψ).mp hψann _ hmemB
    rw [dualK4ToProd_apply, hAP', hψ', add_zero]

/-! ## Separation of an affine subspace from a linear subspace -/

lemma exists_dual_separator {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (T : AffineSubspace K V) (A0 : V) (hA0 : A0 ∈ T)
    (U : Submodule K V) (hdis : ∀ A ∈ U, A ∉ (T : Set V)) :
    ∃ φ : Module.Dual K V,
      φ ∈ T.direction.dualAnnihilator ∧ φ ≠ 0 ∧ φ A0 ≠ 0 ∧
        ∀ A ∈ U, φ A = 0 := by
  classical
  let W : Submodule K (Module.Dual K V) := T.direction.dualAnnihilator
  let F : U →ₗ[K] Module.Dual K W :=
    { toFun := fun u =>
        { toFun := fun w => w.1 (u : V)
          map_add' := by
            intro w w'
            change (w + w').1 (u : V) = w.1 (u : V) + w'.1 (u : V)
            rfl
          map_smul' := by
            intro c w
            change (c • w).1 (u : V) = c • w.1 (u : V)
            rfl }
      map_add' := by
        intro u u'
        apply LinearMap.ext
        intro w
        change w.1 ((u + u' : U) : V) = w.1 (u : V) + w.1 (u' : V)
        rw [Submodule.coe_add]
        exact map_add w.1 (u : V) (u' : V)
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro w
        change w.1 ((c • u : U) : V) = c • w.1 (u : V)
        rw [Submodule.coe_smul]
        exact map_smul w.1 c (u : V) }
  let cW : Module.Dual K W :=
    { toFun := fun w => w.1 A0
      map_add' := by
        intro w w'
        change (w + w').1 A0 = w.1 A0 + w'.1 A0
        rfl
      map_smul' := by
        intro c w
        change (c • w).1 A0 = c • w.1 A0
        rfl }
  by_contra hno
  have hno' : ∀ w : W, w.1 A0 ≠ 0 → ∃ u ∈ U, w.1 u ≠ 0 := by
    intro w hw0
    by_contra hwu
    push Not at hwu
    exact hno ⟨w.1, w.2, (fun hzero => hw0 (by rw [hzero]; simp only [LinearMap.zero_apply])),
      hw0, fun A hA => hwu A hA⟩
  have hcWmem : cW ∈ LinearMap.range F := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ψ hψ
    haveI : Module.Free K W := Module.Free.of_basis (Module.Basis.ofVectorSpace K W)
    haveI : Module.IsReflexive K W := Module.IsReflexive.of_finite_of_free K W
    let w : W := (Module.evalEquiv K W).symm ψ
    have hψeval : (Module.evalEquiv K W) w = ψ :=
      (Module.evalEquiv K W).apply_symm_apply ψ
    have hwann : ∀ u ∈ U, w.1 u = 0 := by
      intro u hu
      have hFu : F ⟨u, hu⟩ ∈ LinearMap.range F := ⟨⟨u, hu⟩, rfl⟩
      have h0 : ψ (F ⟨u, hu⟩) = 0 :=
        (Submodule.mem_dualAnnihilator ψ).mp hψ (F ⟨u, hu⟩) hFu
      have heq : ψ (F ⟨u, hu⟩) = w.1 u := by
        rw [← hψeval]
        rfl
      rw [← heq]
      exact h0
    have hwA0 : w.1 A0 = 0 := by
      by_contra hne
      obtain ⟨u, hu, hune⟩ := hno' w hne
      exact hune (hwann u hu)
    have hψc : ψ cW = 0 := by
      have heq : ψ cW = cW w := by
        rw [← hψeval]
        rfl
      rw [heq]
      exact hwA0
    exact hψc
  obtain ⟨u, hFu⟩ := hcWmem
  let uv : V := u.1
  have huv : uv ∈ U := u.2
  have hdiff_ann : uv - A0 ∈ W.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hmem : φ ∈ W := hφ
    have hcong := congrArg (fun χ : Module.Dual K W => χ ⟨φ, hmem⟩) hFu
    change φ uv = φ A0 at hcong
    change φ (uv - A0) = 0
    rw [map_sub, hcong, sub_self]
  have hdiff : uv - A0 ∈ T.direction := by
    have hdc := Subspace.dualAnnihilator_dualCoannihilator_eq (K := K) (V := V)
      (W := T.direction)
    rw [← hdc]
    exact hdiff_ann
  have huT : uv ∈ T := by
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdiff hA0
    simpa using hvadd
  exact hdis uv huv huT

/-! ## The point `p ∈ W ∩ C₀^⊥` and the matrix rank argument -/

lemma funSl3_e0_notMem_Rlam {ell lam : Fin 3 → K}
    (hell : ell ≠ 0) (hu : uOf lam ≠ 0) :
    funSl3 (K := K) (outer3 ell e0v) ∉ Rlam (K := K) lam := by
  classical
  intro hmem
  rcases hmem with ⟨w, hw⟩
  change funSl3 (K := K) (outer3 w lam) = funSl3 (K := K) (outer3 ell e0v) at hw
  obtain ⟨c, hc⟩ := (funSl3_eq_iff (K := K) (outer3 w lam) (outer3 ell e0v)).mp hw
  have hentry : ∀ i j : Fin 3,
      w i * lam j - ell i * e0v j = c * (if i = j then 1 else 0) := by
    intro i j
    have he := congrFun (congrFun hc i) j
    simpa [outer3, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] using he
  have h12 : w 1 * lam 2 = 0 := by
    have he := hentry 1 2
    have hne : (1 : Fin 3) ≠ 2 := by norm_num
    simpa [e0v_one, e0v_two, hne] using he
  have h21 : w 2 * lam 1 = 0 := by
    have he := hentry 2 1
    have hne : (2 : Fin 3) ≠ 1 := by norm_num
    simpa [e0v_one, e0v_two, hne] using he
  have h11 : w 1 * lam 1 = c := by
    have he := hentry 1 1
    simpa [e0v_one] using he
  have h22 : w 2 * lam 2 = c := by
    have he := hentry 2 2
    simpa [e0v_two] using he
  have h10 : w 1 * lam 0 - ell 1 = 0 := by
    have he := hentry 1 0
    have hne : (1 : Fin 3) ≠ 0 := by norm_num
    simpa [e0v_zero, hne] using he
  have h20 : w 2 * lam 0 - ell 2 = 0 := by
    have he := hentry 2 0
    have hne : (2 : Fin 3) ≠ 0 := by norm_num
    simpa [e0v_zero, hne] using he
  by_cases h1 : lam 1 = 0
  · have h2 : lam 2 ≠ 0 := by
      intro h2
      exact hu ((uOf_eq_zero_iff lam).mpr ⟨h1, h2⟩)
    have hw1 : w 1 = 0 := (mul_eq_zero.mp (by simpa [h1] using h12)).resolve_right h2
    have hc0 : c = 0 := by
      rw [← h11, hw1, h1, zero_mul]
    have hw_all : ∀ i, w i = 0 := by
      intro i
      have he := hentry i 2
      rw [e0v_two, hc0] at he
      simp only [mul_zero, zero_mul, sub_zero] at he
      exact (mul_eq_zero.mp he).resolve_right h2
    apply hell
    funext i
    have hw0 : w i = 0 := hw_all i
    have he := hentry i 0
    have hw' : w i * lam 0 = 0 := by rw [hw0, zero_mul]
    have hzero_rhs : c * (if i = 0 then (1 : K) else 0) = 0 := by
      rw [hc0, zero_mul]
    rw [e0v_zero, mul_one, hw', zero_sub, hzero_rhs] at he
    exact neg_eq_zero.mp he
  · have h1ne : lam 1 ≠ 0 := h1
    have hw2 : w 2 = 0 := (mul_eq_zero.mp h21).resolve_right h1ne
    have hc0 : c = 0 := by
      rw [← h22, hw2, zero_mul]
    have hw_all : ∀ i, w i = 0 := by
      intro i
      have he := hentry i 1
      rw [e0v_one, hc0] at he
      simp only [mul_zero, zero_mul, sub_zero] at he
      exact (mul_eq_zero.mp he).resolve_right h1ne
    apply hell
    funext i
    have hw0 : w i = 0 := hw_all i
    have he := hentry i 0
    have hw' : w i * lam 0 = 0 := by rw [hw0, zero_mul]
    have hzero_rhs : c * (if i = 0 then (1 : K) else 0) = 0 := by
      rw [hc0, zero_mul]
    rw [e0v_zero, mul_one, hw', zero_sub, hzero_rhs] at he
    exact neg_eq_zero.mp he

lemma eq_smul_of_mem_PLine2 {rP : Mat42 K} {u v : Fin 2 → K}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hru : rP ∈ PLine2 (K := K) u) (hrv : rP ∈ PLine2 (K := K) v)
    (hrP : rP ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • u := by
  classical
  obtain ⟨a, ha⟩ := hru
  obtain ⟨b, hb⟩ := hrv
  change Matrix.vecMulVec a u = rP at ha
  change Matrix.vecMulVec b v = rP at hb
  have hEq : Matrix.vecMulVec a u = Matrix.vecMulVec b v := ha.trans hb.symm
  have ha_ne : a ≠ 0 := by
    intro h0
    apply hrP
    rw [← ha]
    ext i j
    simp only [Matrix.vecMulVec_apply, h0, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  have hb_ne : b ≠ 0 := by
    intro h0
    apply hrP
    rw [← hb]
    ext i j
    simp only [Matrix.vecMulVec_apply, h0, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha_ne
  have hbi : b i ≠ 0 := by
    intro hbi0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    have he := congrFun (congrFun hEq i) j
    simp only [Matrix.vecMulVec_apply] at he
    have : a i * u j = 0 := by
      rw [he, hbi0, zero_mul]
    exact hi ((mul_eq_zero.mp this).resolve_right hj)
  refine ⟨a i / b i, div_ne_zero hi hbi, ?_⟩
  funext j
  have he := congrFun (congrFun hEq i) j
  simp only [Matrix.vecMulVec_apply] at he
  have hcalc : (a i / b i) * u j = (b i)⁻¹ * (a i * u j) := by
    rw [div_eq_mul_inv]
    ring
  rw [Pi.smul_apply, smul_eq_mul, hcalc, he, ← mul_assoc, inv_mul_cancel₀ hbi, one_mul]

lemma exists_subspace_le_two_containing_bad2 (rP : Mat42 K) (hrP : rP ≠ 0) :
    ∃ L2 : Submodule K (Fin 3 → K),
      Module.finrank K L2 ≤ 2 ∧
        ∀ lam : Fin 3 → K, rP ∈ PLine2 (K := K) (uOf lam) → lam ∈ L2 := by
  classical
  have finrank_span_pair_le_two (x y : Fin 3 → K) :
      Module.finrank K (Submodule.span K ({x, y} : Set (Fin 3 → K))) ≤ 2 := by
    have h := finrank_span_le_ncard (R := K) (s := ({x, y} : Set (Fin 3 → K)))
      (Set.toFinite _)
    have h2 : Set.ncard ({x, y} : Set (Fin 3 → K)) ≤ 2 := by
      have hins : ({x, y} : Set (Fin 3 → K)) = insert x ({y} : Set (Fin 3 → K)) := rfl
      rw [hins]
      calc Set.ncard (insert x ({y} : Set (Fin 3 → K)))
          ≤ Set.ncard ({y} : Set (Fin 3 → K)) + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp only [Set.ncard_singleton]
    exact h.trans h2
  have finrank_span_single_le_one (x : Fin 3 → K) :
      Module.finrank K (Submodule.span K ({x} : Set (Fin 3 → K))) ≤ 1 := by
    have h := finrank_span_le_ncard (R := K) (s := ({x} : Set (Fin 3 → K)))
      (Set.toFinite _)
    have h1 : Set.ncard ({x} : Set (Fin 3 → K)) ≤ 1 := by
      rw [Set.ncard_singleton]
    exact h.trans h1
  by_cases hex : ∃ u0 : Fin 2 → K, u0 ≠ 0 ∧ rP ∈ PLine2 (K := K) u0
  · obtain ⟨u0, hu0, hrP0⟩ := hex
    let v0 : Fin 3 → K := lamOf (0 : K) u0
    let L2 : Submodule K (Fin 3 → K) :=
      Submodule.span K ({e0v (K := K), v0} : Set (Fin 3 → K))
    refine ⟨L2, finrank_span_pair_le_two _ _, ?_⟩
    intro lam hmem
    by_cases hu : uOf lam = 0
    · have hcoords := (uOf_eq_zero_iff lam).mp hu
      have hlam_eq : lam = lam 0 • e0v := by
        funext i
        fin_cases i
        · change lam 0 = lam 0 * e0v 0
          rw [e0v_zero, mul_one]
        · have h1 := hcoords.1
          change lam 1 = lam 0 * e0v 1
          rw [e0v_one, mul_zero, h1]
        · have h2 := hcoords.2
          change lam 2 = lam 0 * e0v 2
          rw [e0v_two, mul_zero, h2]
      rw [hlam_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · have hprop := eq_smul_of_mem_PLine2 hu0 hu hrP0 hmem hrP
      obtain ⟨c, hcne, huc⟩ := hprop
      have hlam_eq : lam = lam 0 • e0v + c • v0 := by
        funext i
        fin_cases i
        · change lam 0 = lam 0 * e0v 0 + c * lamOf 0 u0 0
          rw [e0v_zero, lamOf, Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
        · have h1 : lam 1 = c * u0 0 := by
            have hh := congrFun huc 0
            change lam 1 = c * u0 0 at hh
            exact hh
          change lam 1 = lam 0 * e0v 1 + c * u0 0
          rw [e0v_one, mul_zero, zero_add, h1]
        · have h2 : lam 2 = c * u0 1 := by
            have hh := congrFun huc 1
            change lam 2 = c * u0 1 at hh
            exact hh
          change lam 2 = lam 0 * e0v 2 + c * u0 1
          rw [e0v_two, mul_zero, zero_add, h2]
      rw [hlam_eq]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
  · refine ⟨Submodule.span K ({e0v (K := K)} : Set (Fin 3 → K)), ?_, ?_⟩
    · exact (finrank_span_single_le_one _).trans (by norm_num)
    intro lam hmem
    by_cases hu : uOf lam = 0
    · have hcoords := (uOf_eq_zero_iff lam).mp hu
      have hlam_eq : lam = lam 0 • e0v := by
        funext i
        fin_cases i
        · change lam 0 = lam 0 * e0v 0
          rw [e0v_zero, mul_one]
        · have h1 := hcoords.1
          change lam 1 = lam 0 * e0v 1
          rw [e0v_one, mul_zero, h1]
        · have h2 := hcoords.2
          change lam 2 = lam 0 * e0v 2
          rw [e0v_two, mul_zero, h2]
      rw [hlam_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0v))
    · exact absurd ⟨uOf lam, hu, hmem⟩ hex

lemma ncard_eq_sdiff_singleton_add_one {α : Type*} [Finite α]
    {s : Set α} {a : α} (ha : a ∈ s) :
    s.ncard = (s \ {a}).ncard + 1 := by
  classical
  have hinsert : s = insert a (s \ {a}) := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = a
      · rw [hxa]
        exact Set.mem_insert a _
      · exact Set.mem_insert_of_mem a ⟨hx, by simpa only [Set.mem_singleton_iff] using hxa⟩
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact ha
      · exact hx'.1
  have hnot : a ∉ s \ {a} := by
    intro h
    exact h.2 rfl
  conv_lhs => rw [hinsert]
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)]

lemma exists_not_mem_two_subspaces_four_lines
    (hcard : ∃ c : K, c ≠ 0 ∧ c ≠ 1)
    (U V : Submodule K (Fin 3 → K))
    (hU : Module.finrank K U ≤ 2) (hV : Module.finrank K V ≤ 2)
    (v : Fin 4 → Fin 3 → K) :
    ∃ lam : Fin 3 → K, lam ≠ 0 ∧ lam ∉ U ∧ lam ∉ V ∧
      ∀ i : Fin 4, lam ∉ Submodule.span K ({v i} : Set (Fin 3 → K)) := by
  classical
  let L : Fin 4 → Submodule K (Fin 3 → K) :=
    fun i => Submodule.span K ({v i} : Set (Fin 3 → K))
  have hLfin : ∀ i, Module.finrank K (L i) ≤ 1 := by
    intro i
    have h := finrank_span_le_ncard (R := K) (s := ({v i} : Set (Fin 3 → K)))
      (Set.toFinite _)
    have h1 : Set.ncard ({v i} : Set (Fin 3 → K)) ≤ 1 := by
      rw [Set.ncard_singleton]
    exact h.trans h1
  have hne_top_of_le2 : ∀ W : Submodule K (Fin 3 → K),
      Module.finrank K W ≤ 2 → W ≠ ⊤ := by
    intro W hW htop
    rw [htop, finrank_top] at hW
    have h3 : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun (R := K) (n := 3)
    rw [h3] at hW
    norm_num at hW
  by_cases hfin : Finite K
  · haveI : Fintype K := Fintype.ofFinite K
    let q : ℕ := Fintype.card K
    have hq3 : 3 ≤ q := by
      obtain ⟨c, hc0, hc1⟩ := hcard
      let f : Fin 3 → K := ![(0 : K), 1, c]
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [f, hc0, hc1, zero_ne_one]
      have hle : Fintype.card (Fin 3) ≤ Fintype.card K :=
        Fintype.card_le_of_injective f hinj
      simpa [q] using hle
    have hq1 : 1 ≤ q := by linarith
    let r : ℕ := q - 1
    have hqr : q = r + 1 := by
      dsimp [r]
      exact (Nat.sub_add_cancel hq1).symm
    have hr2 : 2 ≤ r := by
      have h := hq3
      rw [hqr] at h
      linarith
    have ncard_sub : ∀ W : Submodule K (Fin 3 → K),
        Set.ncard (W : Set (Fin 3 → K)) = q ^ Module.finrank K W := by
      intro W
      rw [← Nat.card_coe_set_eq]
      change Nat.card ↥W = q ^ Module.finrank K ↥W
      rw [Module.natCard_eq_pow_finrank (K := K) (V := W)]
      congr 1
      exact Nat.card_eq_fintype_card
    let A : Set (Fin 3 → K) := (U : Set (Fin 3 → K)) ∪ (V : Set (Fin 3 → K))
    have hA0 : (0 : Fin 3 → K) ∈ A := Or.inl U.zero_mem
    have hUVbound : A.ncard + q ≤ 2 * q ^ 2 := by
      have key_one : ∀ W1 W2 : Submodule K (Fin 3 → K),
          Module.finrank K W1 ≤ 1 → Module.finrank K W2 ≤ 2 →
          Set.ncard ((W1 : Set (Fin 3 → K)) ∪ (W2 : Set (Fin 3 → K))) + q ≤ 2 * q ^ 2 := by
        intro W1 W2 h1 h2
        have hc1 : Set.ncard (W1 : Set (Fin 3 → K)) ≤ q := by
          rw [ncard_sub]
          calc q ^ Module.finrank K W1 ≤ q ^ 1 := Nat.pow_le_pow_right hq1 h1
            _ = q := pow_one q
        have hc2 : Set.ncard (W2 : Set (Fin 3 → K)) ≤ q ^ 2 := by
          rw [ncard_sub]
          exact Nat.pow_le_pow_right hq1 h2
        have hun := (Set.ncard_union_le (W1 : Set (Fin 3 → K)) (W2 : Set (Fin 3 → K))).trans
          (Nat.add_le_add hc1 hc2)
        have hq_le_sq : q ≤ q ^ 2 := by nlinarith [hq1]
        nlinarith [hq3]
      by_cases hU2 : Module.finrank K U = 2
      · by_cases hV2 : Module.finrank K V = 2
        · by_cases hUVeq : U = V
          · subst hUVeq
            have hUcard := ncard_sub U
            rw [hU2] at hUcard
            have hunion : Set.ncard ((U : Set (Fin 3 → K)) ∪ (U : Set (Fin 3 → K))) = q ^ 2 := by
              rw [Set.union_self, hUcard]
            change Set.ncard ((U : Set (Fin 3 → K)) ∪ (U : Set (Fin 3 → K))) + q ≤ 2 * q ^ 2
            rw [hunion]
            have hq_le_sq : q ≤ q ^ 2 := by nlinarith [hq1]
            linarith
          · have hinf_ge : 1 ≤ Module.finrank K ↥(U ⊓ V) := by
              have hform := Submodule.finrank_sup_add_finrank_inf_eq U V
              have hsup_le : Module.finrank K ↥(U ⊔ V) ≤ 3 := by
                have hle := Submodule.finrank_le (U ⊔ V)
                have h3 : Module.finrank K (Fin 3 → K) = 3 :=
                  Module.finrank_fin_fun (R := K) (n := 3)
                rw [h3] at hle
                exact hle
              rw [hU2, hV2] at hform
              linarith
            have hinf_card : q ≤ Set.ncard ((U ⊓ V : Submodule K (Fin 3 → K)) : Set (Fin 3 → K)) := by
              rw [ncard_sub]
              have hp := Nat.pow_le_pow_right hq1 hinf_ge
              simpa using hp
            have hinf_set : ((U ⊓ V : Submodule K (Fin 3 → K)) : Set (Fin 3 → K)) =
                (U : Set (Fin 3 → K)) ∩ (V : Set (Fin 3 → K)) := rfl
            rw [hinf_set] at hinf_card
            have hsum := Set.ncard_inter_add_ncard_union
              (s := (U : Set (Fin 3 → K))) (t := (V : Set (Fin 3 → K)))
              (Set.toFinite _) (Set.toFinite _)
            have hsum' : Set.ncard ((U : Set (Fin 3 → K)) ∩ (V : Set (Fin 3 → K))) +
                Set.ncard ((U : Set (Fin 3 → K)) ∪ (V : Set (Fin 3 → K))) = 2 * q ^ 2 := by
              rw [hsum, ncard_sub U, ncard_sub V, hU2, hV2]
              ring
            change Set.ncard ((U : Set (Fin 3 → K)) ∪ (V : Set (Fin 3 → K))) + q ≤ 2 * q ^ 2
            linarith
        · have hV1 : Module.finrank K V ≤ 1 := by
            have hlt : Module.finrank K V < 2 := lt_of_le_of_ne hV hV2
            exact Nat.lt_succ_iff.mp hlt
          have h := key_one V U hV1 hU
          rwa [Set.union_comm] at h
      · have hU1 : Module.finrank K U ≤ 2 := hU
        have hU_lt : Module.finrank K U ≤ 1 := by
          have hlt : Module.finrank K U < 2 := lt_of_le_of_ne hU hU2
          exact Nat.lt_succ_iff.mp hlt
        exact key_one U V hU_lt hV
    have hAcard : A.ncard = (A \ {(0 : Fin 3 → K)}).ncard + 1 :=
      ncard_eq_sdiff_singleton_add_one hA0
    have hBbound : (A \ {(0 : Fin 3 → K)}).ncard + 1 + q ≤ 2 * q ^ 2 := by
      linarith
    let Rset : Fin 4 → Set (Fin 3 → K) :=
      fun i => (L i : Set (Fin 3 → K)) \ {(0 : Fin 3 → K)}
    have hRle : ∀ i, (Rset i).ncard ≤ r := by
      intro i
      have hL0 : (0 : Fin 3 → K) ∈ (L i : Set (Fin 3 → K)) := (L i).zero_mem
      have hLcard_eq : (L i : Set (Fin 3 → K)).ncard = (Rset i).ncard + 1 :=
        ncard_eq_sdiff_singleton_add_one hL0
      have hLcard_le : (L i : Set (Fin 3 → K)).ncard ≤ q := by
        rw [ncard_sub]
        calc q ^ Module.finrank K (L i) ≤ q ^ 1 := Nat.pow_le_pow_right hq1 (hLfin i)
          _ = q := pow_one q
      rw [hLcard_eq] at hLcard_le
      rw [hqr] at hLcard_le
      exact Nat.succ_le_succ_iff.mp hLcard_le
    have hsum_le : (∑ i : Fin 4, (Rset i).ncard) ≤ 4 * r := by
      calc (∑ i : Fin 4, (Rset i).ncard) ≤ ∑ _i : Fin 4, r :=
            Finset.sum_le_sum (fun i _ => hRle i)
        _ = 4 * r := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    let S : Set (Fin 3 → K) := A ∪ ⋃ i : Fin 4, (L i : Set (Fin 3 → K))
    have hS0 : (0 : Fin 3 → K) ∈ S := Or.inl hA0
    have hsub : S \ {(0 : Fin 3 → K)} ⊆
        (A \ {(0 : Fin 3 → K)}) ∪ ⋃ i : Fin 4, Rset i := by
      intro x hx
      rcases hx with ⟨hxS, hx0⟩
      rcases hxS with hxA | hxL
      · exact Or.inl ⟨hxA, hx0⟩
      · rcases Set.mem_iUnion.mp hxL with ⟨i, hi⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨hi, hx0⟩⟩)
    have hnotuniv : S ≠ Set.univ := by
      intro hSuniv
      have hSdel : (S \ {(0 : Fin 3 → K)}).ncard ≤
          (A \ {(0 : Fin 3 → K)}).ncard + ∑ i : Fin 4, (Rset i).ncard := by
        calc (S \ {(0 : Fin 3 → K)}).ncard
            ≤ ((A \ {(0 : Fin 3 → K)}) ∪ ⋃ i : Fin 4, Rset i).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (A \ {(0 : Fin 3 → K)}).ncard + (⋃ i : Fin 4, Rset i).ncard :=
              Set.ncard_union_le _ _
          _ ≤ (A \ {(0 : Fin 3 → K)}).ncard + ∑ i : Fin 4, (Rset i).ncard := by
              apply Nat.add_le_add_left
              exact Set.ncard_iUnion_le_of_fintype Rset
      have hScard_eq : S.ncard = (S \ {(0 : Fin 3 → K)}).ncard + 1 :=
        ncard_eq_sdiff_singleton_add_one hS0
      have hSunivcard : S.ncard = q ^ 3 := by
        rw [hSuniv, Set.ncard_univ, Nat.card_eq_fintype_card]
        rw [Fintype.card_fun]
        simp only [Fintype.card_fin]
        rfl
      have hTbound : q ^ 3 ≤ (A \ {(0 : Fin 3 → K)}).ncard + 1 + 4 * r := by
        rw [← hSunivcard, hScard_eq]
        have hsum_le' := hsum_le
        linarith
      have hcontra : q ^ 3 + q ≤ 2 * q ^ 2 + 4 * r := by
        have hrearr : (A \ {(0 : Fin 3 → K)}).ncard + 1 + 4 * r + q =
            ((A \ {(0 : Fin 3 → K)}).ncard + 1 + q) + 4 * r := by ring
        have h1 : q ^ 3 + q ≤ (A \ {(0 : Fin 3 → K)}).ncard + 1 + 4 * r + q :=
          Nat.add_le_add_right hTbound q
        have h2 : (A \ {(0 : Fin 3 → K)}).ncard + 1 + 4 * r + q ≤
            2 * q ^ 2 + 4 * r := by
          rw [hrearr]
          exact Nat.add_le_add_right hBbound (4 * r)
        linarith
      rw [hqr] at hcontra
      have hcontraZ : (((r + 1) ^ 3 + (r + 1) : ℕ) : ℤ) ≤
          ((2 * (r + 1) ^ 2 + 4 * r : ℕ) : ℤ) := by exact_mod_cast hcontra
      have hr2Z : (2 : ℤ) ≤ r := by exact_mod_cast hr2
      have hprod : 0 ≤ (r : ℤ) * (r - 2) := by
        apply mul_nonneg
        · linarith
        · linarith
      nlinarith [hcontraZ, hr2Z, hprod, sq_nonneg (r : ℤ)]
    have hne : ∃ x, x ∉ S := by
      by_contra hcon
      push_neg at hcon
      apply hnotuniv
      ext x
      exact ⟨fun _ => trivial, fun _ => hcon x⟩
    obtain ⟨lam, hlamS⟩ := hne
    have hlam0 : lam ≠ 0 := by
      intro h0
      apply hlamS
      rw [h0]
      exact hS0
    refine ⟨lam, hlam0, ?_, ?_, ?_⟩
    · intro h
      exact hlamS (Or.inl (Or.inl h))
    · intro h
      exact hlamS (Or.inl (Or.inr h))
    · intro i h
      exact hlamS (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩))
  · haveI : Infinite K := Infinite.mk hfin
    let P : Fin 2 ⊕ Fin 4 → Submodule K (Fin 3 → K) :=
      fun j =>
        match j with
        | Sum.inl k => if k = 0 then U else V
        | Sum.inr i => L i
    have hPne : ∀ j, P j ≠ ⊤ := by
      intro j
      rcases j with k | i
      · fin_cases k
        · have h : P (Sum.inl (0 : Fin 2)) = U := by
            simp only [P, if_pos rfl]
          change P (Sum.inl (0 : Fin 2)) ≠ ⊤
          rw [h]
          exact hne_top_of_le2 U hU
        · have h : P (Sum.inl (1 : Fin 2)) = V := by
            simp only [P]
            rw [if_neg (by norm_num : (1 : Fin 2) ≠ 0)]
          change P (Sum.inl (1 : Fin 2)) ≠ ⊤
          rw [h]
          exact hne_top_of_le2 V hV
      · have h : P (Sum.inr i) = L i := rfl
        rw [h]
        exact hne_top_of_le2 (L i) ((hLfin i).trans (by norm_num))
    obtain ⟨lam, hlam⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (K := K) (M := Fin 3 → K) (ι := Fin 2 ⊕ Fin 4) P hPne
    refine ⟨lam, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hmem : (0 : Fin 3 → K) ∈ P (Sum.inl (0 : Fin 2)) := by
        have h : P (Sum.inl (0 : Fin 2)) = U := by simp only [P, if_pos rfl]
        rw [h]
        exact U.zero_mem
      have hnot := hlam (Sum.inl (0 : Fin 2))
      rw [h0] at hnot
      exact hnot hmem
    · have hnot := hlam (Sum.inl (0 : Fin 2))
      have h : P (Sum.inl (0 : Fin 2)) = U := by simp only [P, if_pos rfl]
      rwa [h] at hnot
    · have hnot := hlam (Sum.inl (1 : Fin 2))
      have h : P (Sum.inl (1 : Fin 2)) = V := by
        simp only [P]
        rw [if_neg (by norm_num : (1 : Fin 2) ≠ 0)]
      rwa [h] at hnot
    · intro i
      exact hlam (Sum.inr i)

/-! ## Base change to an extension field and the rank-one-plane input -/

def vecMap3 (L : Type*) [Field L] [Algebra K L] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → L) where
  toFun v := fun i => algebraMap K L (v i)
  map_add' v w := by
    funext i
    exact map_add (algebraMap K L) (v i) (w i)
  map_smul' c v := by
    funext i
    change algebraMap K L (c * v i) = c • algebraMap K L (v i)
    rw [map_mul, ← Algebra.smul_def]

lemma vecMap3_injective {L : Type*} [Field L] [Algebra K L] [FaithfulSMul K L] :
    Function.Injective (vecMap3 (K := K) L) := by
  intro v w h
  funext i
  exact FaithfulSMul.algebraMap_injective K L (congrFun h i)

def matMap33 (L : Type*) [Field L] [Algebra K L] :
    Mat33 K →ₗ[K] Matrix (Fin 3) (Fin 3) L where
  toFun M := fun i j => algebraMap K L (M i j)
  map_add' M N := by
    ext i j
    exact map_add (algebraMap K L) (M i j) (N i j)
  map_smul' c M := by
    ext i j
    change algebraMap K L (c * M i j) = c • algebraMap K L (M i j)
    rw [map_mul, ← Algebra.smul_def]

lemma matMap33_injective {L : Type*} [Field L] [Algebra K L] [FaithfulSMul K L] :
    Function.Injective (matMap33 (K := K) L) := by
  intro M N h
  ext i j
  exact FaithfulSMul.algebraMap_injective K L (congrFun (congrFun h i) j)

def matCurry (R : Type*) [Semiring R] :
    Matrix (Fin 3) (Fin 3) R ≃ₗ[R] (Fin 3 × Fin 3 → R) where
  toFun M := fun p => M p.1 p.2
  invFun f := fun i j => f (i, j)
  map_add' M N := by
    funext p
    rfl
  map_smul' c M := by
    funext p
    rfl
  left_inv M := by
    rfl
  right_inv f := by
    rfl

lemma outer3_ne_zero {w lam : Fin 3 → K} (hw : w ≠ 0) (hlam : lam ≠ 0) :
    outer3 w lam ≠ 0 := by
  intro hzero
  apply hw
  funext i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hlam
  have hentry := congrFun (congrFun hzero i) j
  simp only [outer3, Matrix.vecMulVec_apply, Matrix.zero_apply] at hentry
  exact (mul_eq_zero.mp hentry).resolve_right hj

lemma matMap33_outer {L : Type*} [Field L] [Algebra K L]
    (w lam : Fin 3 → K) :
    matMap33 (K := K) L (outer3 w lam) =
      outer3 (vecMap3 (K := K) L w) (vecMap3 (K := K) L lam) := by
  ext i j
  change algebraMap K L (w i * lam j) = algebraMap K L (w i) * algebraMap K L (lam j)
  rw [map_mul]

lemma matMap33_one {L : Type*} [Field L] [Algebra K L] :
    matMap33 (K := K) L (1 : Mat33 K) =
      (1 : Matrix (Fin 3) (Fin 3) L) := by
  ext i j
  change algebraMap K L ((1 : Mat33 K) i j) = (1 : Matrix (Fin 3) (Fin 3) L) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply, Matrix.one_apply, if_pos rfl, if_pos rfl, map_one]
  · rw [Matrix.one_apply, Matrix.one_apply, if_neg hij, if_neg hij, map_zero]

lemma matMap_linearIndependent {L : Type*} [Field L] [Algebra K L]
    [FaithfulSMul K L] [IsDomain L]
    {ι : Type*} {M : ι → Mat33 K} (hM : LinearIndependent K M) :
    LinearIndependent L (fun i => matMap33 (K := K) L (M i)) := by
  classical
  let cK := matCurry K
  let cL := matCurry L
  have hMcur : LinearIndependent K (fun i => cK (M i)) := by
    exact hM.map' cK.toLinearMap (LinearMap.ker_eq_bot.mpr cK.injective)
  have hLind : LinearIndependent L
      (fun i => algebraMap K L ∘ (fun p => cK (M i) p)) :=
    (linearIndependent_algebraMap_comp_iff (R := K) (S := L)
      (v := fun i p => cK (M i) p)).mpr hMcur
  have hcur : LinearIndependent L (fun i => cL (matMap33 (K := K) L (M i))) := by
    convert hLind using 2 with i
    funext p
    rfl
  have h := hcur.map' cL.symm.toLinearMap (LinearMap.ker_eq_bot.mpr cL.symm.injective)
  have h' : LinearIndependent L (fun i => cL.symm (cL (matMap33 (K := K) L (M i)))) := h
  have hfun : (fun i => cL.symm (cL (matMap33 (K := K) L (M i)))) =
      (fun i => matMap33 (K := K) L (M i)) := by
    funext i
    exact cL.symm_apply_apply _
  rw [hfun] at h'
  exact h'

lemma finrank_comap_vecMap_le {L : Type*} [Field L] [Algebra K L]
    [FaithfulSMul K L] [IsDomain L]
    (ell : Submodule L (Fin 3 → L)) :
    Module.finrank K ((ell.restrictScalars K).comap (vecMap3 (K := K) L)) ≤
      Module.finrank L ell := by
  classical
  let s := (ell.restrictScalars K).comap (vecMap3 (K := K) L)
  haveI : Module.Free K s := Module.Free.of_basis (Module.Basis.ofVectorSpace K s)
  let b := Module.finBasis K s
  have hv : LinearIndependent K (fun i : Fin (Module.finrank K s) =>
      ((b i : s) : Fin 3 → K)) := by
    exact b.linearIndependent.map' s.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hLind : LinearIndependent L (fun i : Fin (Module.finrank K s) =>
      vecMap3 (K := K) L (((b i : s) : Fin 3 → K))) := by
    have h := (linearIndependent_algebraMap_comp_iff (R := K) (S := L)
      (v := fun i p => (((b i : s) : Fin 3 → K)) p)).mpr hv
    have hfun : (fun i => algebraMap K L ∘ (fun p => (((b i : s) : Fin 3 → K)) p)) =
        (fun i => vecMap3 (K := K) L (((b i : s) : Fin 3 → K))) := by
      funext i p
      rfl
    rw [← hfun]
    exact h
  have hmem : ∀ i : Fin (Module.finrank K s),
      vecMap3 (K := K) L (((b i : s) : Fin 3 → K)) ∈ ell := by
    intro i
    have hbi : vecMap3 (K := K) L ((b i : s) : Fin 3 → K) ∈ ell := (b i).2
    exact hbi
  let wfamily : Fin (Module.finrank K s) → ell :=
    fun i => ⟨vecMap3 (K := K) L (((b i : s) : Fin 3 → K)), hmem i⟩
  have hw : LinearIndependent L wfamily := hLind.codRestrict ell hmem
  have hcard := hw.fintype_card_le_finrank
  simpa using hcard

lemma right_factor_covered (hplane : Statement_lem_rank_one_plane (K := K))
    (C : Submodule K (Mat33 K)) (hCdim : Module.finrank K C = 3)
    (hI : (1 : Mat33 K) ∈ C) :
    ∃ (ellK : Submodule K (Fin 3 → K)) (pK : Fin 4 → Submodule K (Fin 3 → K)),
      Module.finrank K ellK ≤ 2 ∧
      (∀ i, Module.finrank K (pK i) ≤ 1) ∧
      ∀ (w lam : Fin 3 → K), w ≠ 0 → lam ≠ 0 → outer3 w lam ∈ C →
        lam ∈ ellK ∨ ∃ i : Fin 4, lam ∈ pK i := by
  classical
  let L := AlgebraicClosure K
  haveI : Module.Free K C := Module.Free.of_basis (Module.Basis.ofVectorSpace K C)
  let bC := Module.finBasisOfFinrankEq K C hCdim
  let v : Fin 3 → Mat33 K := fun i => (bC i : C).1
  have hv : LinearIndependent K v := by
    exact bC.linearIndependent.map' C.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hLind : LinearIndependent L (fun i : Fin 3 => matMap33 (K := K) L (v i)) :=
    matMap_linearIndependent (K := K) (L := L) hv
  let C_L : Submodule L (Matrix (Fin 3) (Fin 3) L) :=
    Submodule.span L (Set.range fun i : Fin 3 => matMap33 (K := K) L (v i))
  have hCdimL : Module.finrank L C_L = 3 := by
    have h := finrank_span_eq_card (R := L) hLind
    simpa [C_L] using h
  have mem_C_L : ∀ x ∈ C, matMap33 (K := K) L x ∈ C_L := by
    intro x hx
    let xC : C := ⟨x, hx⟩
    have hrepr := bC.sum_repr xC
    have hx_eq : x = ∑ i : Fin 3, bC.repr xC i • v i := by
      have h := congrArg (fun y : C => (y : Mat33 K)) (bC.sum_repr xC)
      simp only [Submodule.coe_sum, Submodule.coe_smul, v] at h
      exact h.symm
    rw [hx_eq, map_sum]
    apply Submodule.sum_mem
    intro i _
    have hsm : matMap33 (K := K) L (bC.repr xC i • v i) =
        algebraMap K L (bC.repr xC i) • matMap33 (K := K) L (v i) := by
      rw [map_smul, IsScalarTower.algebraMap_smul]
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hI_L : (1 : Matrix (Fin 3) (Fin 3) L) ∈ C_L := by
    rw [← matMap33_one (K := K) (L := L)]
    exact mem_C_L _ hI
  obtain ⟨ell, hell, p, hp, hcover⟩ := hplane C_L hCdimL hI_L
  have hell_le2 : Module.finrank L ell ≤ 2 := by
    rcases hell with h | h
    · rw [h]
      simp only [finrank_bot]
      exact Nat.zero_le 2
    · rw [h]
  have hp_le1 : ∀ i : Fin 4, Module.finrank L (p i) ≤ 1 := by
    intro i
    rcases hp i with h | h
    · rw [h]
      simp only [finrank_bot]
      exact Nat.zero_le 1
    · rw [h]
  let ellK : Submodule K (Fin 3 → K) :=
    (ell.restrictScalars K).comap (vecMap3 (K := K) L)
  let pK : Fin 4 → Submodule K (Fin 3 → K) :=
    fun i => ((p i).restrictScalars K).comap (vecMap3 (K := K) L)
  refine ⟨ellK, pK, ?_, ?_, ?_⟩
  · exact (finrank_comap_vecMap_le (K := K) (L := L) ell).trans hell_le2
  · intro i
    exact (finrank_comap_vecMap_le (K := K) (L := L) (p i)).trans (hp_le1 i)
  · intro w lam hw hlam hM
    have hwL : vecMap3 (K := K) L w ≠ 0 := by
      intro hzero
      apply hw
      apply vecMap3_injective (K := K) (L := L)
      simpa using hzero
    have hlamL : vecMap3 (K := K) L lam ≠ 0 := by
      intro hzero
      apply hlam
      apply vecMap3_injective (K := K) (L := L)
      simpa using hzero
    have hM_L : matMap33 (K := K) L (outer3 w lam) ∈ C_L := mem_C_L _ hM
    have heq := matMap33_outer (K := K) (L := L) w lam
    have hrank : Matrix.rank (matMap33 (K := K) L (outer3 w lam)) ≤ 1 := by
      rw [heq]
      exact Matrix.rank_vecMulVec_le _ _
    have hne : matMap33 (K := K) L (outer3 w lam) ≠ 0 := by
      rw [heq]
      exact outer3_ne_zero hwL hlamL
    have hcov := hcover (matMap33 (K := K) L (outer3 w lam)) hM_L hrank hne
      (vecMap3 (K := K) L lam) hlamL ⟨vecMap3 (K := K) L w, heq⟩
    rcases hcov with hmem | ⟨i, hi⟩
    · left
      show vecMap3 (K := K) L lam ∈ ell.restrictScalars K
      exact hmem
    · right
      refine ⟨i, ?_⟩
      show vecMap3 (K := K) L lam ∈ (p i).restrictScalars K
      exact hi

/-! ## Helpers for the `s = 0` assembly -/

section AssemblyHelpers

lemma exists_span_singleton_of_finrank_le_one {n : ℕ}
    (W : Submodule K (Fin n → K)) (hW : Module.finrank K W ≤ 1) :
    ∃ v : Fin n → K, W = Submodule.span K ({v} : Set (Fin n → K)) := by
  classical
  by_cases hbot : W = ⊥
  · refine ⟨0, ?_⟩
    rw [hbot]
    exact (Submodule.span_zero_singleton (R := K) (M := Fin n → K)).symm
  · obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hbot
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact hcon x hx
    have hle : Submodule.span K ({w} : Set (Fin n → K)) ≤ W := by
      apply Submodule.span_le.mpr
      rintro x rfl
      exact hwW
    have hWpos : 1 ≤ Module.finrank K W := by
      rw [Submodule.one_le_finrank_iff]
      exact hbot
    have hspan1 : Module.finrank K (Submodule.span K ({w} : Set (Fin n → K))) = 1 := by
      rw [finrank_span_singleton hw0]
    refine ⟨w, ?_⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [hspan1]; exact le_antisymm hWpos hW)).symm

lemma one_add_finrank_ker_of_dual_ne_zero {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : V →ₗ[K] K) (hφ : φ ≠ 0) :
    1 + Module.finrank K (LinearMap.ker φ) = Module.finrank K V := by
  classical
  have hne : ∃ x : V, φ x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hφ
    ext x
    exact hcon x
  have hsurj : Function.Surjective φ := by
    intro a
    obtain ⟨x, hx⟩ := hne
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, map_zero φ⟩
    · refine ⟨(a / φ x) • x, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ a hx
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top_of_surjective φ hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self] at hrn
  exact hrn

lemma exists_sub_smul_mem_dualAnnihilator
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (φ ψ : Module.Dual K V)
    (h : ∀ x ∈ S, φ x = 0 → ψ x = 0) :
    ∃ α : K, ψ - α • φ ∈ S.dualAnnihilator := by
  classical
  by_cases hφ : ∃ x0 : V, x0 ∈ S ∧ φ x0 ≠ 0
  · obtain ⟨x0, hx0S, hx0⟩ := hφ
    let α : K := ψ x0 / φ x0
    refine ⟨α, ?_⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hxS
    have hxmem : x - (φ x / φ x0) • x0 ∈ S :=
      S.sub_mem hxS (S.smul_mem _ hx0S)
    have hcomb : φ (x - (φ x / φ x0) • x0) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      have hc : (φ x / φ x0) * φ x0 = φ x := div_mul_cancel₀ (φ x) hx0
      rw [hc, sub_self]
    have hzero : ψ (x - (φ x / φ x0) • x0) = 0 := h _ hxmem hcomb
    rw [map_sub, map_smul, smul_eq_mul] at hzero
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hαφx : α * φ x = (φ x / φ x0) * ψ x0 := by
      simp only [α]
      ring
    rw [hαφx]
    exact hzero
  · push_neg at hφ
    refine ⟨0, ?_⟩
    rw [zero_smul, sub_zero, Submodule.mem_dualAnnihilator]
    intro x hxS
    exact h x hxS (hφ x hxS)

lemma dprod_comm {n : ℕ} (a b : Fin n → K) : dprod a b = dprod b a := by
  simp only [dprod]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma dprod_sub_right {n : ℕ} (a b c : Fin n → K) :
    dprod a (b - c) = dprod a b - dprod a c := by
  simp only [dprod, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma outer3_mulVec (a b v : Fin 3 → K) :
    (outer3 a b).mulVec v = (dprod b v) • a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, outer3, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, dprod, Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma funSl3_one_eq_zero : funSl3 (K := K) (1 : Mat33 K) = 0 := by
  apply LinearMap.ext
  intro Y
  change mPair (1 : Mat33 K) Y.1 = 0
  rw [mPair_one_eq_trace]
  exact (mem_sl3_iff Y.1).mp Y.2

lemma funSl3_zero : funSl3 (K := K) (0 : Mat33 K) = 0 := by
  change funSl3Lin (K := K) 0 = 0
  exact map_zero (funSl3Lin (K := K))

lemma funSl3_add (M N : Mat33 K) :
    funSl3 (K := K) (M + N) = funSl3 (K := K) M + funSl3 (K := K) N := by
  change funSl3Lin (K := K) (M + N) = funSl3Lin (K := K) M + funSl3Lin (K := K) N
  exact map_add (funSl3Lin (K := K)) M N

lemma funSl3_smul (a : K) (M : Mat33 K) :
    funSl3 (K := K) (a • M) = a • funSl3 (K := K) M := by
  change funSl3Lin (K := K) (a • M) = a • funSl3Lin (K := K) M
  exact map_smul (funSl3Lin (K := K)) a M

lemma funSl3_sub (M N : Mat33 K) :
    funSl3 (K := K) (M - N) = funSl3 (K := K) M - funSl3 (K := K) N := by
  change funSl3Lin (K := K) (M - N) = funSl3Lin (K := K) M - funSl3Lin (K := K) N
  exact map_sub (funSl3Lin (K := K)) M N

lemma outer3_sub_right (a b c : Fin 3 → K) :
    outer3 a (b - c) = outer3 a b - outer3 a c := by
  ext i j
  simp only [outer3, Matrix.vecMulVec_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub]

lemma outer3_smul_right (a : Fin 3 → K) (c : K) (b : Fin 3 → K) :
    outer3 a (c • b) = c • outer3 a b := by
  ext i j
  simp only [outer3, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma outer3_ne_zero' {a b : Fin 3 → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    outer3 a b ≠ 0 := by
  intro hzero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  have he := congrFun (congrFun hzero i) j
  simp only [outer3, Matrix.vecMulVec_apply, Matrix.zero_apply] at he
  exact (mul_eq_zero.mp he).elim hi hj

lemma independent_of_notMem_span_pair {p h : Bdual K} (hp : p ≠ 0)
    (hh : h ∉ Submodule.span K ({p} : Set (Bdual K))) {a b : K}
    (hab : a • p + b • h = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hp, rfl⟩
  · exfalso
    apply hh
    rw [Submodule.mem_span_singleton]
    have h1 : b • h = -(a • p) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hab
    have h3 : h = (-(b⁻¹ * a)) • p := by
      calc h = b⁻¹ • (b • h) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = b⁻¹ • (-(a • p)) := by rw [h1]
        _ = -(b⁻¹ • (a • p)) := smul_neg _ _
        _ = -((b⁻¹ * a) • p) := by rw [smul_smul]
        _ = (-(b⁻¹ * a)) • p := (neg_smul _ _).symm
    exact ⟨-(b⁻¹ * a), h3.symm⟩

lemma outer3_shift_ne_smul_e0 {ell z w : Fin 3 → K} (hell : ell ≠ 0)
    (hz0 : z 0 = 0) (hz : z ≠ 0) (hw : w ≠ 0) (a c : K) :
    outer3 w (a • e0v + z) ≠ c • outer3 ell e0v := by
  intro h
  have hz12 : z 1 ≠ 0 ∨ z 2 ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hz
    funext i
    fin_cases i
    · change z 0 = 0
      exact hz0
    · change z 1 = 0
      exact hh.1
    · change z 2 = 0
      exact hh.2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  rcases hz12 with h1 | h2
  · have he := congrFun (congrFun h i) 1
    have hL : outer3 w (a • e0v + z) i 1 = w i * z 1 := by
      simp only [outer3, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, e0v_one, mul_zero, zero_add, add_zero]
    have hR : (c • outer3 ell e0v) i 1 = 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, outer3, Matrix.vecMulVec_apply,
        e0v_one, mul_zero]
    rw [hL, hR] at he
    exact (mul_ne_zero hi h1) he
  · have he := congrFun (congrFun h i) 2
    have hL : outer3 w (a • e0v + z) i 2 = w i * z 2 := by
      simp only [outer3, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, e0v_two, mul_zero, zero_add, add_zero]
    have hR : (c • outer3 ell e0v) i 2 = 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, outer3, Matrix.vecMulVec_apply,
        e0v_two, mul_zero]
    rw [hL, hR] at he
    exact (mul_ne_zero hi h2) he

lemma wedge_mem_of_rank_one_rays
    (ell : Fin 3 → K) (hell : ell ≠ 0)
    (z : Fin 3 → K) (hz0 : z 0 = 0) (hz : z ≠ 0)
    (h : Bdual K)
    (hh : h ∉ Submodule.span K
      ({funSl3 (K := K) (outer3 ell e0v)} : Set (Bdual K)))
    (a0 a1 : K) (hne : a0 ≠ a1)
    (Vmat : Submodule K (Mat33 K))
    (hV : ∀ M : Mat33 K,
      M ∈ Vmat ↔ funSl3 (K := K) M ∈ Submodule.span K
        ({funSl3 (K := K) (outer3 ell e0v), h} : Set (Bdual K)))
    (hw0 : ∃ w : Fin 3 → K, w ≠ 0 ∧ outer3 w (a0 • e0v + z) ∈ Vmat)
    (hw1 : ∃ w : Fin 3 → K, w ≠ 0 ∧ outer3 w (a1 • e0v + z) ∈ Vmat) :
    outer3 ell z ∈ Vmat := by
  classical
  let M0mat : Mat33 K := outer3 ell e0v
  let p : Bdual K := funSl3 (K := K) M0mat
  have hz12 : z 1 ≠ 0 ∨ z 2 ≠ 0 := by
    by_contra hh12
    push_neg at hh12
    apply hz
    funext i
    fin_cases i
    · change z 0 = 0
      exact hz0
    · change z 1 = 0
      exact hh12.1
    · change z 2 = 0
      exact hh12.2
  have hlam_ne : ∀ a : K, a • e0v + z ≠ 0 := by
    intro a hzero
    rcases hz12 with h1 | h2
    · have h := congrFun hzero 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0v_one, mul_zero,
        zero_add, Pi.zero_apply] at h
      exact h1 h
    · have h := congrFun hzero 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0v_two, mul_zero,
        zero_add, Pi.zero_apply] at h
      exact h2 h
  have hp_ne : p ≠ 0 := by
    intro hp0
    have heq : funSl3 (K := K) M0mat = funSl3 (K := K) (0 : Mat33 K) := by
      change p = funSl3 (K := K) (0 : Mat33 K)
      rw [hp0, funSl3_zero]
    obtain ⟨c, hc⟩ := (funSl3_eq_iff (K := K) M0mat 0).mp heq
    have h11 := congrFun (congrFun hc 1) 1
    simp only [M0mat, outer3, Matrix.vecMulVec_apply, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, if_true,
      smul_eq_mul, e0v_one, mul_zero] at h11
    have hc0 : c = 0 := by
      have h := h11.symm
      simpa only [mul_one, sub_zero] using h
    have houter0 : M0mat = 0 := by
      rw [hc0, zero_smul] at hc
      simpa only [sub_zero] using hc
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hell
    have hentry := congrFun (congrFun houter0 i) 0
    simp only [M0mat, outer3, Matrix.vecMulVec_apply, Matrix.zero_apply,
      e0v_zero, mul_one] at hentry
    exact hi hentry
  have hpmem : p ∈ Submodule.span K ({p, h} : Set (Bdual K)) :=
    Submodule.subset_span (Or.inl rfl)
  have hhmem : h ∈ Submodule.span K ({p, h} : Set (Bdual K)) :=
    Submodule.subset_span (Or.inr rfl)
  obtain ⟨H, hH⟩ := funSl3_surjective (K := K) h
  have hHfun : funSl3 (K := K) H = h := hH
  have hIV : (1 : Mat33 K) ∈ Vmat := by
    exact (hV (1 : Mat33 K)).mpr (by rw [funSl3_one_eq_zero]; exact Submodule.zero_mem _)
  have hM0V : M0mat ∈ Vmat := (hV M0mat).mpr hpmem
  have hHV : H ∈ Vmat := (hV H).mpr (by rw [hHfun]; exact hhmem)
  let v : Fin 3 → Mat33 K := ![1, M0mat, H]
  have hv0 : v 0 = (1 : Mat33 K) := rfl
  have hv1 : v 1 = M0mat := rfl
  have hv2 : v 2 = H := rfl
  have hmem_span_v : ∀ M : Mat33 K, M ∈ Vmat →
      ∃ x y zc : K, x • (1 : Mat33 K) + y • M0mat + zc • H = M := by
    intro M hM
    have hfun : funSl3 (K := K) M ∈ Submodule.span K ({p, h} : Set (Bdual K)) :=
      (hV M).mp hM
    rw [Submodule.mem_span_pair] at hfun
    obtain ⟨a, b, hab⟩ := hfun
    have hker : funSl3 (K := K) (M - a • M0mat - b • H) = 0 := by
      rw [funSl3_sub, funSl3_sub, funSl3_smul, funSl3_smul, hHfun]
      change funSl3 (K := K) M - a • p - b • h = 0
      rw [← hab]
      abel
    have heq0 : funSl3 (K := K) (M - a • M0mat - b • H) =
        funSl3 (K := K) (0 : Mat33 K) := by
      rw [hker, funSl3_zero]
    obtain ⟨c, hc⟩ :=
      (funSl3_eq_iff (K := K) (M - a • M0mat - b • H) 0).mp heq0
    have hc' : M - a • M0mat - b • H = c • (1 : Mat33 K) := by
      simpa only [sub_zero] using hc
    refine ⟨c, a, b, ?_⟩
    rw [← hc']
    abel
  have hVspan : Vmat = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · intro M hM
      obtain ⟨x, y, zc, hxyz⟩ := hmem_span_v M hM
      have h1r : (1 : Mat33 K) ∈ Submodule.span K (Set.range v) :=
        Submodule.subset_span ⟨0, hv0⟩
      have hM0r : M0mat ∈ Submodule.span K (Set.range v) :=
        Submodule.subset_span ⟨1, hv1⟩
      have hHr : H ∈ Submodule.span K (Set.range v) :=
        Submodule.subset_span ⟨2, hv2⟩
      have hgen : x • (1 : Mat33 K) + y • M0mat + zc • H ∈
          Submodule.span K (Set.range v) := by
        apply Submodule.add_mem
        · apply Submodule.add_mem
          · exact Submodule.smul_mem _ x h1r
          · exact Submodule.smul_mem _ y hM0r
        · exact Submodule.smul_mem _ zc hHr
      rwa [hxyz] at hgen
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      fin_cases i
      · change v 0 ∈ Vmat
        exact hIV
      · change v 1 ∈ Vmat
        exact hM0V
      · change v 2 ∈ Vmat
        exact hHV
  have h1nz : (1 : Mat33 K) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.one_apply, Matrix.zero_apply, if_true] at h00
    exact one_ne_zero h00
  have hLind_v : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • (1 : Mat33 K) + g 1 • M0mat + g 2 • H = 0 := by
      simpa [v, Fin.sum_univ_three] using hg
    have hfs : g 1 • p + g 2 • h = 0 := by
      have h := congrArg (fun M : Mat33 K => funSl3 (K := K) M) hsum
      simp only [funSl3_add, funSl3_smul, funSl3_one_eq_zero, hHfun,
        funSl3_zero, smul_zero, zero_add, add_zero] at h
      simpa only [p, M0mat] using h
    have hind := independent_of_notMem_span_pair hp_ne hh hfs
    have hg1 : g 1 = 0 := hind.1
    have hg2 : g 2 = 0 := hind.2
    have hg0 : g 0 = 0 := by
      have h1 : g 1 • M0mat + g 2 • H = 0 := by
        rw [hg1, hg2]
        simp only [zero_smul, add_zero]
      have h0 : g 0 • (1 : Mat33 K) = 0 := by
        have hs' := hsum
        rw [show g 0 • (1 : Mat33 K) + g 1 • M0mat + g 2 • H =
            g 0 • (1 : Mat33 K) + (g 1 • M0mat + g 2 • H) by abel] at hs'
        rw [h1, add_zero] at hs'
        exact hs'
      exact (smul_eq_zero.mp h0).resolve_right h1nz
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hVdim : Module.finrank K Vmat = 3 := by
    rw [hVspan]
    have h := finrank_span_eq_card (R := K) hLind_v
    simpa using h
  let rho : Fin 3 → K :=
    z 2 • (Pi.single (1 : Fin 3) (1 : K)) + (- z 1) • (Pi.single (2 : Fin 3) (1 : K))
  have hrho_ne : rho ≠ 0 := by
    intro h0
    have h12 : (2 : Fin 3) ≠ 1 := by norm_num
    have h21 : (1 : Fin 3) ≠ 2 := by norm_num
    have h1 := congrFun h0 1
    have h2 := congrFun h0 2
    simp only [rho, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h21, mul_zero, mul_one,
      add_zero, Pi.zero_apply] at h1 h2
    have hz1 : z 1 = 0 := by
      have h2' : -z 1 = 0 := by simpa only [zero_add] using h2
      exact neg_eq_zero.mp h2'
    have hz2 : z 2 = 0 := h1
    apply hz
    funext i
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2
  have hd_e0 : dprod (e0v (K := K)) rho = 0 := by
    simp only [rho, dprod_add_right, dprod_smul_right, dprod_single_right,
      e0v_one, e0v_two, mul_zero, mul_one]
    ring
  have hd_z : dprod z rho = 0 := by
    simp only [rho, dprod_add_right, dprod_smul_right, dprod_single_right]
    ring
  let π : Mat33 K →ₗ[K] (Fin 3 → K) := mulVecRight3 (K := K) rho
  have hπI : π (1 : Mat33 K) = rho := by
    change (1 : Mat33 K).mulVec rho = rho
    exact Matrix.one_mulVec rho
  have hπM0 : π M0mat = 0 := by
    change (outer3 ell e0v).mulVec rho = 0
    rw [outer3_mulVec, hd_e0, zero_smul]
  have hπ_outer : ∀ (a : K) (w : Fin 3 → K),
      π (outer3 w (a • e0v + z)) = 0 := by
    intro a w
    change (outer3 w (a • e0v + z)).mulVec rho = 0
    rw [outer3_mulVec]
    have hlam : dprod (a • e0v + z) rho = 0 := by
      rw [dprod_add_left, dprod_smul_left, hd_e0, hd_z]
      simp only [mul_zero, zero_add]
    rw [hlam, zero_smul]
  let f : Vmat →ₗ[K] (Fin 3 → K) := π.comp Vmat.subtype
  have hf_apply : ∀ (M : Mat33 K) (hM : M ∈ Vmat), f ⟨M, hM⟩ = π M := by
    intro M hM
    rfl
  obtain ⟨w0, hw0ne, hW0V⟩ := hw0
  obtain ⟨w1, hw1ne, hW1V⟩ := hw1
  let W0mat : Mat33 K := outer3 w0 (a0 • e0v + z)
  let W1mat : Mat33 K := outer3 w1 (a1 • e0v + z)
  have hfM0 : f ⟨M0mat, hM0V⟩ = 0 := by rw [hf_apply, hπM0]
  have hfW0 : f ⟨W0mat, hW0V⟩ = 0 := by
    rw [hf_apply]
    exact hπ_outer a0 w0
  have hfI : f ⟨(1 : Mat33 K), hIV⟩ = rho := by rw [hf_apply, hπI]
  have hM0W0_ind : ∀ c d : K,
      c • (⟨M0mat, hM0V⟩ : Vmat) + d • (⟨W0mat, hW0V⟩ : Vmat) = 0 →
        c = 0 ∧ d = 0 := by
    intro c d hcd
    have hval := congrArg (fun x : Vmat => (x : Mat33 K)) hcd
    simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at hval
    by_cases hd : d = 0
    · rw [hd, zero_smul, add_zero] at hval
      have hc := (smul_eq_zero.mp hval).resolve_right (outer3_ne_zero' hell e0v_ne_zero)
      exact ⟨hc, hd⟩
    · exfalso
      have hW : W0mat = (-(d⁻¹ * c)) • M0mat := by
        have h1 : d • W0mat = -(c • M0mat) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact hval
        calc W0mat = d⁻¹ • (d • W0mat) := by
              rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = d⁻¹ • (-(c • M0mat)) := by rw [h1]
          _ = -(d⁻¹ • (c • M0mat)) := smul_neg _ _
          _ = -((d⁻¹ * c) • M0mat) := by rw [smul_smul]
          _ = (-(d⁻¹ * c)) • M0mat := (neg_smul _ _).symm
      exact outer3_shift_ne_smul_e0 (ell := ell) (z := z) (w := w0) hell hz0 hz hw0ne a0
        (-(d⁻¹ * c)) hW
  have hker_ge2 : 2 ≤ Module.finrank K (LinearMap.ker f) := by
    let vMW : Fin 2 → Vmat := ![⟨M0mat, hM0V⟩, ⟨W0mat, hW0V⟩]
    have hLindMW : LinearIndependent K vMW := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • M0mat + g 1 • W0mat = 0 := by
        have hval := congrArg (fun x : Vmat => (x : Mat33 K)) hg
        simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
          Submodule.coe_zero] at hval
        simpa only [vMW, Matrix.cons_val_zero, Matrix.cons_val_one,
          Subtype.coe_mk] using hval
      have hindMW := hM0W0_ind (g 0) (g 1) (by
        apply Subtype.ext
        simpa only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] using hsum)
      intro i
      fin_cases i
      · exact hindMW.1
      · exact hindMW.2
    have hmemker : ∀ i : Fin 2, vMW i ∈ LinearMap.ker f := by
      intro i
      fin_cases i
      · change f ⟨M0mat, hM0V⟩ = 0
        exact hfM0
      · change f ⟨W0mat, hW0V⟩ = 0
        exact hfW0
    have hliKer : LinearIndependent K (fun i : Fin 2 =>
        (⟨vMW i, hmemker i⟩ : LinearMap.ker f)) :=
      hLindMW.codRestrict (LinearMap.ker f) hmemker
    have hcard := hliKer.fintype_card_le_finrank
    simpa using hcard
  have hker_le2 : Module.finrank K (LinearMap.ker f) ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hVdim] at hrn
    have hrho_mem : rho ∈ LinearMap.range f := by
      refine ⟨⟨(1 : Mat33 K), hIV⟩, ?_⟩
      exact hfI
    have hrange_ne : LinearMap.range f ≠ ⊥ := by
      intro hbot
      have hmem : rho ∈ (⊥ : Submodule K (Fin 3 → K)) := by
        rw [← hbot]
        exact hrho_mem
      rw [Submodule.mem_bot] at hmem
      exact hrho_ne hmem
    have hpos : 1 ≤ Module.finrank K (LinearMap.range f) := by
      rw [Submodule.one_le_finrank_iff]
      exact hrange_ne
    linarith
  have hker_eq2 : Module.finrank K (LinearMap.ker f) = 2 :=
    le_antisymm hker_le2 hker_ge2
  have hrange_fin1 : Module.finrank K (LinearMap.range f) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hVdim, hker_eq2] at hrn
    linarith
  have hrange_eq : LinearMap.range f = Submodule.span K ({rho} : Set (Fin 3 → K)) := by
    have hle : Submodule.span K ({rho} : Set (Fin 3 → K)) ≤ LinearMap.range f := by
      apply Submodule.span_le.mpr
      rintro x rfl
      exact ⟨⟨(1 : Mat33 K), hIV⟩, hfI⟩
    have hfin : Module.finrank K (Submodule.span K ({rho} : Set (Fin 3 → K))) =
        Module.finrank K (LinearMap.range f) := by
      rw [finrank_span_singleton hrho_ne, hrange_fin1]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  have hH_range : f ⟨H, hHV⟩ ∈ LinearMap.range f := LinearMap.mem_range_self f ⟨H, hHV⟩
  rw [hrange_eq, Submodule.mem_span_singleton] at hH_range
  obtain ⟨cH, hcH⟩ := hH_range
  let H' : Mat33 K := H - cH • (1 : Mat33 K)
  have hH'fun : funSl3 (K := K) H' = h := by
    rw [funSl3_sub, funSl3_smul, funSl3_one_eq_zero, smul_zero, sub_zero]
    exact hHfun
  have hH'V : H' ∈ Vmat := (hV H').mpr (by rw [hH'fun]; exact hhmem)
  have hfH' : f ⟨H', hH'V⟩ = 0 := by
    rw [hf_apply]
    change (H - cH • (1 : Mat33 K)).mulVec rho = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hHpi : π H = cH • rho := by
      rw [← hf_apply H hHV]
      exact hcH.symm
    change π H - cH • π (1 : Mat33 K) = 0
    rw [hHpi, hπI, sub_self]
  have hmem_span_H' : ∀ M : Mat33 K, M ∈ Vmat →
      ∃ x y zc : K, x • (1 : Mat33 K) + y • M0mat + zc • H' = M := by
    intro M hM
    have hfun : funSl3 (K := K) M ∈ Submodule.span K ({p, h} : Set (Bdual K)) :=
      (hV M).mp hM
    rw [Submodule.mem_span_pair] at hfun
    obtain ⟨a, b, hab⟩ := hfun
    have hker : funSl3 (K := K) (M - a • M0mat - b • H') = 0 := by
      rw [funSl3_sub, funSl3_sub, funSl3_smul, funSl3_smul, hH'fun]
      change funSl3 (K := K) M - a • p - b • h = 0
      rw [← hab]
      abel
    have heq0 : funSl3 (K := K) (M - a • M0mat - b • H') =
        funSl3 (K := K) (0 : Mat33 K) := by
      rw [hker, funSl3_zero]
    obtain ⟨c, hc⟩ :=
      (funSl3_eq_iff (K := K) (M - a • M0mat - b • H') 0).mp heq0
    have hc' : M - a • M0mat - b • H' = c • (1 : Mat33 K) := by
      simpa only [sub_zero] using hc
    refine ⟨c, a, b, ?_⟩
    rw [← hc']
    abel
  have hrep : ∀ (a : K) (w : Fin 3 → K), w ≠ 0 →
      outer3 w (a • e0v + z) ∈ Vmat →
      ∃ β γ : K, outer3 w (a • e0v + z) = β • M0mat + γ • H' := by
    intro a w hw hWV
    obtain ⟨x, y, zc, hxyz⟩ := hmem_span_H' (outer3 w (a • e0v + z)) hWV
    have hπH' : π H' = 0 := by
      rw [← hf_apply H' hH'V]
      exact hfH'
    have hπeq := congrArg (fun M : Mat33 K => π M) hxyz
    have hL0 : π (outer3 w (a • e0v + z)) = 0 := hπ_outer a w
    have hR0 : π (x • (1 : Mat33 K) + y • M0mat + zc • H') = x • rho := by
      simp only [map_add, map_smul, hπI, hπM0, hπH']
      change x • rho + y • (0 : Fin 3 → K) + zc • (0 : Fin 3 → K) = x • rho
      simp only [smul_zero, add_zero]
    rw [hR0, hL0] at hπeq
    have hx : x = 0 := (smul_eq_zero.mp hπeq).resolve_right hrho_ne
    refine ⟨y, zc, ?_⟩
    rw [← hxyz, hx]
    simp only [zero_smul, zero_add]
  obtain ⟨β0, γ0, hEq0⟩ := hrep a0 w0 hw0ne hW0V
  obtain ⟨β1, γ1, hEq1⟩ := hrep a1 w1 hw1ne hW1V
  have hcol0 : ∀ (a : K) (w : Fin 3 → K) (β γ : K),
      outer3 w (a • e0v + z) = β • M0mat + γ • H' →
      ∀ i, a * w i = β * ell i + γ * H' i 0 := by
    intro a w β γ hEq i
    have he := congrFun (congrFun hEq i) 0
    have hL : outer3 w (a • e0v + z) i 0 = a * w i := by
      simp only [outer3, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, e0v_zero, mul_one, hz0, add_zero]
      ring
    have hR : (β • M0mat + γ • H') i 0 = β * ell i + γ * H' i 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M0mat, outer3,
        Matrix.vecMulVec_apply, e0v_zero, mul_one]
    rw [hL, hR] at he
    exact he
  have hcol1 : ∀ (a : K) (w : Fin 3 → K) (β γ : K),
      outer3 w (a • e0v + z) = β • M0mat + γ • H' →
      ∀ i, w i * z 1 = γ * H' i 1 := by
    intro a w β γ hEq i
    have he := congrFun (congrFun hEq i) 1
    have hL : outer3 w (a • e0v + z) i 1 = w i * z 1 := by
      simp only [outer3, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, e0v_one, mul_zero, zero_add, add_zero]
    have hR : (β • M0mat + γ • H') i 1 = γ * H' i 1 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M0mat, outer3,
        Matrix.vecMulVec_apply, e0v_one, mul_zero, zero_mul, zero_add, add_zero]
    rw [hL, hR] at he
    exact he
  have hcol2 : ∀ (a : K) (w : Fin 3 → K) (β γ : K),
      outer3 w (a • e0v + z) = β • M0mat + γ • H' →
      ∀ i, w i * z 2 = γ * H' i 2 := by
    intro a w β γ hEq i
    have he := congrFun (congrFun hEq i) 2
    have hL : outer3 w (a • e0v + z) i 2 = w i * z 2 := by
      simp only [outer3, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, e0v_two, mul_zero, zero_add, add_zero]
    have hR : (β • M0mat + γ • H') i 2 = γ * H' i 2 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M0mat, outer3,
        Matrix.vecMulVec_apply, e0v_two, mul_zero, zero_mul, zero_add, add_zero]
    rw [hL, hR] at he
    exact he
  have hγne : ∀ (a : K) (w : Fin 3 → K) (β γ : K), w ≠ 0 →
      outer3 w (a • e0v + z) = β • M0mat + γ • H' → γ ≠ 0 := by
    intro a w β γ hw hEq hγ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have h1 := hcol1 a w β γ hEq i
    have h2 := hcol2 a w β γ hEq i
    rw [hγ, zero_mul] at h1 h2
    have hz1 : z 1 = 0 := (mul_eq_zero.mp h1).resolve_left hi
    have hz2 : z 2 = 0 := (mul_eq_zero.mp h2).resolve_left hi
    apply hz
    funext j
    fin_cases j
    · exact hz0
    · exact hz1
    · exact hz2
  have hγ0 : γ0 ≠ 0 := hγne a0 w0 β0 γ0 hw0ne hEq0
  have hγ1 : γ1 ≠ 0 := hγne a1 w1 β1 γ1 hw1ne hEq1
  have hcols_prop : ∃ s0 s1 s2 : K, ∀ i : Fin 3,
      H' i 0 = s0 * ell i ∧ H' i 1 = s1 * ell i ∧ H' i 2 = s2 * ell i := by
    rcases hz12 with hz1 | hz2
    · have hEqc : ∀ (a : K) (w : Fin 3 → K) (β γ : K),
          w ≠ 0 → γ ≠ 0 →
          outer3 w (a • e0v + z) = β • M0mat + γ • H' →
          ∀ i : Fin 3,
            H' i 0 = (a / z 1) * H' i 1 - (β / γ) * ell i := by
        intro a w β γ hw hγ hEq i
        have h0 := hcol0 a w β γ hEq i
        have h1 := hcol1 a w β γ hEq i
        have hwval : w i = (γ / z 1) * H' i 1 := by
          calc w i = w i * (z 1 * (z 1)⁻¹) := by rw [mul_inv_cancel₀ hz1, mul_one]
            _ = (w i * z 1) * (z 1)⁻¹ := by ring
            _ = (γ * H' i 1) * (z 1)⁻¹ := by rw [h1]
            _ = (γ / z 1) * H' i 1 := by rw [div_eq_mul_inv]; ring
        rw [hwval] at h0
        have hmain : γ * H' i 0 = a * (γ / z 1) * H' i 1 - β * ell i := by
          have h0' : a * (γ / z 1) * H' i 1 = β * ell i + γ * H' i 0 := by
            rw [← h0]
            ring
          rw [h0']
          ring
        have hgoal : γ * H' i 0 = γ * ((a / z 1) * H' i 1 - (β / γ) * ell i) := by
          rw [hmain, div_eq_mul_inv]
          field_simp [hγ]
        exact mul_left_cancel₀ hγ hgoal
      let s1 : K := ((β0 / γ0 - β1 / γ1) * z 1) / (a0 - a1)
      let s0 : K := (a0 / z 1) * s1 - β0 / γ0
      let s2 : K := (z 2 / z 1) * s1
      refine ⟨s0, s1, s2, ?_⟩
      intro i
      have hA := hEqc a0 w0 β0 γ0 hw0ne hγ0 hEq0 i
      have hB := hEqc a1 w1 β1 γ1 hw1ne hγ1 hEq1 i
      have hdiff0 : (a0 / z 1) * H' i 1 - (β0 / γ0) * ell i =
          (a1 / z 1) * H' i 1 - (β1 / γ1) * ell i := by
        rw [← hA, ← hB]
      have hdiff : ((a0 - a1) / z 1) * H' i 1 -
          (β0 / γ0 - β1 / γ1) * ell i = 0 := by
        have hring : ((a0 - a1) / z 1) * H' i 1 -
            (β0 / γ0 - β1 / γ1) * ell i =
            ((a0 / z 1) * H' i 1 - (β0 / γ0) * ell i) -
            ((a1 / z 1) * H' i 1 - (β1 / γ1) * ell i) := by
          rw [sub_div]
          ring
        rw [hring, hdiff0, sub_self]
      have hcoef_ne : (a0 - a1) / z 1 ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hne) hz1
      have hCs : ((a0 - a1) / z 1) * s1 = β0 / γ0 - β1 / γ1 := by
        dsimp only [s1]
        field_simp [hz1, sub_ne_zero.mpr hne]
      have hmul : ((a0 - a1) / z 1) * (H' i 1 - s1 * ell i) = 0 := by
        rw [mul_sub, ← mul_assoc, hCs]
        exact hdiff
      have hs1 : H' i 1 = s1 * ell i := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef_ne)
      have hs0 : H' i 0 = s0 * ell i := by
        rw [hA, hs1]
        dsimp only [s0]
        ring
      have hrel : z 2 * H' i 1 = z 1 * H' i 2 := by
        have h10 := hcol1 a0 w0 β0 γ0 hEq0 i
        have h20 := hcol2 a0 w0 β0 γ0 hEq0 i
        have hmul : z 2 * (γ0 * H' i 1) = z 1 * (γ0 * H' i 2) := by
          rw [← h10, ← h20]
          ring
        have hmul' : γ0 * (z 2 * H' i 1) = γ0 * (z 1 * H' i 2) := by
          ring_nf at hmul ⊢
          exact hmul
        exact mul_left_cancel₀ hγ0 hmul'
      have hgoal : z 1 * (H' i 2 - s2 * ell i) = 0 := by
        have h' : z 1 * ((z 2 / z 1) * s1 * ell i) = z 2 * (s1 * ell i) := by
          field_simp [hz1]
        rw [mul_sub, h', ← hs1, hrel, sub_self]
      have hs2 : H' i 2 = s2 * ell i := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left hz1)
      exact ⟨hs0, hs1, hs2⟩
    · let s2 : K := ((β0 / γ0 - β1 / γ1) * z 2) / (a0 - a1)
      let s0 : K := (a0 / z 2) * s2 - β0 / γ0
      let s1 : K := (z 1 / z 2) * s2
      refine ⟨s0, s1, s2, ?_⟩
      intro i
      have hEqc2 : ∀ (a : K) (w : Fin 3 → K) (β γ : K),
          w ≠ 0 → γ ≠ 0 →
          outer3 w (a • e0v + z) = β • M0mat + γ • H' →
          ∀ j : Fin 3,
            H' j 0 = (a / z 2) * H' j 2 - (β / γ) * ell j := by
        intro a w β γ hw hγ hEq j
        have h0 := hcol0 a w β γ hEq j
        have h2 := hcol2 a w β γ hEq j
        have hwval : w j = (γ / z 2) * H' j 2 := by
          calc w j = w j * (z 2 * (z 2)⁻¹) := by rw [mul_inv_cancel₀ hz2, mul_one]
            _ = (w j * z 2) * (z 2)⁻¹ := by ring
            _ = (γ * H' j 2) * (z 2)⁻¹ := by rw [h2]
            _ = (γ / z 2) * H' j 2 := by rw [div_eq_mul_inv]; ring
        rw [hwval] at h0
        have hmain : γ * H' j 0 = a * (γ / z 2) * H' j 2 - β * ell j := by
          have h0' : a * (γ / z 2) * H' j 2 = β * ell j + γ * H' j 0 := by
            rw [← h0]
            ring
          rw [h0']
          ring
        have hgoal : γ * H' j 0 = γ * ((a / z 2) * H' j 2 - (β / γ) * ell j) := by
          rw [hmain, div_eq_mul_inv]
          field_simp [hγ]
        exact mul_left_cancel₀ hγ hgoal
      have hA := hEqc2 a0 w0 β0 γ0 hw0ne hγ0 hEq0 i
      have hB := hEqc2 a1 w1 β1 γ1 hw1ne hγ1 hEq1 i
      have hdiff0 : (a0 / z 2) * H' i 2 - (β0 / γ0) * ell i =
          (a1 / z 2) * H' i 2 - (β1 / γ1) * ell i := by
        rw [← hA, ← hB]
      have hdiff : ((a0 - a1) / z 2) * H' i 2 -
          (β0 / γ0 - β1 / γ1) * ell i = 0 := by
        have hring : ((a0 - a1) / z 2) * H' i 2 -
            (β0 / γ0 - β1 / γ1) * ell i =
            ((a0 / z 2) * H' i 2 - (β0 / γ0) * ell i) -
            ((a1 / z 2) * H' i 2 - (β1 / γ1) * ell i) := by
          rw [sub_div]
          ring
        rw [hring, hdiff0, sub_self]
      have hcoef_ne : (a0 - a1) / z 2 ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hne) hz2
      have hCs : ((a0 - a1) / z 2) * s2 = β0 / γ0 - β1 / γ1 := by
        dsimp only [s2]
        field_simp [hz2, sub_ne_zero.mpr hne]
      have hmul : ((a0 - a1) / z 2) * (H' i 2 - s2 * ell i) = 0 := by
        rw [mul_sub, ← mul_assoc, hCs]
        exact hdiff
      have hs2 : H' i 2 = s2 * ell i := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef_ne)
      have hs0 : H' i 0 = s0 * ell i := by
        rw [hA, hs2]
        dsimp only [s0]
        ring
      have hrel : z 2 * H' i 1 = z 1 * H' i 2 := by
        have h10 := hcol1 a0 w0 β0 γ0 hEq0 i
        have h20 := hcol2 a0 w0 β0 γ0 hEq0 i
        have hmul : z 2 * (γ0 * H' i 1) = z 1 * (γ0 * H' i 2) := by
          rw [← h10, ← h20]
          ring
        have hmul' : γ0 * (z 2 * H' i 1) = γ0 * (z 1 * H' i 2) := by
          ring_nf at hmul ⊢
          exact hmul
        exact mul_left_cancel₀ hγ0 hmul'
      have hs1 : H' i 1 = s1 * ell i := by
        have hgoal : z 2 * (H' i 1 - s1 * ell i) = 0 := by
          have h' : z 2 * (s1 * ell i) = z 1 * (s2 * ell i) := by
            dsimp only [s1]
            field_simp [hz2]
          rw [mul_sub, hrel, hs2, h', sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left hz2)
      exact ⟨hs0, hs1, hs2⟩
  obtain ⟨s0, s1, s2, hs⟩ := hcols_prop
  let rvec : Fin 3 → K := ![s0, s1, s2]
  have hH'outer : H' = outer3 ell rvec := by
    ext i j
    have hij := (hs i)
    fin_cases j
    · change H' i 0 = ell i * rvec 0
      rw [hij.1]
      change s0 * ell i = ell i * s0
      ring
    · change H' i 1 = ell i * rvec 1
      rw [hij.2.1]
      change s1 * ell i = ell i * s1
      ring
    · change H' i 2 = ell i * rvec 2
      rw [hij.2.2]
      change s2 * ell i = ell i * s2
      ring
  have hH'rho : dprod rvec rho = 0 := by
    have h0 : H'.mulVec rho = 0 := by
      change π H' = 0
      exact hfH'
    rw [hH'outer, outer3_mulVec] at h0
    have hsm : (dprod rvec rho) • ell = 0 := h0
    exact (smul_eq_zero.mp hsm).resolve_right hell
  let φrho : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun v => dprod rho v
      map_add' := by intro a b; exact dprod_add_right rho a b
      map_smul' := by
        intro c a
        change dprod rho (c • a) = c * dprod rho a
        exact dprod_smul_right c rho a }
  have hφrho_ne : φrho ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrho_ne
    have hsingle : φrho (Pi.single j (1 : K)) = rho j := by
      change dprod rho (Pi.single j (1 : K)) = rho j
      rw [dprod_single_right, mul_one]
    have hval := congrArg (fun f : (Fin 3 → K) →ₗ[K] K =>
      f (Pi.single j (1 : K))) h0
    change φrho (Pi.single j (1 : K)) = 0 at hval
    rw [hsingle] at hval
    exact hj hval
  have hker_rho : Module.finrank K (LinearMap.ker φrho) = 2 := by
    have h := one_add_finrank_ker_of_dual_ne_zero (K := K) φrho hφrho_ne
    have hdom : Module.finrank K (Fin 3 → K) = 3 :=
      Module.finrank_fin_fun (R := K) (n := 3)
    rw [hdom] at h
    linarith
  have hmem_e0_ker : e0v (K := K) ∈ LinearMap.ker φrho := by
    rw [LinearMap.mem_ker]
    change dprod rho (e0v (K := K)) = 0
    rw [dprod_comm, hd_e0]
  have hmem_z_ker : z ∈ LinearMap.ker φrho := by
    rw [LinearMap.mem_ker]
    change dprod rho z = 0
    rw [dprod_comm, hd_z]
  let pairVec : Fin 2 → (Fin 3 → K) := ![e0v, z]
  have hpair_ind : LinearIndependent K pairVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • (e0v (K := K)) + g 1 • z = 0 := by
      simpa [pairVec, Fin.sum_univ_two] using hg
    have hcoord0 := congrFun hsum 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0v_zero, Pi.zero_apply,
      hz0, mul_zero, mul_one, add_zero] at hcoord0
    have hg0 : g 0 = 0 := hcoord0
    rcases hz12 with h1 | h2
    · have hcoord1 := congrFun hsum 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0v_one, Pi.zero_apply,
        hg0, zero_mul, zero_add] at hcoord1
      have hg1 : g 1 = 0 := (mul_eq_zero.mp hcoord1).resolve_right h1
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    · have hcoord2 := congrFun hsum 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0v_two, Pi.zero_apply,
        hg0, zero_mul, zero_add] at hcoord2
      have hg1 : g 1 = 0 := (mul_eq_zero.mp hcoord2).resolve_right h2
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
  have hspan_le_ker : Submodule.span K (Set.range pairVec) ≤ LinearMap.ker φrho := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    fin_cases i
    · change e0v (K := K) ∈ LinearMap.ker φrho
      exact hmem_e0_ker
    · change z ∈ LinearMap.ker φrho
      exact hmem_z_ker
  have hspan_fin2 : Module.finrank K (Submodule.span K (Set.range pairVec)) = 2 := by
    have h := finrank_span_eq_card (R := K) hpair_ind
    simpa using h
  have hspan_eq_ker : Submodule.span K (Set.range pairVec) = LinearMap.ker φrho := by
    exact Submodule.eq_of_le_of_finrank_eq hspan_le_ker (by rw [hspan_fin2, hker_rho])
  have hrvec_ker : rvec ∈ LinearMap.ker φrho := by
    rw [LinearMap.mem_ker]
    change dprod rho rvec = 0
    rw [dprod_comm]
    exact hH'rho
  rw [← hspan_eq_ker] at hrvec_ker
  have hrange_pair : Set.range pairVec = ({e0v (K := K), z} : Set (Fin 3 → K)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hx
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange_pair] at hrvec_ker
  rw [Submodule.mem_span_pair] at hrvec_ker
  obtain ⟨alpha, beta, hab⟩ := hrvec_ker
  have hbeta_ne : beta ≠ 0 := by
    intro hb
    rw [hb, zero_smul, add_zero] at hab
    have hH'eq : H' = alpha • M0mat := by
      rw [hH'outer, ← hab, outer3_smul_right]
    have hhspan : h = alpha • p := by
      rw [← hH'fun, hH'eq, funSl3_smul]
    apply hh
    rw [hhspan]
    exact Submodule.smul_mem _ alpha
      (Submodule.subset_span (show p ∈ ({p} : Set (Bdual K)) from Set.mem_singleton p))
  have hzexpr : z = beta⁻¹ • rvec - (beta⁻¹ * alpha) • e0v := by
    have h := congrArg (fun x : Fin 3 → K => beta⁻¹ • x) hab
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hbeta_ne, one_smul] at h
    rw [← h]
    abel
  have hz_outer : outer3 ell z = beta⁻¹ • H' - (beta⁻¹ * alpha) • M0mat := by
    rw [hzexpr, outer3_sub_right, outer3_smul_right, outer3_smul_right,
      ← hH'outer]
  rw [hz_outer]
  exact Vmat.sub_mem (Vmat.smul_mem _ hH'V) (Vmat.smul_mem _ hM0V)

def embRowLinear : (Fin 3 → K) →ₗ[K] (Fin 7 → K) where
  toFun v i :=
    if hi : 4 ≤ (i : ℕ) then
      v ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩
    else 0
  map_add' v w := by
    funext i
    by_cases hi : 4 ≤ (i : ℕ)
    · simp only [Pi.add_apply, dif_pos hi]
    · simp only [Pi.add_apply, dif_neg hi, add_zero]
  map_smul' c v := by
    funext i
    by_cases hi : 4 ≤ (i : ℕ)
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos hi]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg hi, smul_zero,
        mul_zero]

def trimRowLinear : (Fin 7 → K) →ₗ[K] (Fin 3 → K) where
  toFun v i := v (row3to7 i)
  map_add' v w := by
    funext i
    rfl
  map_smul' c v := by
    funext i
    rfl

lemma trimRowLinear_embRowLinear (v : Fin 3 → K) :
    trimRowLinear (K := K) (embRowLinear (K := K) v) = v := by
  funext i
  change embRowLinear (K := K) v (row3to7 i) = v i
  have hi : 4 ≤ (row3to7 i : ℕ) := row3to7_ge4 i
  change (if h : 4 ≤ (row3to7 i : ℕ) then
    v ⟨(row3to7 i : ℕ) - 4, Nat.sub_lt_left_of_lt_add h (row3to7 i).isLt⟩ else 0) = v i
  rw [dif_pos hi]
  congr 1
  apply Fin.ext
  simp only [row3to7_val]
  exact Nat.add_sub_cancel_left 4 (i : ℕ)

lemma embRowLinear_injective : Function.Injective (embRowLinear (K := K)) := by
  intro v w h
  have h' := congrArg (trimRowLinear (K := K)) h
  rw [trimRowLinear_embRowLinear, trimRowLinear_embRowLinear] at h'
  exact h'

lemma embB_mulVec (Y : Mat33 K) (v : Fin 3 → K) :
    (embB Y).mulVec v = embRowLinear (K := K) (Y.mulVec v) := by
  funext i
  by_cases hi : 4 ≤ (i : ℕ)
  · have hL : (embB (K := K) Y).mulVec v i =
        ∑ x : Fin 3, Y ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ x * v x := by
      simp only [Matrix.mulVec, dotProduct, embB, dif_pos hi]
    have hR : embRowLinear (K := K) (Y.mulVec v) i =
        (Y.mulVec v) ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ := by
      change (if h : 4 ≤ (i : ℕ) then
        (Y.mulVec v) ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add h i.isLt⟩ else 0) = _
      rw [dif_pos hi]
    rw [hL, hR, Matrix.mulVec, dotProduct]
  · have hL : (embB (K := K) Y).mulVec v i = 0 := by
      simp only [Matrix.mulVec, dotProduct, embB, dif_neg hi, zero_mul,
        Finset.sum_const_zero]
    have hR : embRowLinear (K := K) (Y.mulVec v) i = 0 := by
      change (if h : 4 ≤ (i : ℕ) then
        (Y.mulVec v) ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add h i.isLt⟩ else 0) = 0
      rw [dif_neg hi]
    rw [hL, hR]

lemma embB_mulVecLin (Y : Mat33 K) :
    (embB Y).mulVecLin = (embRowLinear (K := K)).comp Y.mulVecLin := by
  apply LinearMap.ext
  intro v
  exact embB_mulVec Y v

lemma rank_embB_eq (Y : Mat33 K) : Matrix.rank (embB Y) = Matrix.rank Y := by
  have hlin := embB_mulVecLin (K := K) Y
  have hker : LinearMap.ker ((embRowLinear (K := K)).comp Y.mulVecLin) =
      LinearMap.ker Y.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro h
      apply embRowLinear_injective (K := K)
      rw [h, map_zero]
    · intro h
      rw [h, map_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker ((embB Y).mulVecLin)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Y.mulVecLin)
  rw [hlin, hker] at h1
  have hr : Module.finrank K (LinearMap.range (embB Y).mulVecLin) =
      Module.finrank K (LinearMap.range Y.mulVecLin) := by
    rw [hlin]
    linarith
  rw [← Matrix.finrank_range_mulVecLin (embB Y),
    ← Matrix.finrank_range_mulVecLin Y]
  exact hr

lemma embPLinear_injective : Function.Injective (embPLinear (K := K)) := by
  intro X Z h
  have h' := congrArg (K4PLinear (K := K)) h
  change K4P (K := K) (embP (K := K) X) = K4P (K := K) (embP (K := K) Z) at h'
  simpa only [K4P_embP] using h'

end AssemblyHelpers

lemma fin2_expansion (u : Fin 2 → K) :
    u = u 0 • (Pi.single (0 : Fin 2) (1 : K)) +
      u 1 • (Pi.single (1 : Fin 2) (1 : K)) := by
  funext j
  fin_cases j
  · change u 0 = u 0 * (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) 0 +
        u 1 * (Pi.single (1 : Fin 2) (1 : K) : Fin 2 → K) 0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (by norm_num : (0 : Fin 2) ≠ 1)]
    rw [mul_one, mul_zero, add_zero]
  · change u 1 = u 0 * (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) 1 +
        u 1 * (Pi.single (1 : Fin 2) (1 : K) : Fin 2 → K) 1
    rw [Pi.single_eq_of_ne (by norm_num : (1 : Fin 2) ≠ 0), Pi.single_eq_same]
    rw [mul_zero, mul_one, zero_add]

lemma lamOf_zero_apply (a : K) (u : Fin 2 → K) : lamOf a u 0 = a := rfl
lemma lamOf_one_apply (a : K) (u : Fin 2 → K) : lamOf a u 1 = u 0 := rfl
lemma lamOf_two_apply (a : K) (u : Fin 2 → K) : lamOf a u 2 = u 1 := rfl

lemma lamOf_zero_add (u v : Fin 2 → K) :
    lamOf (0 : K) (u + v) = lamOf (0 : K) u + lamOf (0 : K) v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change lamOf (0 : K) (u + v) 0 =
        (lamOf (0 : K) u + lamOf (0 : K) v) 0
    rw [Pi.add_apply, lamOf_zero_apply, lamOf_zero_apply, lamOf_zero_apply, add_zero]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change lamOf (0 : K) (u + v) 1 =
          (lamOf (0 : K) u + lamOf (0 : K) v) 1
      rw [Pi.add_apply, lamOf_one_apply, lamOf_one_apply, lamOf_one_apply, Pi.add_apply]
    · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
      change lamOf (0 : K) (u + v) 2 =
        (lamOf (0 : K) u + lamOf (0 : K) v) 2
      rw [Pi.add_apply, lamOf_two_apply, lamOf_two_apply, lamOf_two_apply, Pi.add_apply]

lemma lamOf_zero_smul (c : K) (u : Fin 2 → K) :
    lamOf (0 : K) (c • u) = c • lamOf (0 : K) u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change lamOf (0 : K) (c • u) 0 = (c • lamOf (0 : K) u) 0
    rw [Pi.smul_apply, lamOf_zero_apply, lamOf_zero_apply, smul_eq_mul, mul_zero]
  · refine Fin.cases ?_ (fun k => ?_) j
    · change lamOf (0 : K) (c • u) 1 = (c • lamOf (0 : K) u) 1
      rw [Pi.smul_apply, lamOf_one_apply, lamOf_one_apply, Pi.smul_apply, smul_eq_mul]
    · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
      change lamOf (0 : K) (c • u) 2 = (c • lamOf (0 : K) u) 2
      rw [Pi.smul_apply, lamOf_two_apply, lamOf_two_apply, Pi.smul_apply, smul_eq_mul]

lemma lamOf_add_e0v (a : K) (u : Fin 2 → K) :
    lamOf a u = a • e0v (K := K) + lamOf (0 : K) u := by
  funext i
  fin_cases i
  · change a = a * 1 + 0
    rw [mul_one, add_zero]
  · change u 0 = a * 0 + u 0
    rw [mul_zero, zero_add]
  · change u 1 = a * 0 + u 1
    rw [mul_zero, zero_add]

lemma dprod_fin2 (u a : Fin 2 → K) :
    dprod u a = u 0 * a 0 + u 1 * a 1 := by
  rw [dprod, Fin.sum_univ_two]

lemma beta_eval_expansion (β : (Fin 2 → K) →ₗ[K] Bdual K) (Y : sl3 (K := K))
    (u : Fin 2 → K) :
    β u Y = u 0 * β (Pi.single (0 : Fin 2) (1 : K)) Y +
      u 1 * β (Pi.single (1 : Fin 2) (1 : K)) Y := by
  have hu := fin2_expansion u
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul]

theorem statement_thm_a4_s0_of_card
    (hcard : ∃ c : K, c ≠ 0 ∧ c ≠ 1) :
    Statement_thm_a4_s0 (K := K) := by
  classical
  intro T hTcont hcodim
  by_contra hno
  have havoid : ∀ A ∈ T, 3 ≤ Matrix.rank A := by
    intro A hA
    have hnot : ¬ Matrix.rank A ≤ 2 := fun hle => hno ⟨A, hA, hle⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
  have hTne : (T : Set (Mat73 K)).Nonempty := by
    by_contra hne
    have hbot : T = ⊥ := by
      by_contra hb
      exact hne ((AffineSubspace.nonempty_iff_ne_bot T).mpr hb)
    unfold AffCodim at hcodim
    rw [hbot, AffineSubspace.direction_bot, finrank_bot, Nat.sub_zero] at hcodim
    rw [finrank_paperK4 (K := K)] at hcodim
    norm_num at hcodim
  obtain ⟨p0, hp0T⟩ := hTne
  let A0 : paperK4 (K := K) := ⟨p0, hTcont p0 hp0T⟩
  have hDle : T.direction ≤ paperK4 (K := K) := by
    intro d hd
    have hsum : d +ᵥ p0 ∈ T := AffineSubspace.vadd_mem_of_mem_direction hd hp0T
    rw [vadd_eq_add] at hsum
    have hdpK : d + p0 ∈ paperK4 (K := K) := hTcont (d + p0) hsum
    have hdK : (d + p0) - p0 ∈ paperK4 (K := K) :=
      Submodule.sub_mem (paperK4 (K := K)) hdpK (hTcont p0 hp0T)
    have hdp : (d + p0) - p0 = d := by abel
    rwa [hdp] at hdK
  let D0 : Submodule K (paperK4 (K := K)) :=
    T.direction.comap (paperK4 (K := K)).subtype
  have hD0fin : Module.finrank K D0 = Module.finrank K T.direction := by
    let e : D0 ≃ₗ[K] T.direction := {
      toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun y => ⟨⟨y.1, hDle y.2⟩, y.2⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
    exact e.finrank_eq
  have hdir_dim : Module.finrank K T.direction = 13 := by
    unfold AffCodim at hcodim
    rw [finrank_paperK4 (K := K)] at hcodim
    have hle : Module.finrank K T.direction ≤ 16 := by
      have hmono : Module.finrank K T.direction ≤
          Module.finrank K (paperK4 (K := K)) := Submodule.finrank_mono hDle
      rwa [finrank_paperK4 (K := K)] at hmono
    have h' : 16 = 3 + Module.finrank K T.direction := (Nat.sub_eq_iff_eq_add hle).mp hcodim
    have h13 : (16 : ℕ) = 3 + 13 := rfl
    exact Nat.add_left_cancel (h'.symm.trans h13)
  let W : Submodule K (Module.Dual K (paperK4 (K := K))) := D0.dualAnnihilator
  have hWfin : Module.finrank K W = 3 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := K)
      (V := paperK4 (K := K)) D0
    change Module.finrank K D0 + Module.finrank K D0.dualAnnihilator =
      Module.finrank K (paperK4 (K := K)) at h
    rw [hD0fin, hdir_dim, finrank_paperK4 (K := K)] at h
    change Module.finrank K D0.dualAnnihilator = 3
    have h16 : (16 : ℕ) = 13 + 3 := rfl
    exact Nat.add_left_cancel (h.trans h16.symm)
  have hmemT : ∀ A : paperK4 (K := K), A.1 ∈ T ↔ A - A0 ∈ D0 := by
    intro A
    constructor
    · intro hAT
      have hdir : A.1 - p0 ∈ T.direction := by
        have h := (AffineSubspace.vsub_right_mem_direction_iff_mem hp0T A.1).mpr hAT
        rwa [vsub_eq_sub] at h
      change A.1 - p0 ∈ T.direction
      exact hdir
    · intro hAD
      have hdir : A.1 - p0 ∈ T.direction := hAD
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp0T A.1, vsub_eq_sub]
      exact hdir
  have hmemD0 : ∀ A : paperK4 (K := K), A ∈ D0 ↔ ∀ w ∈ W, w A = 0 := by
    intro A
    have hdc : W.dualCoannihilator = D0 := by
      change D0.dualAnnihilator.dualCoannihilator = D0
      exact Subspace.dualAnnihilator_dualCoannihilator_eq (K := K)
        (V := paperK4 (K := K)) (W := D0)
    constructor
    · intro hA w hw
      have hmem : A ∈ W.dualCoannihilator := by rwa [hdc]
      exact (Submodule.mem_dualCoannihilator A).mp hmem w hw
    · intro h
      have hmem : A ∈ W.dualCoannihilator := by
        rw [Submodule.mem_dualCoannihilator]
        intro w hw
        exact h w hw
      rwa [hdc] at hmem
  have separator : ∀ (U : Submodule K (paperK4 (K := K))),
      (∀ A ∈ U, A.1 ∉ T) →
      ∃ w ∈ W, w A0 ≠ 0 ∧ ∀ u ∈ U, w u = 0 := by
    intro U hU
    let U' : Submodule K (Mat73 K) := U.map (paperK4 (K := K)).subtype
    have hU' : ∀ A ∈ U', A ∉ T := by
      intro A hA
      rcases Submodule.mem_map.mp hA with ⟨u, hu, rfl⟩
      exact hU u hu
    obtain ⟨φ, hφann, hφne, hφA0, hφU⟩ :=
      exists_dual_separator (K := K) T p0 hp0T U' hU'
    let w : Module.Dual K (paperK4 (K := K)) :=
      φ.comp (paperK4 (K := K)).subtype
    refine ⟨w, ?_, ?_, ?_⟩
    · change w ∈ D0.dualAnnihilator
      rw [Submodule.mem_dualAnnihilator]
      intro d hd
      change φ d.1 = 0
      exact (Submodule.mem_dualAnnihilator φ).mp hφann d.1 hd
    · change φ p0 ≠ 0
      exact hφA0
    · intro u hu
      change φ u.1 = 0
      exact hφU u.1 (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
  let WM : Submodule K (Mat42 K × Bdual K) :=
    W.map (dualK4Equiv (K := K)).toLinearMap
  have hWMfin : Module.finrank K WM = 3 := by
    have h := (dualK4Equiv (K := K)).finrank_map_eq W
    change Module.finrank K WM = Module.finrank K W at h
    rw [h, hWfin]
  let cbar : Mat42 K × Bdual K →ₗ[K] K :=
    { toFun := fun z => (dualK4Equiv (K := K)).symm z A0
      map_add' := by
        intro z z'
        change (dualK4Equiv (K := K)).symm (z + z') A0 =
          (dualK4Equiv (K := K)).symm z A0 +
            (dualK4Equiv (K := K)).symm z' A0
        rw [map_add]
        rfl
      map_smul' := by
        intro c z
        change (dualK4Equiv (K := K)).symm (c • z) A0 =
          c • ((dualK4Equiv (K := K)).symm z A0)
        rw [map_smul]
        rfl }
  have cbar_apply : ∀ w : Module.Dual K (paperK4 (K := K)),
      cbar (dualK4Equiv (K := K) w) = w A0 := by
    intro w
    change (dualK4Equiv (K := K)).symm (dualK4Equiv (K := K) w) A0 = w A0
    rw [LinearEquiv.symm_apply_apply]
  have cbar_prod : ∀ z : Mat42 K × Bdual K,
      cbar z = dualK4ToProd (K := K) z A0 := by
    intro z
    rfl
  have sepKlam : ∀ lam : Fin 3 → K, lam ≠ 0 →
      ∃ z : Mat42 K × Bdual K, z ∈ WM ∧
        z.1 ∈ PLine2 (K := K) (uOf lam) ∧
        z.2 ∈ Rlam (K := K) lam ∧ cbar z ≠ 0 := by
    intro lam hlam
    have hdis : ∀ A ∈ Klam (K := K) lam, A.1 ∉ T := by
      intro A hA hAT
      have hr := rank_le_two_of_mem_Klam (K := K) hlam hA
      have h3 := havoid A.1 hAT
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans h3 hr)
    obtain ⟨w, hwW, hwval, hwann⟩ := separator (Klam (K := K) lam) hdis
    let z : Mat42 K × Bdual K := dualK4Equiv (K := K) w
    have hzWM : z ∈ WM := Submodule.mem_map.mpr ⟨w, hwW, rfl⟩
    have hzann : dualK4ToProd (K := K) z ∈
        (Klam (K := K) lam).dualAnnihilator := by
      have hwann' : w ∈ (Klam (K := K) lam).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro u hu
        exact hwann u hu
      have hwz : dualK4ToProd (K := K) z = w := by
        change (dualK4Equiv (K := K)).symm (dualK4Equiv (K := K) w) = w
        exact LinearEquiv.symm_apply_apply (dualK4Equiv (K := K)) w
      rwa [hwz]
    have hzprod :=
      (dualK4ToProd_mem_Klam_dualAnnihilator_iff (K := K) hlam z.1 z.2).mp hzann
    refine ⟨z, hzWM, ?_, ?_, ?_⟩
    · rw [Porth_eq_PLine2 (K := K) (uOf lam)] at hzprod
      exact hzprod.1
    · exact hzprod.2
    · rw [show cbar z = w A0 from cbar_apply w]
      exact hwval
  obtain ⟨z0, hz0WM, hz0P, hz0R, hz0c⟩ := sepKlam e0v e0v_ne_zero
  have hz0P' : z0.1 = 0 := by
    have hu0 : uOf (K := K) e0v = 0 := uOf_e0v
    rw [hu0] at hz0P
    rw [PLine2_zero (K := K)] at hz0P
    simpa only [Submodule.mem_bot] using hz0P
  let pB : Bdual K := z0.2
  have hz0eq : z0 = (0, pB) := by
    apply Prod.ext
    · exact hz0P'
    · rfl
  have hpB_ne : pB ≠ 0 := by
    intro hp0
    apply hz0c
    rw [hz0eq, hp0]
    exact cbar.map_zero
  have hpB_Rlam : pB ∈ Rlam (K := K) e0v := hz0R
  rw [show Rlam (K := K) e0v =
      LinearMap.range (funSl3Lin (K := K) ∘ₗ outer3Left (K := K) e0v) from rfl] at hpB_Rlam
  rw [LinearMap.mem_range] at hpB_Rlam
  rcases hpB_Rlam with ⟨ell, hell_eq⟩
  have hp_eq : pB = funSl3 (K := K) (outer3 ell e0v) := by
    rw [← hell_eq]
    rfl
  have hell_ne : ell ≠ 0 := by
    intro h0
    apply hpB_ne
    rw [hp_eq, h0]
    have houter0 : outer3 (0 : Fin 3 → K) e0v = 0 := by
      ext i j
      simp only [outer3, Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul,
        Matrix.zero_apply]
    rw [houter0, funSl3_zero]
  let c0 : K := cbar z0
  have hc0 : c0 ≠ 0 := hz0c
  let Pp : Submodule K (Bdual K) := Submodule.span K ({pB} : Set (Bdual K))
  let BdualProd : Submodule K (Mat42 K × Bdual K) :=
    Submodule.prod (⊥ : Submodule K (Mat42 K)) (⊤ : Submodule K (Bdual K))
  let WB : Submodule K (Mat42 K × Bdual K) := WM ⊓ BdualProd
  set m : ℕ := Module.finrank K WB with hm_def
  have hz0WB : z0 ∈ WB := by
    refine Submodule.mem_inf.mpr ⟨hz0WM, ?_⟩
    rw [hz0eq]
    refine Submodule.mem_prod.mpr ⟨?_, Submodule.mem_top⟩
    rw [Submodule.mem_bot]
  have hWB_ne_bot : WB ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨(0, pB), ?_, ?_⟩
    · rw [← hz0eq]
      exact hz0WB
    · intro h0
      apply hpB_ne
      have := congrArg Prod.snd h0
      simpa using this
  have hm1 : 1 ≤ m := by
    rw [hm_def]
    rw [Submodule.one_le_finrank_iff]
    exact hWB_ne_bot
  have hm3 : m ≤ 3 := by
    rw [hm_def]
    have hle : Module.finrank K WB ≤ Module.finrank K WM :=
      Submodule.finrank_mono inf_le_left
    rwa [hWMfin] at hle
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by
    rcases Nat.eq_or_lt_of_le hm1 with h1 | h1
    · exact Or.inl h1.symm
    · have h2 : 2 ≤ m := Nat.succ_le_of_lt h1
      rcases Nat.eq_or_lt_of_le h2 with h2eq | h2lt
      · exact Or.inr (Or.inl h2eq.symm)
      · have h3 : 3 ≤ m := Nat.succ_le_of_lt h2lt
        exact Or.inr (Or.inr (le_antisymm hm3 h3))
  rcases hm_cases with hm1eq | hm2eq | hm3eq
  · -- Case m = 1
    have hWBdim : Module.finrank K WB = 1 := by rw [← hm_def, hm1eq]
    have hz0_ne : z0 ≠ 0 := by
      intro h0
      apply hz0c
      rw [h0]
      exact cbar.map_zero
    have hWB_span_z0 : WB = Submodule.span K ({z0} : Set (Mat42 K × Bdual K)) := by
      have hle : Submodule.span K ({z0} : Set (Mat42 K × Bdual K)) ≤ WB := by
        apply Submodule.span_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hz0WB
      have hspan_fin : Module.finrank K
          (Submodule.span K ({z0} : Set (Mat42 K × Bdual K))) = 1 := by
        rw [finrank_span_singleton hz0_ne]
      have hfin : Module.finrank K (Submodule.span K ({z0} : Set (Mat42 K × Bdual K))) =
          Module.finrank K WB := by
        rw [hspan_fin, hWBdim]
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
    have hpB_not_Rlam : ∀ lam : Fin 3 → K, lam ≠ 0 → uOf lam ≠ 0 →
        pB ∉ Rlam (K := K) lam := by
      intro lam hlam hu
      rw [hp_eq]
      exact funSl3_e0_notMem_Rlam (K := K) hell_ne hu
    let prP : Mat42 K × Bdual K →ₗ[K] Mat42 K :=
      LinearMap.fst K (Mat42 K) (Bdual K)
    let fP : WM →ₗ[K] Mat42 K := prP.comp WM.subtype
    let U : Submodule K (Mat42 K) := LinearMap.range fP
    let fWMU : WM →ₗ[K] U :=
      { toFun := fun z => ⟨z.1.1, LinearMap.mem_range.mpr ⟨z, rfl⟩⟩
        map_add' := by intro a b; apply Subtype.ext; rfl
        map_smul' := by intro c a; apply Subtype.ext; rfl }
    let ekerP : LinearMap.ker fP ≃ₗ[K] WB :=
      { toFun := fun x =>
          ⟨x.1.1, by
            rw [Submodule.mem_inf]
            refine ⟨x.1.2, ?_⟩
            rw [Submodule.mem_prod]
            refine ⟨?_, Submodule.mem_top⟩
            rw [Submodule.mem_bot]
            have hx := LinearMap.mem_ker.mp x.2
            change (x.1.1).1 = 0 at hx
            exact hx⟩
        invFun := fun z =>
          ⟨⟨z.1, (Submodule.mem_inf.mp z.2).1⟩, by
            rw [LinearMap.mem_ker]
            change z.1.1 = 0
            have hb := (Submodule.mem_inf.mp z.2).2
            have h0 := (Submodule.mem_prod.mp hb).1
            rw [Submodule.mem_bot] at h0
            exact h0⟩
        map_add' := by intro a b; apply Subtype.ext; rfl
        map_smul' := by intro c a; apply Subtype.ext; rfl
        left_inv := by intro x; apply Subtype.ext; rfl
        right_inv := by intro z; apply Subtype.ext; rfl }
    have hkerP_fin : Module.finrank K (LinearMap.ker fP) = 1 := by
      have h := ekerP.finrank_eq
      rw [hWBdim] at h
      exact h
    haveI : Module.Finite K ↥WM :=
      FiniteDimensional.finiteDimensional_submodule (K := K)
        (V := Mat42 K × Bdual K) WM
    have hUdim : Module.finrank K U = 2 := by
      haveI hFreeWM : Module.Free K WM :=
        Module.Free.of_basis (Module.Basis.ofVectorSpace K WM)
      let bWM := Module.finBasisOfFinrankEq K WM hWMfin
      let eWM : WM ≃ₗ[K] (Fin 3 → K) := bWM.equivFun
      let g : (Fin 3 → K) →ₗ[K] Mat42 K := fP.comp eWM.symm.toLinearMap
      have hrange : LinearMap.range g = U := by
        ext M
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨eWM.symm v, rfl⟩
        · rintro ⟨w, rfl⟩
          refine ⟨eWM w, ?_⟩
          change fP (eWM.symm (eWM w)) = fP w
          rw [eWM.symm_apply_apply]
      have hker : Module.finrank K (LinearMap.ker g) = 1 := by
        let ek : LinearMap.ker g ≃ₗ[K] LinearMap.ker fP :=
          { toFun := fun v =>
              ⟨eWM.symm v.1, by
                rw [LinearMap.mem_ker]
                exact LinearMap.mem_ker.mp v.2⟩
            invFun := fun w =>
              ⟨eWM w.1, by
                rw [LinearMap.mem_ker]
                have hw : fP w.1 = 0 := LinearMap.mem_ker.mp w.2
                change fP (eWM.symm (eWM w.1)) = 0
                rw [eWM.symm_apply_apply]
                exact hw⟩
            map_add' := by intro a b; apply Subtype.ext; exact eWM.symm.map_add a.1 b.1
            map_smul' := by intro c a; apply Subtype.ext; exact eWM.symm.map_smul c a.1
            left_inv := by intro a; apply Subtype.ext; exact eWM.apply_symm_apply a.1
            right_inv := by intro w; apply Subtype.ext; exact eWM.symm_apply_apply w.1 }
        have hk := ek.finrank_eq
        exact hk.trans hkerP_fin
      have hrn := LinearMap.finrank_range_add_finrank_ker g
      have hdom : Module.finrank K (Fin 3 → K) = 3 :=
        Module.finrank_fin_fun (R := K) (n := 3)
      have hrange_fin : Module.finrank K (LinearMap.range g) =
          Module.finrank K U :=
        (LinearEquiv.ofEq _ _ hrange).finrank_eq
      have hsum : Module.finrank K U + 1 = 3 := by
        rw [← hrange_fin, ← hker]
        exact hrn.trans hdom
      have h3 : (3 : ℕ) = 2 + 1 := rfl
      exact Nat.add_right_cancel (hsum.trans h3)
    have hhit : ∀ u : Fin 2 → K, u ≠ 0 → U ⊓ PLine2 (K := K) u ≠ ⊥ := by
      intro u hu
      let lam : Fin 3 → K := lamOf (0 : K) u
      have hlam_ne : lam ≠ 0 := by
        intro h0
        rw [lamOf_eq_zero_iff] at h0
        exact hu h0.2
      have huOf : uOf (K := K) lam = u := uOf_lamOf (K := K) 0 u
      have hu_ne' : uOf (K := K) lam ≠ 0 := by rwa [huOf]
      obtain ⟨z, hzWM, hzP, hzR, hzc⟩ := sepKlam lam hlam_ne
      have hz_ne : z ≠ 0 := by
        intro h0
        apply hzc
        rw [h0]
        exact cbar.map_zero
      have hzP' : z.1 ∈ PLine2 (K := K) u := by rwa [huOf] at hzP
      have hz1_ne : z.1 ≠ 0 := by
        intro hz1zero
        have hzWB : z ∈ WB := by
          apply Submodule.mem_inf.mpr
          refine ⟨hzWM, ?_⟩
          refine Submodule.mem_prod.mpr ⟨?_, Submodule.mem_top⟩
          rw [Submodule.mem_bot]
          exact hz1zero
        rw [hWB_span_z0, Submodule.mem_span_singleton] at hzWB
        rcases hzWB with ⟨cc, hcc⟩
        have hz2c : z.2 = cc • pB := by
          have h2 := congrArg Prod.snd hcc
          rw [← h2]
          rw [hz0eq]
          rfl
        by_cases hcc0 : cc = 0
        · rw [hcc0, zero_smul] at hcc
          exact hz_ne hcc.symm
        · have hpBmem : pB ∈ Rlam (K := K) lam := by
            have hpbeq : pB = cc⁻¹ • z.2 := by
              rw [hz2c, smul_smul, inv_mul_cancel₀ hcc0, one_smul]
            rw [hpbeq]
            exact (Rlam (K := K) lam).smul_mem cc⁻¹ hzR
          exact hpB_not_Rlam lam hlam_ne hu_ne' hpBmem
      have hz1U : z.1 ∈ U := LinearMap.mem_range.mpr ⟨⟨z, hzWM⟩, rfl⟩
      rw [Submodule.ne_bot_iff]
      exact ⟨z.1, Submodule.mem_inf.mpr ⟨hz1U, hzP'⟩, hz1_ne⟩
    obtain ⟨a0, ha0, hUeq⟩ := paper_lem_rank_one_two_space (K := K) U hUdim hhit
    let Bfun : (Fin 2 → K) →ₗ[K] Mat42 K := vecMulVecLeft (K := K) a0
    have hBfun_range : LinearMap.range Bfun = U := by
      rw [hUeq]
      rfl
    have hBfun_inj : Function.Injective Bfun := by
      intro u v h
      have h0 : Bfun (u - v) = 0 := by rw [map_sub, h, sub_self]
      have huv : u - v = 0 := by
        funext j
        obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
        have hentry := congrFun (congrFun h0 i) j
        have hmul : a0 i * (u - v) j = 0 := by
          simpa only [Bfun, vecMulVecLeft, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.vecMulVec_apply, Matrix.zero_apply] using hentry
        exact (mul_eq_zero.mp hmul).resolve_left hi
      exact sub_eq_zero.mp huv
    let eU : (Fin 2 → K) →ₗ[K] U :=
      Bfun.codRestrict U (fun u => by
        rw [← hBfun_range]
        exact LinearMap.mem_range_self Bfun u)
    have hfWMU_surj : Function.Surjective fWMU := by
      intro u
      rcases u.2 with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      change fP z = u.1
      exact hz
    let e0u : Fin 2 → K := Pi.single 0 1
    let e1u : Fin 2 → K := Pi.single 1 1
    obtain ⟨s0, hs0⟩ := hfWMU_surj (eU e0u)
    obtain ⟨s1, hs1⟩ := hfWMU_surj (eU e1u)
    let σ : (Fin 2 → K) →ₗ[K] WM :=
      { toFun := fun u => u 0 • s0 + u 1 • s1
        map_add' := by
          intro u v
          apply Subtype.ext
          apply Prod.ext
          · change (u 0 + v 0) • (s0 : Mat42 K × Bdual K).1 +
                (u 1 + v 1) • (s1 : Mat42 K × Bdual K).1 =
                (u 0 • (s0 : Mat42 K × Bdual K).1 +
                  u 1 • (s1 : Mat42 K × Bdual K).1) +
                (v 0 • (s0 : Mat42 K × Bdual K).1 +
                  v 1 • (s1 : Mat42 K × Bdual K).1)
            rw [add_smul, add_smul]
            abel
          · change (u 0 + v 0) • (s0 : Mat42 K × Bdual K).2 +
                (u 1 + v 1) • (s1 : Mat42 K × Bdual K).2 =
                (u 0 • (s0 : Mat42 K × Bdual K).2 +
                  u 1 • (s1 : Mat42 K × Bdual K).2) +
                (v 0 • (s0 : Mat42 K × Bdual K).2 +
                  v 1 • (s1 : Mat42 K × Bdual K).2)
            rw [add_smul, add_smul]
            abel
        map_smul' := by
          intro c u
          apply Subtype.ext
          apply Prod.ext
          · change (c * u 0) • (s0 : Mat42 K × Bdual K).1 +
                (c * u 1) • (s1 : Mat42 K × Bdual K).1 =
                c • (u 0 • (s0 : Mat42 K × Bdual K).1 +
                  u 1 • (s1 : Mat42 K × Bdual K).1)
            rw [smul_add, smul_smul, smul_smul]
          · change (c * u 0) • (s0 : Mat42 K × Bdual K).2 +
                (c * u 1) • (s1 : Mat42 K × Bdual K).2 =
                c • (u 0 • (s0 : Mat42 K × Bdual K).2 +
                  u 1 • (s1 : Mat42 K × Bdual K).2)
            rw [smul_add, smul_smul, smul_smul] }
    have hs0_val : (s0 : Mat42 K × Bdual K).1 = Bfun e0u := by
      have h := congrArg (fun x : U => x.1) hs0
      exact h
    have hs1_val : (s1 : Mat42 K × Bdual K).1 = Bfun e1u := by
      have h := congrArg (fun x : U => x.1) hs1
      exact h
    have hBfun_eq : ∀ u : Fin 2 → K,
        Bfun u = u 0 • Bfun e0u + u 1 • Bfun e1u := by
      intro u
      have hu : u = u 0 • e0u + u 1 • e1u := by
        change u = u 0 • (Pi.single (0 : Fin 2) (1 : K)) +
          u 1 • (Pi.single (1 : Fin 2) (1 : K))
        exact fin2_expansion u
      calc Bfun u = Bfun (u 0 • e0u + u 1 • e1u) := by rw [← hu]
        _ = Bfun (u 0 • e0u) + Bfun (u 1 • e1u) := by rw [map_add]
        _ = u 0 • Bfun e0u + u 1 • Bfun e1u := by rw [map_smul, map_smul]
    have hσP : ∀ u : Fin 2 → K, (σ u : Mat42 K × Bdual K).1 = Bfun u := by
      intro u
      have h1 : (σ u : Mat42 K × Bdual K).1 =
          u 0 • Bfun e0u + u 1 • Bfun e1u := by
        change ((u 0 • s0 + u 1 • s1 : WM) : Mat42 K × Bdual K).1 = _
        simp only [Submodule.coe_add, Submodule.coe_smul, Prod.fst_add, Prod.smul_fst,
          hs0_val, hs1_val]
      rw [h1, ← hBfun_eq u]
    let βfun : (Fin 2 → K) →ₗ[K] Bdual K :=
      (LinearMap.snd K (Mat42 K) (Bdual K)).comp (WM.subtype.comp σ)
    have hβfun_apply : ∀ (u : Fin 2 → K),
        βfun u = (σ u : Mat42 K × Bdual K).2 := by
      intro u
      rfl
    let γ : (Fin 2 → K) →ₗ[K] K := cbar.comp (WM.subtype.comp σ)
    obtain ⟨cvec, hcvec⟩ := dprod_eq_functional_rep (K := K) γ
    let hlin : sl3 (K := K) →ₗ[K] (Fin 2 → K) :=
      LinearMap.pi (fun j => βfun (Pi.single j (1 : K)))
    have hβ_h : ∀ (u : Fin 2 → K) (Y : sl3 (K := K)),
        βfun u Y = dprod u (hlin Y) := by
      intro u Y
      rw [beta_eval_expansion βfun Y u, dprod_fin2]
      change u 0 * βfun (Pi.single (0 : Fin 2) (1 : K)) Y +
          u 1 * βfun (Pi.single (1 : Fin 2) (1 : K)) Y =
        u 0 * βfun (Pi.single (0 : Fin 2) (1 : K)) Y +
          u 1 * βfun (Pi.single (1 : Fin 2) (1 : K)) Y
      rfl
    have hlam_add : ∀ (a : K) (u : Fin 2 → K),
        lamOf a u = a • e0v + lamOf (0 : K) u :=
      fun a u => lamOf_add_e0v a u
    have hσ_inj : Function.Injective σ := by
      intro u v h
      apply hBfun_inj
      rw [← hσP u, ← hσP v, h]
    let Srange : Submodule K (Mat42 K × Bdual K) :=
      LinearMap.range (WM.subtype.comp σ)
    have hSrange_fin : Module.finrank K Srange = 2 := by
      have hinj : Function.Injective (WM.subtype.comp σ) := by
        intro u v h
        apply hσ_inj
        apply Subtype.ext
        exact h
      rw [LinearMap.finrank_range_of_inj hinj]
      exact Module.finrank_fin_fun (R := K) (n := 2)
    have hdisjS : WB ⊓ Srange = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hzWB, hzS⟩
      rcases hzS with ⟨u, hu⟩
      have hzP0 : z.1 = 0 := by
        have hb := (Submodule.mem_inf.mp hzWB).2
        have h0 := (Submodule.mem_prod.mp hb).1
        simpa only [Submodule.mem_bot] using h0
      have hBu : Bfun u = 0 := by
        calc Bfun u = (σ u : Mat42 K × Bdual K).1 := (hσP u).symm
          _ = z.1 := by
            rw [← hu]
            rfl
          _ = 0 := hzP0
      have hu0 : u = 0 := hBfun_inj (by rw [hBu, Bfun.map_zero])
      rw [← hu, hu0]
      exact (WM.subtype.comp σ).map_zero
    have hWM_eq_supS : WM = WB ⊔ Srange := by
      have hsup_le : WB ⊔ Srange ≤ WM := by
        apply sup_le inf_le_left
        rintro z ⟨u, rfl⟩
        exact (σ u).2
      have hfin : Module.finrank K ↥(WB ⊔ Srange) = Module.finrank K WM := by
        have hform := Submodule.finrank_sup_add_finrank_inf_eq WB Srange
        rw [hdisjS, finrank_bot, add_zero, hWBdim, hSrange_fin] at hform
        rw [hWMfin]
        exact hform.trans (by norm_num)
      exact (Submodule.eq_of_le_of_finrank_eq hsup_le hfin).symm
    have hmemT_of_eqs : ∀ A : paperK4 (K := K),
        pB (⟨K4B A.1, (mem_sl3_iff _).mpr (K4_trace_B A.2)⟩ : sl3 (K := K)) = c0 →
        (∀ u : Fin 2 → K,
          mPair (Bfun u) (K4P A.1) +
            βfun u ⟨K4B A.1, (mem_sl3_iff _).mpr (K4_trace_B A.2)⟩ = γ u) →
        A.1 ∈ T := by
      intro A hpA hAll
      rw [hmemT]
      rw [hmemD0 (A - A0)]
      intro w hwW
      let z : Mat42 K × Bdual K := dualK4Equiv (K := K) w
      have hzWM : z ∈ WM := Submodule.mem_map.mpr ⟨w, hwW, rfl⟩
      have hEqA0_z0 : dualK4ToProd (K := K) z0 A =
          dualK4ToProd (K := K) z0 A0 := by
        have hA0p : dualK4ToProd (K := K) z0 A0 =
            pB ⟨K4B A0.1, (mem_sl3_iff _).mpr (K4_trace_B A0.2)⟩ := by
          rw [hz0eq, dualK4ToProd_apply, mPair_zero_left, zero_add]
        have hc0eq : c0 = dualK4ToProd (K := K) z0 A0 := by
          change cbar z0 = dualK4ToProd (K := K) z0 A0
          rw [cbar_prod]
        calc dualK4ToProd (K := K) z0 A
            = pB ⟨K4B A.1, (mem_sl3_iff _).mpr (K4_trace_B A.2)⟩ := by
              rw [hz0eq, dualK4ToProd_apply, mPair_zero_left, zero_add]
          _ = c0 := hpA
          _ = dualK4ToProd (K := K) z0 A0 := hc0eq
      have hEq_σ : ∀ u : Fin 2 → K,
          dualK4ToProd (K := K) ((σ u : WM).1) A =
            dualK4ToProd (K := K) ((σ u : WM).1) A0 := by
        intro u
        have hγA0 : mPair (Bfun u) (K4P A0.1) +
            βfun u ⟨K4B A0.1, (mem_sl3_iff _).mpr (K4_trace_B A0.2)⟩ = γ u := by
          have h := cbar_prod ((σ u : WM).1)
          change γ u = dualK4ToProd (K := K) ((σ u : WM).1) A0 at h
          rw [dualK4ToProd_apply, hσP u] at h
          rw [hβfun_apply u]
          rw [← h]
        rw [dualK4ToProd_apply, dualK4ToProd_apply, hσP u, ← hβfun_apply u]
        rw [hAll u]
        exact hγA0.symm
      have hWM_supS : WM = Submodule.span K ({z0} : Set (Mat42 K × Bdual K)) ⊔ Srange := by
        rw [hWM_eq_supS, hWB_span_z0]
      rw [hWM_supS] at hzWM
      rcases Submodule.mem_sup.mp hzWM with ⟨z1, hz1, z2, hz2, hsum⟩
      rw [Submodule.mem_span_singleton] at hz1
      rcases hz1 with ⟨cc, hcc⟩
      rcases hz2 with ⟨u, hu⟩
      have hz1val : dualK4ToProd (K := K) z1 A =
          dualK4ToProd (K := K) z1 A0 := by
        have hsm : dualK4ToProd (K := K) (cc • z0) =
            cc • dualK4ToProd (K := K) z0 :=
          map_smul (dualK4ToProd (K := K)) cc z0
        rw [← hcc, hsm, LinearMap.smul_apply, LinearMap.smul_apply, hEqA0_z0]
      have hz2val : dualK4ToProd (K := K) z2 A =
          dualK4ToProd (K := K) z2 A0 := by
        rw [← hu]
        exact hEq_σ u
      have hz_eq : dualK4ToProd (K := K) z A =
          dualK4ToProd (K := K) z A0 := by
        rw [← hsum, map_add]
        change dualK4ToProd (K := K) z1 A + dualK4ToProd (K := K) z2 A =
          dualK4ToProd (K := K) z1 A0 + dualK4ToProd (K := K) z2 A0
        rw [hz1val, hz2val]
      have hzw : w = dualK4ToProd (K := K) z := by
        change w = (dualK4Equiv (K := K)).symm (dualK4Equiv (K := K) w)
        exact (LinearEquiv.symm_apply_apply (dualK4Equiv (K := K)) w).symm
      change w (A - A0) = 0
      rw [map_sub, hzw]
      change dualK4ToProd (K := K) z A - dualK4ToProd (K := K) z A0 = 0
      rw [hz_eq, sub_self]
    have exists_Alam : ∀ lam : Fin 3 → K, lam ≠ 0 → uOf lam ≠ 0 →
        ∃ Y : sl3 (K := K), Y ∈ Bsub (K := K) lam ∧ pB Y = c0 := by
      intro lam hlam hu
      have hnot : pB ∉ (Bsub (K := K) lam).dualAnnihilator := by
        rw [← Rlam_eq_dualAnnihilator (K := K) hlam]
        exact hpB_not_Rlam lam hlam hu
      have hex : ∃ Y ∈ Bsub (K := K) lam, pB Y ≠ 0 := by
        by_contra h
        push_neg at h
        apply hnot
        rw [Submodule.mem_dualAnnihilator]
        intro Y hY
        exact h Y hY
      rcases hex with ⟨Y, hYB, hYp⟩
      let cc : K := c0 / pB Y
      refine ⟨cc • Y, ?_, ?_⟩
      · exact (Bsub (K := K) lam).smul_mem cc hYB
      · change pB (cc • Y) = c0
        rw [map_smul, smul_eq_mul]
        dsimp only [cc]
        exact div_mul_cancel₀ c0 hYp
    obtain ⟨bvec, hbvec⟩ := exists_dprod_ne_zero_of_ne_zero (K := K) ha0
    let cvecA : Fin 4 → K := (dprod a0 bvec)⁻¹ • bvec
    have hcvecA : dprod a0 cvecA = 1 := by
      dsimp only [cvecA]
      rw [dprod_smul_right, inv_mul_cancel₀ hbvec]
    have contra_Y : ∀ (u : Fin 2 → K), u ≠ 0 →
        ∀ (lam : Fin 3 → K), uOf lam = u →
        ∀ (Y : sl3 (K := K)), Y ∈ Bsub (K := K) lam → pB Y = c0 →
        βfun u Y = γ u → False := by
      intro u hu lam huOf Y hYB hpY hβY
      have hlam_ne : lam ≠ 0 := by
        intro h0
        apply hu
        rw [← huOf, h0]
        rfl
      let v : Fin 2 → K := cvec - hlin Y
      have hscalar : dprod v u = 0 := by
        rw [dprod_comm]
        change dprod u (cvec - hlin Y) = 0
        rw [dprod_sub_right, dprod_comm, hcvec]
        have h2 : dprod u (hlin Y) = γ u := by
          rw [← hβ_h u Y, hβY]
        rw [h2, sub_self]
      let X : Mat42 K := fun i j => cvecA i * v j
      have hXmul : ∀ u' : Fin 2 → K,
          X.mulVec u' = (dprod v u') • cvecA := by
        intro u'
        funext i
        simp only [Matrix.mulVec, dotProduct, X, Pi.smul_apply, smul_eq_mul]
        rw [dprod, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hXmul_u : X.mulVec u = 0 := by
        rw [hXmul u, hscalar, zero_smul]
      have hXeq : ∀ u' : Fin 2 → K,
          mPair (Bfun u') X + βfun u' Y = γ u' := by
        intro u'
        have hB : Bfun u' = Matrix.vecMulVec a0 u' := rfl
        rw [hB, mPair_outer42, hXmul u', dprod_smul_right, hcvecA, mul_one]
        rw [hβ_h u' Y]
        have hv : dprod v u' = dprod u' cvec - dprod u' (hlin Y) := by
          change dprod (cvec - hlin Y) u' = _
          rw [dprod_comm, dprod_sub_right, dprod_comm]
        have hγu' : dprod u' cvec = γ u' := by rw [dprod_comm, hcvec]
        rw [hv, hγu']
        ring
      let As : paperK4 (K := K) :=
        ⟨embP X + embB Y.1,
          add_mem (embP_mem_K4 (K := K) X)
            (embB_mem_K4 (K := K) Y.1 ((mem_sl3_iff Y.1).mp Y.2))⟩
      have hKP : K4P As.1 = X := by
        change K4P (embP X + embB Y.1) = X
        change K4PLinear (K := K) (embP X + embB Y.1) = X
        rw [map_add]
        change K4P (embP X) + K4P (embB Y.1) = X
        rw [K4P_embP, K4P_embB, add_zero]
      have hKB : K4B As.1 = Y.1 := by
        change K4B (embP X + embB Y.1) = Y.1
        change K4BLinear (K := K) (embP X + embB Y.1) = Y.1
        rw [map_add]
        change K4B (embP X) + K4B (embB Y.1) = Y.1
        rw [K4B_embP, K4B_embB, zero_add]
      have hYsub : (⟨K4B As.1, (mem_sl3_iff _).mpr (K4_trace_B As.2)⟩ : sl3 (K := K)) = Y := by
        apply Subtype.ext
        exact hKB
      have hAT : As.1 ∈ T := by
        apply hmemT_of_eqs As
        · rw [hYsub]
          exact hpY
        · intro u'
          rw [hKP, hYsub]
          exact hXeq u'
      have hAKlam : As ∈ Klam (K := K) lam := by
        rw [mem_Klam_iff]
        constructor
        · change (K4P As.1).mulVec (uOf lam) = 0
          rw [hKP, huOf]
          exact hXmul_u
        · change (K4B As.1).mulVec lam = 0
          rw [hKB]
          exact (mem_Bsub_iff (K := K) lam Y).mp hYB
      have hr := rank_le_two_of_mem_Klam (K := K) hlam_ne hAKlam
      have h3 := havoid As.1 hAT
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans h3 hr)
    have hspan_mem : ∀ lam : Fin 3 → K, lam ≠ 0 → uOf lam ≠ 0 →
        βfun (uOf lam) ∈ Rlam (K := K) lam ⊔ Pp := by
      intro lam hlam hu
      have hcond : ∀ x ∈ Bsub (K := K) lam, pB x = 0 →
          βfun (uOf lam) x = 0 := by
        intro x hxB hpBx
        by_contra hβne
        rcases exists_Alam lam hlam hu with ⟨Y0, hY0B, hpY0⟩
        let t : K := (γ (uOf lam) - βfun (uOf lam) Y0) / βfun (uOf lam) x
        let Y1 : sl3 (K := K) := Y0 + t • x
        have hY1B : Y1 ∈ Bsub (K := K) lam :=
          (Bsub (K := K) lam).add_mem hY0B ((Bsub (K := K) lam).smul_mem t hxB)
        have hpY1 : pB Y1 = c0 := by
          change pB (Y0 + t • x) = c0
          rw [map_add, map_smul, smul_eq_mul, hpY0, hpBx, mul_zero, add_zero]
        have hβY1 : βfun (uOf lam) Y1 = γ (uOf lam) := by
          change βfun (uOf lam) (Y0 + t • x) = γ (uOf lam)
          rw [map_add, map_smul, smul_eq_mul]
          change βfun (uOf lam) Y0 +
            ((γ (uOf lam) - βfun (uOf lam) Y0) / βfun (uOf lam) x) *
              βfun (uOf lam) x = γ (uOf lam)
          rw [div_mul_cancel₀ _ hβne]
          ring
        exact contra_Y (uOf lam) hu lam rfl Y1 hY1B hpY1 hβY1
      obtain ⟨alpha, halpha⟩ :=
        exists_sub_smul_mem_dualAnnihilator (K := K) (Bsub (K := K) lam)
          pB (βfun (uOf lam)) hcond
      have halpha' : βfun (uOf lam) - alpha • pB ∈ Rlam (K := K) lam := by
        rw [Rlam_eq_dualAnnihilator (K := K) hlam]
        exact halpha
      have hmemSup : βfun (uOf lam) ∈ Rlam (K := K) lam ⊔ Pp := by
        have heq : βfun (uOf lam) =
            (βfun (uOf lam) - alpha • pB) + alpha • pB := by abel
        rw [heq]
        apply Submodule.add_mem
        · exact Submodule.mem_sup_left halpha'
        · apply Submodule.mem_sup_right
          exact Submodule.smul_mem Pp alpha
            (Submodule.subset_span (Set.mem_singleton pB))
      exact hmemSup
    let zOf : (Fin 2 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun u => lamOf (0 : K) u
        map_add' := fun u v => lamOf_zero_add u v
        map_smul' := fun c u => lamOf_zero_smul c u }
    let outer3Right : (Fin 3 → K) →ₗ[K] Mat33 K :=
      { toFun := fun v => outer3 ell v
        map_add' := by
          intro u v
          ext i j
          simp only [outer3, Matrix.vecMulVec_apply, Matrix.add_apply, Pi.add_apply, mul_add]
        map_smul' := by
          intro c v
          exact outer3_smul_right ell c v }
    let mDual : (Fin 2 → K) →ₗ[K] Bdual K :=
      (funSl3Lin (K := K)).comp (outer3Right.comp zOf)
    have hmDual_apply : ∀ u : Fin 2 → K,
        mDual u = funSl3 (K := K) (outer3 ell (lamOf (0 : K) u)) := by
      intro u
      rfl
    have hmDual_notPp : ∀ u : Fin 2 → K, u ≠ 0 → mDual u ∉ Pp := by
      intro u hu hmem
      dsimp only [Pp] at hmem
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨cc, hcc⟩
      have hfun_eq : mDual u = funSl3 (K := K) (outer3 ell (cc • e0v)) := by
        rw [show mDual u = cc • pB from hcc.symm, hp_eq, ← funSl3_smul,
          outer3_smul_right, funSl3_smul]
      have hfeq : funSl3 (K := K) (outer3 ell (lamOf (0 : K) u)) =
          funSl3 (K := K) (outer3 ell (cc • e0v)) := by
        rw [← hmDual_apply u]
        exact hfun_eq
      obtain ⟨mu, hmu⟩ := (funSl3_eq_iff (K := K)
        (outer3 ell (lamOf (0 : K) u)) (outer3 ell (cc • e0v))).mp hfeq
      have hmu' : outer3 ell (lamOf (0 : K) u - cc • e0v) =
          mu • (1 : Mat33 K) := by
        have hleft : outer3 ell (lamOf (0 : K) u) - outer3 ell (cc • e0v) =
            outer3 ell (lamOf (0 : K) u - cc • e0v) :=
          (outer3_sub_right ell (lamOf (0 : K) u) (cc • e0v)).symm
        rw [← hleft]
        exact hmu
      by_cases hmu0 : mu = 0
      · have houter0 : outer3 ell (lamOf (0 : K) u - cc • e0v) = 0 := by
          rw [hmu', hmu0, zero_smul]
        have hw0 : lamOf (0 : K) u - cc • e0v = 0 := by
          funext j
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hell_ne
          have hentry := congrFun (congrFun houter0 i) j
          simp only [outer3, Matrix.vecMulVec_apply, Matrix.zero_apply] at hentry
          exact (mul_eq_zero.mp hentry).resolve_left hi
        have hlam_eq : lamOf (0 : K) u = cc • e0v := sub_eq_zero.mp hw0
        have hc0v : cc = 0 := by
          have h0 := congrFun hlam_eq 0
          have h0' : (0 : K) = cc := by
            simpa only [lamOf, e0v, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, mul_one, Pi.single_eq_same] using h0
          exact h0'.symm
        rw [hc0v, zero_smul] at hlam_eq
        have hu0 := (lamOf_eq_zero_iff (0 : K) u).mp hlam_eq
        exact hu hu0.2
      · have hrank_le : Matrix.rank (outer3 ell (lamOf (0 : K) u - cc • e0v)) ≤ 1 :=
          Matrix.rank_vecMulVec_le ell (lamOf (0 : K) u - cc • e0v)
        have hrank_eq : Matrix.rank (mu • (1 : Mat33 K)) = 3 := by
          have hmu_nz : mu ∈ nonZeroDivisors K := mem_nonZeroDivisors_of_ne_zero hmu0
          rw [Matrix.rank_smul_of_mem_nonZeroDivisors (1 : Mat33 K) hmu_nz]
          simpa using (Matrix.rank_one (R := K) (n := Fin 3))
        rw [hmu', hrank_eq] at hrank_le
        norm_num at hrank_le
    have hgood_mem : ∀ u : Fin 2 → K, u ≠ 0 → βfun u ∉ Pp →
        βfun u ∈ Submodule.span K ({pB, mDual u} : Set (Bdual K)) := by
      intro u hu hβnot
      let z : Fin 3 → K := lamOf (0 : K) u
      have hz0 : z 0 = 0 := rfl
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [lamOf_eq_zero_iff] at h0
        exact hu h0.2
      let Vmat : Submodule K (Mat33 K) :=
        Submodule.comap (funSl3Lin (K := K))
          (Submodule.span K ({pB, βfun u} : Set (Bdual K)))
      have hV : ∀ M : Mat33 K, M ∈ Vmat ↔
          funSl3 (K := K) M ∈ Submodule.span K ({pB, βfun u} : Set (Bdual K)) := by
        intro M
        rfl
      have hβnot' : βfun u ∉ Submodule.span K
          ({funSl3 (K := K) (outer3 ell e0v)} : Set (Bdual K)) := by
        simpa only [Pp, ← hp_eq] using hβnot
      have hmem_lam : ∀ a : K, ∃ w : Fin 3 → K, w ≠ 0 ∧
          outer3 w (a • e0v + z) ∈ Vmat := by
        intro a
        have hlam_ne : lamOf a u ≠ 0 := by
          intro h0
          rw [lamOf_eq_zero_iff] at h0
          exact hu h0.2
        have huOf : uOf (K := K) (lamOf a u) = u := uOf_lamOf (K := K) a u
        have hspan := hspan_mem (lamOf a u) hlam_ne (by rw [huOf]; exact hu)
        rw [Submodule.mem_sup] at hspan
        rcases hspan with ⟨r, hrR, q, hqP, hsum⟩
        rw [huOf] at hsum
        have hr_notPp : r ∉ Pp := by
          intro hr
          apply hβnot
          rw [← hsum]
          exact Pp.add_mem hr hqP
        have hr_ne : r ≠ 0 := by
          intro h0
          apply hr_notPp
          rw [h0]
          exact Pp.zero_mem
        rw [show Rlam (K := K) (lamOf a u) =
            LinearMap.range (funSl3Lin (K := K) ∘ₗ outer3Left (K := K) (lamOf a u)) from rfl] at hrR
        rw [LinearMap.mem_range] at hrR
        rcases hrR with ⟨w, hw⟩
        have hw_eq : funSl3 (K := K) (outer3 w (lamOf a u)) = r := hw
        have hw_ne : w ≠ 0 := by
          intro h0
          apply hr_ne
          rw [← hw_eq, h0]
          have houter0 : outer3 (0 : Fin 3 → K) (lamOf a u) = 0 := by
            ext i j
            simp only [outer3, Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul,
              Matrix.zero_apply]
          rw [houter0, funSl3_zero]
        have hr_span : r ∈ Submodule.span K ({pB, βfun u} : Set (Bdual K)) := by
          have hβmem : βfun u ∈ Submodule.span K ({pB, βfun u} : Set (Bdual K)) :=
            Submodule.subset_span (by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inr trivial)
          have hq_span : q ∈ Submodule.span K ({pB, βfun u} : Set (Bdual K)) := by
            have hsub : Pp ≤ Submodule.span K ({pB, βfun u} : Set (Bdual K)) := by
              apply Submodule.span_mono
              intro x hx
              rw [Set.mem_singleton_iff] at hx
              subst hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              exact Or.inl trivial
            exact hsub hqP
          have hr_eq : r = βfun u - q := by
            rw [← hsum]
            abel
          rw [hr_eq]
          exact Submodule.sub_mem _ hβmem hq_span
        refine ⟨w, hw_ne, ?_⟩
        change funSl3 (K := K) (outer3 w (a • e0v + z)) ∈
          Submodule.span K ({pB, βfun u} : Set (Bdual K))
        rw [← hlam_add a u, hw_eq]
        exact hr_span
      have hw0 := hmem_lam 0
      have hw1 := hmem_lam 1
      have h0ne : (0 : K) ≠ 1 := zero_ne_one
      have hV' : ∀ M : Mat33 K, M ∈ Vmat ↔
          funSl3 (K := K) M ∈ Submodule.span K
            ({funSl3 (K := K) (outer3 ell e0v), βfun u} : Set (Bdual K)) := by
        intro M
        have h := hV M
        have hset : ({pB, βfun u} : Set (Bdual K)) =
            {funSl3 (K := K) (outer3 ell e0v), βfun u} := by rw [hp_eq]
        rwa [hset] at h
      have hwedge := wedge_mem_of_rank_one_rays (K := K) ell hell_ne z hz0 hz_ne
        (βfun u) hβnot' (0 : K) 1 h0ne Vmat hV' hw0 hw1
      have hmemM : mDual u ∈ Submodule.span K ({pB, βfun u} : Set (Bdual K)) := by
        rw [hmDual_apply u]
        exact (hV (outer3 ell z)).mp hwedge
      rw [Submodule.mem_span_pair] at hmemM
      rcases hmemM with ⟨a, b, hab⟩
      have hbne : b ≠ 0 := by
        intro hb0
        apply hmDual_notPp u hu
        rw [← hab, hb0, zero_smul, add_zero]
        dsimp only [Pp]
        rw [Submodule.mem_span_singleton]
        exact ⟨a, rfl⟩
      rw [Submodule.mem_span_pair]
      refine ⟨-(b⁻¹ * a), b⁻¹, ?_⟩
      calc -(b⁻¹ * a) • pB + b⁻¹ • mDual u
          = -(b⁻¹ * a) • pB + b⁻¹ • (a • pB + b • βfun u) := by rw [hab]
        _ = βfun u := by
            have e1 : b⁻¹ • (a • pB) = (b⁻¹ * a) • pB := smul_smul b⁻¹ a pB
            have e2 : b⁻¹ • (b • βfun u) = βfun u := by
              rw [smul_smul b⁻¹ b (βfun u), inv_mul_cancel₀ hbne, one_smul]
            rw [smul_add, e1, e2]
            rw [neg_smul (b⁻¹ * a) pB]
            abel
    let qP : Bdual K →ₗ[K] (Bdual K ⧸ Pp) := Submodule.mkQ Pp
    let Lbad : Submodule K (Fin 2 → K) := LinearMap.ker (qP.comp βfun)
    have hLbad_mem : ∀ u : Fin 2 → K, u ∈ Lbad ↔ βfun u ∈ Pp := by
      intro u
      constructor
      · intro h0
        have hmem : βfun u ∈ LinearMap.ker (Submodule.mkQ Pp) := h0
        rwa [Submodule.ker_mkQ] at hmem
      · intro hmem
        have h1 : βfun u ∈ LinearMap.ker (Submodule.mkQ Pp) := by
          rwa [Submodule.ker_mkQ]
        exact h1
    by_cases htop : Lbad = ⊤
    · have hall : ∀ u : Fin 2 → K, βfun u ∈ Pp := by
        intro u
        have hu : u ∈ Lbad := by rw [htop]; exact Submodule.mem_top
        exact (hLbad_mem u).mp hu
      have hexY : ∃ Yp, pB Yp ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hpB_ne
        ext Y
        exact hcon Y
      obtain ⟨Yp, hYp⟩ := hexY
      let αlin : (Fin 2 → K) →ₗ[K] K :=
        { toFun := fun u => βfun u Yp / pB Yp
          map_add' := by
            intro u v
            change (βfun (u + v)) Yp / pB Yp =
              βfun u Yp / pB Yp + βfun v Yp / pB Yp
            rw [βfun.map_add, LinearMap.add_apply, add_div]
          map_smul' := by
            intro c u
            change (βfun (c • u)) Yp / pB Yp = c * (βfun u Yp / pB Yp)
            rw [βfun.map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring }
      have hβ_eq : ∀ u : Fin 2 → K, βfun u = αlin u • pB := by
        intro u
        have hmem := hall u
        dsimp only [Pp] at hmem
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨cc, hcc⟩
        have hcval := congrArg (fun f : Bdual K => f Yp) hcc
        change cc * pB Yp = βfun u Yp at hcval
        have hcα : cc = αlin u := by
          change cc = βfun u Yp / pB Yp
          rw [← hcval]
          exact (mul_div_cancel_right₀ cc hYp).symm
        apply LinearMap.ext
        intro Y
        rw [← hcc]
        change (cc • pB) Y = (αlin u • pB) Y
        rw [hcα]
      let φc : (Fin 2 → K) →ₗ[K] K := γ - c0 • αlin
      have hexu : ∃ u : Fin 2 → K, u ≠ 0 ∧ γ u = c0 * αlin u := by
        by_cases hφ0 : φc = 0
        · refine ⟨e0u, ?_, ?_⟩
          · intro h0
            have h1 := congrFun h0 0
            simp only [e0u, Pi.single_eq_same, Pi.zero_apply] at h1
            exact one_ne_zero h1
          · have hval := congrArg (fun f : (Fin 2 → K) →ₗ[K] K => f e0u) hφ0
            have h' : (γ - c0 • αlin) e0u = 0 := by
              simpa only [φc, LinearMap.zero_apply] using hval
            rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h'
            exact sub_eq_zero.mp h'
        · have hker := one_add_finrank_ker_of_dual_ne_zero (K := K) φc hφ0
          have hdom2 : Module.finrank K (Fin 2 → K) = 2 :=
            Module.finrank_fin_fun (R := K) (n := 2)
          rw [hdom2] at hker
          have hd1 : Module.finrank K (LinearMap.ker φc) = 1 := by
            have h2 : (2 : ℕ) = 1 + 1 := rfl
            exact Nat.add_left_cancel (hker.trans h2.symm)
          have hpos : 0 < Module.finrank K (LinearMap.ker φc) := by
            rw [hd1]
            exact Nat.zero_lt_one
          rw [Module.finrank_pos_iff_exists_ne_zero] at hpos
          rcases hpos with ⟨d, hdne⟩
          refine ⟨d.1, ?_, ?_⟩
          · intro h0
            apply hdne
            apply Subtype.ext
            exact h0
          · have hmem := LinearMap.mem_ker.mp d.2
            rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hmem
            have hγ := sub_eq_zero.mp hmem
            exact hγ
      rcases hexu with ⟨u, hu, hγeq⟩
      let lam := lamOf (0 : K) u
      have huOf : uOf (K := K) lam = u := uOf_lamOf (K := K) 0 u
      have hlam_ne : lam ≠ 0 := by
        intro h0
        rw [lamOf_eq_zero_iff] at h0
        exact hu h0.2
      rcases exists_Alam lam hlam_ne (by rw [huOf]; exact hu) with ⟨Y, hYB, hpY⟩
      have hβY : βfun u Y = γ u := by
        rw [hβ_eq u]
        change (αlin u • pB) Y = γ u
        rw [LinearMap.smul_apply, smul_eq_mul, hpY, hγeq, mul_comm]
      exact contra_Y u hu lam huOf Y hYB hpY hβY
    · have hexv0 : ∃ v0 : Fin 2 → K, v0 ∉ Lbad := by
        by_contra h
        push_neg at h
        exact htop (Submodule.eq_top_iff'.mpr h)
      rcases hexv0 with ⟨v0, hv0⟩
      have hv0_ne : v0 ≠ 0 := by
        intro h0
        apply hv0
        rw [h0]
        exact Lbad.zero_mem
      have hv0_notPp : βfun v0 ∉ Pp := fun h => hv0 ((hLbad_mem v0).mpr h)
      have hmem_good := hgood_mem v0 hv0_ne hv0_notPp
      rw [Submodule.mem_span_pair] at hmem_good
      rcases hmem_good with ⟨alpha, beta, hβv0⟩
      have hβne : beta ≠ 0 := by
        intro hb0
        apply hv0_notPp
        rw [← hβv0, hb0, zero_smul, add_zero]
        dsimp only [Pp]
        rw [Submodule.mem_span_singleton]
        exact ⟨alpha, rfl⟩
      have hm_formula : ∀ (lam' : Fin 3 → K), uOf lam' = v0 →
          ∀ Y : sl3 (K := K), Y ∈ Bsub (K := K) lam' → pB Y = c0 →
          mDual v0 Y = - (lam' 0) * c0 := by
        intro lam' huOf Y hYB hpY
        have hlam_eq : lam' = lamOf (lam' 0) v0 := by
          rw [← huOf]
          exact (lamOf_lam0_uOf (K := K) lam').symm
        have hlamVec : Y.1.mulVec lam' = 0 :=
          (mem_Bsub_iff (K := K) lam' Y).mp hYB
        have hsplit : Y.1.mulVec lam' =
            (lam' 0) • (Y.1.mulVec (e0v (K := K))) +
              Y.1.mulVec (lamOf (0 : K) v0) := by
          calc Y.1.mulVec lam'
              = Y.1.mulVec (lamOf (lam' 0) v0) :=
                  congrArg (fun v => Y.1.mulVec v) hlam_eq
            _ = Y.1.mulVec ((lam' 0) • e0v + lamOf 0 v0) :=
                  congrArg (fun v => Y.1.mulVec v) (hlam_add (lam' 0) v0)
            _ = (lam' 0) • (Y.1.mulVec (e0v (K := K))) +
                  Y.1.mulVec (lamOf (0 : K) v0) := by
                  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        have hzvec : Y.1.mulVec (lamOf (0 : K) v0) =
            - (lam' 0) • (Y.1.mulVec (e0v (K := K))) := by
          have h0 : (lam' 0) • (Y.1.mulVec (e0v (K := K))) +
              Y.1.mulVec (lamOf (0 : K) v0) = 0 := by
            rw [← hsplit]
            exact hlamVec
          rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
          exact h0
        have hpBY : dprod ell (Y.1.mulVec (e0v (K := K))) = pB Y := by
          rw [hp_eq]
          change dprod ell (Y.1.mulVec (e0v (K := K))) =
            mPair (outer3 ell e0v) Y.1
          rw [mPair_outer3]
        change mPair (outer3 ell (lamOf (0 : K) v0)) Y.1 = - (lam' 0) * c0
        rw [mPair_outer3, hzvec, dprod_smul_right, hpBY, hpY]
      let lam0 : K := (alpha * c0 - γ v0) / (beta * c0)
      have hden : beta * c0 ≠ 0 := mul_ne_zero hβne hc0
      let lam := lamOf lam0 v0
      have hlam_ne : lam ≠ 0 := by
        intro h0
        rw [lamOf_eq_zero_iff] at h0
        exact hv0_ne h0.2
      have huOf : uOf (K := K) lam = v0 := uOf_lamOf (K := K) lam0 v0
      rcases exists_Alam lam hlam_ne (by rw [huOf]; exact hv0_ne) with ⟨Y, hYB, hpY⟩
      have hmY := hm_formula lam huOf Y hYB hpY
      have hβY : βfun v0 Y = γ v0 := by
        rw [← hβv0]
        change (alpha • pB + beta • mDual v0) Y = γ v0
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, hpY]
        have hlam00 : (lam : Fin 3 → K) 0 = lam0 := rfl
        rw [hmY, hlam00]
        dsimp only [lam0]
        field_simp [hc0, hβne]
        ring
      exact contra_Y v0 hv0_ne lam huOf Y hYB hpY hβY
  · -- Case m = 2
    have hWBdim : Module.finrank K WB = 2 := by rw [← hm_def, hm2eq]
    have hnot_le : ¬ WM ≤ BdualProd := by
      intro hle
      have hWB_eq : WB = WM := inf_eq_left.mpr hle
      have hfin : Module.finrank K WM = 2 := by rw [← hWB_eq, hWBdim]
      rw [hWMfin] at hfin
      norm_num at hfin
    have hexr : ∃ r ∈ WM, r ∉ BdualProd := by
      by_contra h
      push_neg at h
      exact hnot_le h
    obtain ⟨r, hrWM, hrNotB⟩ := hexr
    have hrP : r.1 ≠ 0 := by
      intro h0
      apply hrNotB
      refine Submodule.mem_prod.mpr ⟨?_, Submodule.mem_top⟩
      rw [Submodule.mem_bot]
      exact h0
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hrP
      rw [h0]
      rfl
    have hr_not_WB : r ∉ WB := by
      intro hrWB
      have hb := (Submodule.mem_inf.mp hrWB).2
      have h0 := (Submodule.mem_prod.mp hb).1
      exact hrP (by simpa only [Submodule.mem_bot] using h0)
    have hspan_r_fin : Module.finrank K
        (Submodule.span K ({r} : Set (Mat42 K × Bdual K))) = 1 := by
      rw [finrank_span_singleton hr_ne]
    have hdisj_r : WB ⊓ Submodule.span K ({r} : Set (Mat42 K × Bdual K)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hzWB, hzSpan⟩
      rw [Submodule.mem_span_singleton] at hzSpan
      rcases hzSpan with ⟨c, hc⟩
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul] at hc
        exact hc.symm
      · exfalso
        apply hr_not_WB
        have hzWB' : z ∈ WB := hzWB
        rw [← hc] at hzWB'
        have hr_eq : r = c⁻¹ • (c • r) := by
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [hr_eq]
        exact WB.smul_mem c⁻¹ hzWB'
    have hWM_eq_sup : WM = WB ⊔ Submodule.span K ({r} : Set (Mat42 K × Bdual K)) := by
      have hsup_le : WB ⊔ Submodule.span K ({r} : Set (Mat42 K × Bdual K)) ≤ WM := by
        apply sup_le inf_le_left
        apply Submodule.span_le.mpr
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hrWM
      have hfin : Module.finrank K
          ↥(WB ⊔ Submodule.span K ({r} : Set (Mat42 K × Bdual K))) =
          Module.finrank K WM := by
        have hform := Submodule.finrank_sup_add_finrank_inf_eq WB
          (Submodule.span K ({r} : Set (Mat42 K × Bdual K)))
        rw [hdisj_r, finrank_bot, add_zero, hWBdim, hspan_r_fin] at hform
        rw [hWMfin]
        exact hform.trans (by norm_num)
      exact (Submodule.eq_of_le_of_finrank_eq hsup_le hfin).symm
    obtain ⟨L2, hL2dim, hL2prop⟩ :=
      exists_subspace_le_two_containing_bad2 (K := K) r.1 hrP
    let sndWB : WB →ₗ[K] Bdual K :=
      (LinearMap.snd K (Mat42 K) (Bdual K)).comp WB.subtype
    have hsndWB_inj : Function.Injective sndWB := by
      intro a b hab
      apply Subtype.ext
      apply Prod.ext
      · have haP : (a : Mat42 K × Bdual K).1 = 0 := by
          have hb := (Submodule.mem_inf.mp a.2).2
          have h0 := (Submodule.mem_prod.mp hb).1
          simpa only [Submodule.mem_bot] using h0
        have hbP : (b : Mat42 K × Bdual K).1 = 0 := by
          have hb := (Submodule.mem_inf.mp b.2).2
          have h0 := (Submodule.mem_prod.mp hb).1
          simpa only [Submodule.mem_bot] using h0
        rw [haP, hbP]
      · exact hab
    let Bspace : Submodule K (Bdual K) := LinearMap.range sndWB
    have hBspace_fin : Module.finrank K Bspace = 2 := by
      rw [LinearMap.finrank_range_of_inj hsndWB_inj]
      exact hWBdim
    have hBspace_mem_iff : ∀ q : Bdual K,
        q ∈ Bspace ↔ ((0 : Mat42 K), q) ∈ WB := by
      intro q
      constructor
      · intro hq
        rcases hq with ⟨z, hz⟩
        have hzP : z.1.1 = 0 := by
          have hb := (Submodule.mem_inf.mp z.2).2
          have h0 := (Submodule.mem_prod.mp hb).1
          simpa only [Submodule.mem_bot] using h0
        have hpair : ((0 : Mat42 K), q) = z.1 := by
          apply Prod.ext
          · exact hzP.symm
          · exact hz.symm
        rw [hpair]
        exact z.2
      · intro hq
        refine ⟨⟨(0, q), hq⟩, ?_⟩
        change ((0 : Mat42 K), q).2 = q
        rfl
    haveI hFreeB : Module.Free K Bspace :=
      Module.Free.of_basis (Module.Basis.ofVectorSpace K Bspace)
    let bB := Module.finBasisOfFinrankEq K Bspace hBspace_fin
    let q1 : Bdual K := (bB 0).1
    let q2 : Bdual K := (bB 1).1
    let qvec : Fin 2 → Bdual K := fun i => (bB i).1
    have hqvec0 : qvec 0 = q1 := rfl
    have hqvec1 : qvec 1 = q2 := rfl
    have hq_ind : ∀ a b : K, a • q1 + b • q2 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hx : a • bB 0 + b • bB 1 = 0 := by
        apply Subtype.ext
        change a • (bB 0).1 + b • (bB 1).1 = 0
        exact hab
      have hrepr := congrArg (fun y : Bspace => bB.repr y) hx
      have hcoord0 := congrArg (fun f : Fin 2 →₀ K => f 0) hrepr
      have hcoord1 := congrArg (fun f : Fin 2 →₀ K => f 1) hrepr
      simp only [map_add, map_smul, bB.repr_self, map_zero, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.zero_apply, smul_eq_mul,
        one_mul, zero_mul, add_zero, zero_add] at hcoord0 hcoord1
      rw [Finsupp.single_eq_of_ne (by norm_num : (0 : Fin 2) ≠ 1)] at hcoord0
      rw [Finsupp.single_eq_of_ne (by norm_num : (1 : Fin 2) ≠ 0)] at hcoord1
      rw [mul_one, mul_zero, add_zero] at hcoord0
      rw [mul_zero, mul_one, zero_add] at hcoord1
      exact ⟨hcoord0, hcoord1⟩
    have hBspan : ∀ q ∈ Bspace, ∃ a b : K, a • q1 + b • q2 = q := by
      intro q hq
      let x : Bspace := ⟨q, hq⟩
      have hrepr := bB.sum_repr x
      have hval := congrArg (fun y : Bspace => (y : Bdual K)) hrepr
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
        Submodule.coe_zero] at hval
      refine ⟨bB.repr x 0, bB.repr x 1, ?_⟩
      simpa only [q1, q2, x, Subtype.coe_mk] using hval
    obtain ⟨Q1, hQ1⟩ := funSl3_surjective (K := K) q1
    obtain ⟨Q2, hQ2⟩ := funSl3_surjective (K := K) q2
    change funSl3 (K := K) Q1 = q1 at hQ1
    change funSl3 (K := K) Q2 = q2 at hQ2
    let vC : Fin 3 → Mat33 K := ![1, Q1, Q2]
    let C : Submodule K (Mat33 K) := Submodule.span K (Set.range vC)
    have h1nz : (1 : Mat33 K) ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      simp only [Matrix.one_apply, Matrix.zero_apply, if_true] at h00
      exact one_ne_zero h00
    have hI_C : (1 : Mat33 K) ∈ C := Submodule.subset_span ⟨0, rfl⟩
    have hCdim : Module.finrank K C = 3 := by
      have hLind : LinearIndependent K vC := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : g 0 • (1 : Mat33 K) + g 1 • Q1 + g 2 • Q2 = 0 := by
          simpa [vC, Fin.sum_univ_three] using hg
        have hf := congrArg (fun M : Mat33 K => funSl3 (K := K) M) hsum
        simp only [funSl3_add, funSl3_smul, funSl3_one_eq_zero, funSl3_zero,
          hQ1, hQ2, smul_zero, zero_add, add_zero] at hf
        have hind := hq_ind (g 1) (g 2) hf
        have hg0 : g 0 = 0 := by
          have h1 : g 1 • Q1 + g 2 • Q2 = 0 := by
            rw [hind.1, hind.2]
            simp only [zero_smul, add_zero]
          have h0 : g 0 • (1 : Mat33 K) = 0 := by
            have hs' := hsum
            rw [show g 0 • (1 : Mat33 K) + g 1 • Q1 + g 2 • Q2 =
                g 0 • (1 : Mat33 K) + (g 1 • Q1 + g 2 • Q2) by abel] at hs'
            rw [h1, add_zero] at hs'
            exact hs'
          exact (smul_eq_zero.mp h0).resolve_right h1nz
        intro i
        refine Fin.cases hg0 (fun j => ?_) i
        refine Fin.cases hind.1 (fun k => ?_) j
        refine Fin.cases hind.2 (fun l => Fin.elim0 l) k
      have h := finrank_span_eq_card (R := K) hLind
      simpa only [C, Fintype.card_fin] using h
    obtain ⟨ellK, pK, hellK_dim, hpK_dim, hcoverC⟩ :=
      right_factor_covered (K := K) (statement_lem_rank_one_plane_proof (K := K))
        C hCdim hI_C
    have hspan_pK : ∀ i : Fin 4, ∃ v : Fin 3 → K,
        pK i = Submodule.span K ({v} : Set (Fin 3 → K)) :=
      fun i => exists_span_singleton_of_finrank_le_one (K := K) (pK i) (hpK_dim i)
    choose v4 hv4 using hspan_pK
    obtain ⟨lam, hlam_ne, hlam_L2, hlam_ell, hlam_lines⟩ :=
      exists_not_mem_two_subspaces_four_lines (K := K) hcard L2 ellK hL2dim hellK_dim v4
    have hlam_not_pK : ∀ i : Fin 4, lam ∉ pK i := by
      intro i hmem
      rw [hv4 i] at hmem
      exact hlam_lines i hmem
    obtain ⟨z, hzWM, hzP, hzR, hzc⟩ := sepKlam lam hlam_ne
    have hr_not_P : r.1 ∉ PLine2 (K := K) (uOf lam) := by
      intro hmem
      exact hlam_L2 (hL2prop lam hmem)
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hzc
      rw [h0]
      exact cbar.map_zero
    rw [hWM_eq_sup] at hzWM
    rcases Submodule.mem_sup.mp hzWM with ⟨q0, hq0WB, t0, ht0Span, hqt⟩
    rw [Submodule.mem_span_singleton] at ht0Span
    rcases ht0Span with ⟨c, hc⟩
    have hq0P : q0.1 = 0 := by
      have hb := (Submodule.mem_inf.mp hq0WB).2
      have h0 := (Submodule.mem_prod.mp hb).1
      simpa only [Submodule.mem_bot] using h0
    have hz1eq : z.1 = c • r.1 := by
      have hfst := congrArg Prod.fst hqt
      rw [Prod.fst_add, hq0P, zero_add] at hfst
      rw [← hfst, ← hc]
      rfl
    have hc0 : c = 0 := by
      by_contra hcne
      apply hr_not_P
      have hr_eq : r.1 = c⁻¹ • z.1 := by
        rw [hz1eq, smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [hr_eq]
      exact (PLine2 (K := K) (uOf lam)).smul_mem c⁻¹ hzP
    have hzq0 : z = q0 := by
      rw [← hqt, ← hc, hc0, zero_smul, add_zero]
    have hzP0 : z.1 = 0 := by
      rw [hzq0]
      exact hq0P
    have hz2B : z.2 ∈ Bspace := by
      apply (hBspace_mem_iff z.2).mpr
      have heq : ((0 : Mat42 K), z.2) = z := by
        apply Prod.ext
        · exact hzP0.symm
        · rfl
      rw [heq, hzq0]
      exact hq0WB
    have hz2_ne : z.2 ≠ 0 := by
      intro h2
      apply hz_ne
      apply Prod.ext
      · exact hzP0
      · exact h2
    have hcoverBspace : ∀ (q : Bdual K) (lam' : Fin 3 → K), lam' ≠ 0 →
        q ∈ Bspace → q ≠ 0 → q ∈ Rlam (K := K) lam' →
          lam' ∈ ellK ∨ ∃ i : Fin 4, lam' ∈ pK i := by
      intro q lam' hlam' hqB hqne hqR
      rcases hBspan q hqB with ⟨a, b, hab⟩
      let Q : Mat33 K := a • Q1 + b • Q2
      have hQfun : funSl3 (K := K) Q = q := by
        rw [funSl3_add, funSl3_smul, funSl3_smul, hQ1, hQ2]
        exact hab
      have hQC : Q ∈ C := by
        apply Submodule.add_mem
        · exact C.smul_mem a (Submodule.subset_span ⟨1, rfl⟩)
        · exact C.smul_mem b (Submodule.subset_span ⟨2, rfl⟩)
      rcases hqR with ⟨w, hw⟩
      have hw_fun : funSl3 (K := K) (outer3 w lam') = q := hw
      have hw_ne : w ≠ 0 := by
        intro h0
        apply hqne
        rw [← hw_fun, h0]
        have houter0 : outer3 (0 : Fin 3 → K) lam' = 0 := by
          ext i j
          simp only [outer3, Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul,
            Matrix.zero_apply]
        rw [houter0, funSl3_zero]
      have hfeq : funSl3 (K := K) Q = funSl3 (K := K) (outer3 w lam') := by
        rw [hQfun, hw_fun]
      obtain ⟨cc, hcc⟩ := (funSl3_eq_iff (K := K) Q (outer3 w lam')).mp hfeq
      have houterC : outer3 w lam' ∈ C := by
        have hQc : Q - cc • (1 : Mat33 K) ∈ C :=
          C.sub_mem hQC (C.smul_mem cc hI_C)
        have heq : outer3 w lam' = Q - cc • (1 : Mat33 K) := by
          rw [← hcc]
          abel
        rwa [heq]
      exact hcoverC w lam' hw_ne hlam' houterC
    have hbad := hcoverBspace z.2 lam hlam_ne hz2B hz2_ne hzR
    rcases hbad with hmem | ⟨i, hi⟩
    · exact hlam_ell hmem
    · exact hlam_not_pK i hi
  · -- Case m = 3
    have hWBdim : Module.finrank K WB = 3 := by rw [← hm_def, hm3eq]
    have hWBleWM : WB ≤ WM := inf_le_left
    have hWM_eq_WB : WM = WB := by
      have hfin : Module.finrank K WB = Module.finrank K WM := by
        rw [hWBdim, hWMfin]
      exact (Submodule.eq_of_le_of_finrank_eq hWBleWM hfin).symm
    have hWM_Bdual : WM ≤ BdualProd := by
      rw [hWM_eq_WB]
      exact inf_le_right
    let Pspace : Submodule K (Mat73 K) := LinearMap.range (embPLinear (K := K))
    have hPspace_fin : Module.finrank K Pspace = 8 := by
      rw [LinearMap.finrank_range_of_inj (embPLinear_injective (K := K))]
      rw [Module.finrank_matrix]
      norm_num
    have hPspace_le_dir : Pspace ≤ T.direction := by
      intro D hD
      rcases hD with ⟨X, rfl⟩
      have hDmemD0 : (⟨embP X, embP_mem_K4 (K := K) X⟩ : paperK4 (K := K)) ∈ D0 := by
        rw [hmemD0]
        intro w hwW
        let z : Mat42 K × Bdual K := dualK4Equiv (K := K) w
        have hzWM : z ∈ WM := Submodule.mem_map.mpr ⟨w, hwW, rfl⟩
        have hzB : z ∈ BdualProd := hWM_Bdual hzWM
        have hzP0 : z.1 = 0 := by
          have h0 := (Submodule.mem_prod.mp hzB).1
          simpa only [Submodule.mem_bot] using h0
        have hzeroB : (⟨K4B (embP X),
            (mem_sl3_iff (K4B (embP X))).mpr
              (K4_trace_B (embP_mem_K4 (K := K) X))⟩ : sl3 (K := K)) = 0 := by
          apply Subtype.ext
          exact K4B_embP (K := K) X
        have hzw : w = dualK4ToProd (K := K) z := by
          change w = (dualK4Equiv (K := K)).symm (dualK4Equiv (K := K) w)
          exact (LinearEquiv.symm_apply_apply (dualK4Equiv (K := K)) w).symm
        rw [hzw, dualK4ToProd_apply]
        have hK4P : K4P (embP X) = X := K4P_embP (K := K) X
        rw [hzP0, mPair_zero_left, hzeroB, map_zero, add_zero]
      change embP X ∈ T.direction at hDmemD0
      exact hDmemD0
    let g : T.direction →ₗ[K] (Mat33 K) :=
      (K4BLinear (K := K)).comp T.direction.subtype
    let SB : AffineSubspace K (Mat33 K) :=
      AffineSubspace.mk' (K4BLinear (K := K) p0) (LinearMap.range g)
    have hSBmem : ∀ Y : Mat33 K, Y ∈ SB ↔ ∃ A ∈ T, K4BLinear (K := K) A = Y := by
      intro Y
      constructor
      · intro hY
        rw [AffineSubspace.mem_mk', vsub_eq_sub] at hY
        rcases hY with ⟨d, hd⟩
        refine ⟨d.1 +ᵥ p0, ?_, ?_⟩
        · exact AffineSubspace.vadd_mem_of_mem_direction d.2 hp0T
        · have hd' : K4BLinear (K := K) d.1 = Y - K4BLinear (K := K) p0 := hd
          rw [vadd_eq_add, map_add, hd']
          abel
      · rintro ⟨A, hAT, hKA⟩
        rw [AffineSubspace.mem_mk', vsub_eq_sub]
        have hdir : A - p0 ∈ T.direction := by
          have h := (AffineSubspace.vsub_right_mem_direction_iff_mem hp0T A).mpr hAT
          rwa [vsub_eq_sub] at h
        refine ⟨⟨A - p0, hdir⟩, ?_⟩
        change K4BLinear (K := K) (A - p0) = Y - K4BLinear (K := K) p0
        rw [map_sub, hKA]
    have hSBne : (↑SB : Set (Mat33 K)).Nonempty :=
      ⟨K4BLinear (K := K) p0, (hSBmem _).mpr ⟨p0, hp0T, rfl⟩⟩
    have hPspace_comap_fin :
        Module.finrank K (Submodule.comap T.direction.subtype Pspace) = 8 := by
      let eker : Pspace ≃ₗ[K] Submodule.comap T.direction.subtype Pspace :=
        { toFun := fun X => ⟨⟨X.1, hPspace_le_dir X.2⟩, X.2⟩
          invFun := fun Y => ⟨Y.1.1, Y.2⟩
          map_add' := by intro a b; apply Subtype.ext; apply Subtype.ext; rfl
          map_smul' := by intro c a; apply Subtype.ext; apply Subtype.ext; rfl
          left_inv := by intro a; apply Subtype.ext; rfl
          right_inv := by intro b; apply Subtype.ext; apply Subtype.ext; rfl }
      rw [← eker.finrank_eq]
      exact hPspace_fin
    have hker_g : LinearMap.ker g = Submodule.comap T.direction.subtype Pspace := by
      ext d
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, g, Submodule.mem_comap,
        Submodule.subtype_apply]
      constructor
      · intro hd
        have hdK4 : d.1 ∈ paperK4 (K := K) := hDle d.2
        have hkeq : K4B d.1 = 0 := by
          have h := hd
          change K4BLinear (K := K) d.1 = 0 at h
          exact h
        have hdecomp := K4_decomp (K := K) hdK4
        have hembB0 : embB (0 : Mat33 K) = 0 := by
          ext i j
          unfold embB
          split_ifs <;> simp
        have hdP : d.1 = embP (K4P d.1) := by
          rw [hkeq] at hdecomp
          rw [hembB0, add_zero] at hdecomp
          exact hdecomp
        rw [hdP]
        exact LinearMap.mem_range.mpr ⟨K4P d.1, rfl⟩
      · intro hd
        rcases LinearMap.mem_range.mp hd with ⟨X, hX⟩
        change K4BLinear (K := K) d.1 = 0
        rw [← hX]
        change K4B (embP X) = 0
        exact K4B_embP (K := K) X
    have hSBdir_dim : Module.finrank K SB.direction = 5 := by
      rw [show SB.direction = LinearMap.range g from AffineSubspace.direction_mk' _ _]
      have hrn := LinearMap.finrank_range_add_finrank_ker g
      rw [hdir_dim, hker_g, hPspace_comap_fin] at hrn
      have h13 : (13 : ℕ) = 5 + 8 := rfl
      exact Nat.add_right_cancel (hrn.trans h13.symm)
    have hSBrk : ∀ Y ∈ SB, 3 ≤ Matrix.rank Y := by
      intro Y hY
      rcases (hSBmem Y).mp hY with ⟨A, hAT, hKA⟩
      have hA_mem : A ∈ paperK4 (K := K) := hTcont A hAT
      have hdecomp := K4_decomp (K := K) hA_mem
      let X0 : Mat42 K := -(K4P A)
      have hX0 : embP X0 ∈ Pspace := LinearMap.mem_range.mpr ⟨X0, rfl⟩
      have hdir : embP X0 ∈ T.direction := hPspace_le_dir hX0
      have hmem : embP X0 +ᵥ A ∈ T :=
        AffineSubspace.vadd_mem_of_mem_direction hdir hAT
      have hneg : embP X0 = - embP (K4P A) := by
        change embPLinear (K := K) (-(K4P A)) =
          - embPLinear (K := K) (K4P A)
        exact map_neg (embPLinear (K := K)) (K4P A)
      have hKA' : K4B A = Y := hKA
      have heq : embP X0 +ᵥ A = embB Y := by
        rw [vadd_eq_add, hneg]
        calc -embP (K4P A) + A
            = -embP (K4P A) + (embP (K4P A) + embB (K4B A)) :=
                congrArg (fun X : Mat73 K => -embP (K4P A) + X) hdecomp
          _ = embB (K4B A) := by abel
          _ = embB Y := by rw [hKA']
      have hembT : embB Y ∈ T := by
        rw [← heq]
        exact hmem
      have h3 := havoid (embB Y) hembT
      rwa [rank_embB_eq (K := K) Y] at h3
    have hbound := finrank_direction_le_of_rank_ge (K := K) (m := 3) (n := 3) (s := 3)
      (by norm_num) SB hSBne hSBrk
    rw [hSBdir_dim] at hbound
    have hno53 : ¬ (5 : ℕ) ≤ 3 := by norm_num
    exact hno53 hbound

end ZpdA4S0