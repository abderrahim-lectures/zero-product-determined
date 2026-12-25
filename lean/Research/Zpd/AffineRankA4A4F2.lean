import Research.Zpd.AffineRankA4Main
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# `thm:a4-s0` over `F₂` by an incidence argument

This module proves `Statement_thm_a4_s0 (K := ZMod 2)` without finite
enumeration.  Write `K₄ = P ⊕ B` with `P = M_{4×2}` and `B = sl₃`.  For a
nonzero `λ ∈ F₂³`, let `K_λ = {A ∈ K₄ : A λ = 0}`.  The rank-≤2 matrices of
`K₄` are covered by the seven subspaces `K_λ`.

If an affine codimension-3 subspace `T` avoids rank ≤2, the linear
functionals constant on `T` form a 3-space `W` with a nonzero functional
`c : W → F₂`.  Separation from each `K_λ` produces a point of the affine
plane `X = {w ∈ W : c w = 1}` (four points) in
`H_λ = K_λ^⊥ = P_{u(λ)} ⊕ R_λ`.  Intersections `H_λ ∩ H_μ` lie in `P^*`
for `λ ≠ μ`, and each point of `P^*` lies in at most two `H_λ`.  Seven
incidences on four points force three points of `X` into `P^*`, hence all
of `X` and `W` lie in `P^*`.  But `λ = e₀` requires `W` to meet
`H_{e₀} ≤ B^*`, contradicting `P^* ∩ B^* = 0`.
-/

open Matrix ZpdAffineRank
open scoped BigOperators Matrix

attribute [local instance] Classical.propDecidable

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

namespace ZpdPaperAudit

namespace F2A4

abbrev F2 := ZMod 2

noncomputable abbrev E2 := paperK4 (K := F2)

abbrev Mat33 := Matrix (Fin 3) (Fin 3) F2

abbrev Mat42 := Matrix (Fin 4) (Fin 2) F2

lemma f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  have hx : (x.val : F2) = x := ZMod.natCast_zmod_val x
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcases : x.val = 0 ∨ x.val = 1 := by
    by_cases h0 : x.val = 0
    · exact Or.inl h0
    · right
      have hle : x.val ≤ 1 := Nat.lt_succ_iff.mp hlt
      have hpos : 0 < x.val := Nat.pos_of_ne_zero h0
      exact Nat.le_antisymm hle hpos
  rcases hcases with h | h
  · left; rw [← hx, h]; norm_num
  · right; rw [← hx, h]; norm_num

lemma f2_eq_one_of_ne_zero {x : F2} (hx : x ≠ 0) : x = 1 := by
  rcases f2_eq_zero_or_one x with h | h
  · exact absurd h hx
  · exact h

lemma f2_add_self (x : F2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma f2_eq_of_add_eq_zero {a b : F2} (h : a + b = 0) : a = b := by
  have := congrArg (fun x => x + b) h
  simpa only [add_assoc, f2_add_self, add_zero, zero_add] using this

lemma pi_single_eq_smul_single {n : ℕ} (i : Fin n) (c : F2) :
    Pi.single i c = c • Pi.single i (1 : F2) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one]
  · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_eq_mul, smul_zero, mul_zero]

lemma mulVec_three {m : Type*} [Fintype m] (A : Matrix m (Fin 3) F2)
    (lam : Fin 3 → F2) (i : m) :
    (A.mulVec lam) i = A i 0 * lam 0 + A i 1 * lam 1 + A i 2 * lam 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

/-! ## The seven nonzero vectors of `F₂³` -/

/-- The seven nonzero vectors of `F₂³`, ordered so that the three pairs
with the same `u = (λ₁, λ₂)` are `(0,1)`, `(2,3)`, `(4,5)` and `e₀` is
`6`. -/
def lam7 : Fin 7 → (Fin 3 → F2) :=
  ![![0, 0, 1], ![1, 0, 1],
    ![0, 1, 0], ![1, 1, 0],
    ![0, 1, 1], ![1, 1, 1],
    ![1, 0, 0]]

lemma lam7_ne_zero (k : Fin 7) : lam7 k ≠ 0 := by
  fin_cases k <;> intro h
  · exact absurd (congrFun h 2) (by norm_num [lam7])
  · exact absurd (congrFun h 0) (by norm_num [lam7])
  · exact absurd (congrFun h 1) (by norm_num [lam7])
  · exact absurd (congrFun h 0) (by norm_num [lam7])
  · exact absurd (congrFun h 1) (by norm_num [lam7])
  · exact absurd (congrFun h 0) (by norm_num [lam7])
  · exact absurd (congrFun h 0) (by norm_num [lam7])

lemma lam7_surjective (lam : Fin 3 → F2) (hlam : lam ≠ 0) :
    ∃ k : Fin 7, lam7 k = lam := by
  rcases f2_eq_zero_or_one (lam 0) with h0 | h0 <;>
  rcases f2_eq_zero_or_one (lam 1) with h1 | h1 <;>
  rcases f2_eq_zero_or_one (lam 2) with h2 | h2
  · exact absurd (by funext i; fin_cases i <;> simp [h0, h1, h2]) hlam
  · refine ⟨0, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]
  · refine ⟨2, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]
  · refine ⟨4, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]
  · refine ⟨6, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]
  · refine ⟨1, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]
  · refine ⟨3, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]
  · refine ⟨5, ?_⟩; funext i; fin_cases i <;> simp [lam7, h0, h1, h2]

/-- The `u = (λ₁, λ₂)` part of `λ`. -/
def uOf (lam : Fin 3 → F2) : Fin 2 → F2 := ![lam 1, lam 2]

@[simp] lemma uOf_apply_zero (lam : Fin 3 → F2) : uOf lam 0 = lam 1 := rfl
@[simp] lemma uOf_apply_one (lam : Fin 3 → F2) : uOf lam 1 = lam 2 := rfl

/-! ## The `P ⊕ B` decomposition of `K₄` -/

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

/-- The `P`-component `X : M_{4×2}` of a `7 × 3` matrix: rows `0..3`, columns `1,2`. -/
def K4P (A : Mat73 F2) : Mat42 :=
  fun i j => A (row4to7 i) (col2to3 j)

/-- The `B`-component `Y : M_{3×3}` of a `7 × 3` matrix: rows `4..6`, columns `0..2`. -/
def K4B (A : Mat73 F2) : Mat33 :=
  fun i j => A (row3to7 i) j

/-- Embedding of `M_{4×2}` into the top-right `P`-block of `M_{7×3}`. -/
def embP (X : Mat42) : Mat73 F2 :=
  fun i j =>
    if hi : (i : ℕ) < 4 then
      if hj : (j : ℕ) = 1 then X ⟨(i : ℕ), hi⟩ 0
      else if hj2 : (j : ℕ) = 2 then X ⟨(i : ℕ), hi⟩ 1
      else 0
    else 0

/-- Embedding of `M_{3×3}` into the bottom `B`-block of `M_{7×3}`. -/
def embB (Y : Mat33) : Mat73 F2 :=
  fun i j =>
    if hi : 4 ≤ (i : ℕ) then
      Y ⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ j
    else 0

/-- Linear map `X ↦ embP X`. -/
def embPLinear : Mat42 →ₗ[F2] Mat73 F2 where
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
def embBLinear : Mat33 →ₗ[F2] Mat73 F2 where
  toFun := embB
  map_add' Y Z := by
    funext i j
    simp only [embB, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Y := by
    funext i j
    simp only [embB, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp] lemma embPLinear_apply (X : Mat42) : embPLinear X = embP X := rfl
@[simp] lemma embBLinear_apply (Y : Mat33) : embBLinear Y = embB Y := rfl

lemma row4to7_mk (i : Fin 7) (hi : (i : ℕ) < 4) :
    row4to7 (⟨(i : ℕ), hi⟩ : Fin 4) = i := by
  apply Fin.ext
  rfl

lemma row3to7_mk (i : Fin 7) (hi : 4 ≤ (i : ℕ)) :
    row3to7 (⟨(i : ℕ) - 4, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ : Fin 3) = i := by
  apply Fin.ext
  simp only [row3to7_val]
  exact Nat.add_sub_of_le hi

lemma embB_zero : embB (0 : Mat33) = 0 := by
  ext i j
  simp [embB]

@[simp] lemma K4P_embP (X : Mat42) : K4P (embP X) = X := by
  ext i j
  fin_cases j <;> simp [K4P, embP, col2to3, row4to7, Fin.castLE]

@[simp] lemma K4P_embB (Y : Mat33) : K4P (embB Y) = 0 := by
  ext i j
  change embB Y (row4to7 i) (col2to3 j) = 0
  unfold embB
  have hnot : ¬ 4 ≤ (row4to7 i : ℕ) := Nat.not_le.mpr (row4to7_lt4 i)
  rw [dif_neg hnot]

@[simp] lemma K4B_embP (X : Mat42) : K4B (embP X) = 0 := by
  ext i j
  change embP X (row3to7 i) j = 0
  unfold embP
  have hnot : ¬ ((row3to7 i : ℕ) < 4) := Nat.not_lt.mpr (row3to7_ge4 i)
  rw [dif_neg hnot]

@[simp] lemma K4B_embB (Y : Mat33) : K4B (embB Y) = Y := by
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

lemma mem_paperK4_iff (A : Mat73 F2) :
    A ∈ paperK4 (K := F2) ↔
      A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 3 0 = 0 ∧
        A 4 0 + A 5 1 + A 6 2 = 0 := by
  simpa [paperK4] using ZpdAffineRankA4.mem_K4_iff (K := F2) A

lemma K4_top_col_zero {A : Mat73 F2} (hA : A ∈ paperK4 (K := F2)) (i : Fin 4) :
    A (row4to7 i) 0 = 0 := by
  rw [mem_paperK4_iff] at hA
  fin_cases i
  · simpa [row4to7] using hA.1
  · simpa [row4to7] using hA.2.1
  · simpa [row4to7] using hA.2.2.1
  · simpa [row4to7] using hA.2.2.2.1

lemma K4_trace_B {A : Mat73 F2} (hA : A ∈ paperK4 (K := F2)) :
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

lemma K4_decomp {A : Mat73 F2} (hA : A ∈ paperK4 (K := F2)) :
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

lemma embP_mem_K4 (X : Mat42) : embP X ∈ paperK4 (K := F2) := by
  rw [mem_paperK4_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [embP]

lemma embB_mem_K4 (Y : Mat33) (hY : Matrix.trace Y = 0) :
    embB Y ∈ paperK4 (K := F2) := by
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

end F2A4

end ZpdPaperAudit

namespace ZpdPaperAudit

namespace F2A4

/-- `P` embedded in `E2`, as a linear map from `M_{4×2}`. -/
def embP_E : Mat42 →ₗ[F2] E2 where
  toFun X := ⟨embP X, embP_mem_K4 X⟩
  map_add' X Z := by
    apply Subtype.ext
    exact embPLinear.map_add X Z
  map_smul' c X := by
    apply Subtype.ext
    exact embPLinear.map_smul c X

@[simp] lemma embP_E_val (X : Mat42) : (embP_E X).val = embP X := rfl

/-- Trace-zero `3 × 3` matrices. -/
def traceZero : Submodule F2 Mat33 where
  carrier := {Y | Matrix.trace Y = 0}
  add_mem' := by
    intro A B hA hB
    change Matrix.trace (A + B) = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  zero_mem' := by
    change Matrix.trace (0 : Mat33) = 0
    simp only [Matrix.trace, Matrix.diag, Matrix.zero_apply, Finset.sum_const_zero]
  smul_mem' := by
    intro c A hA
    change Matrix.trace (c • A) = 0
    rw [Matrix.trace_smul, hA, smul_zero]

/-- `B = sl₃` embedded in `E2`. -/
def embBtrace : traceZero →ₗ[F2] E2 where
  toFun Y := ⟨embB Y.val, embB_mem_K4 Y.val Y.2⟩
  map_add' A B := by
    apply Subtype.ext
    exact embBLinear.map_add A.val B.val
  map_smul' c A := by
    apply Subtype.ext
    exact embBLinear.map_smul c A.val

@[simp] lemma embBtrace_val (Y : traceZero) : (embBtrace Y).val = embB Y.val := rfl

/-- `Psub = range embP_E`. -/
def Psub : Submodule F2 E2 := LinearMap.range embP_E

/-- `Bsub = range embBtrace`. -/
def Bsub : Submodule F2 E2 := LinearMap.range embBtrace

lemma projP_val (A : E2) : (embP_E (K4P A.val)).val = embP (K4P A.val) := rfl

lemma mem_Psub_iff (A : E2) : A ∈ Psub ↔ ∃ X : Mat42, embP_E X = A := by
  rw [Psub, LinearMap.mem_range]

lemma mem_Bsub_iff (A : E2) :
    A ∈ Bsub ↔ ∃ Y : traceZero, embBtrace Y = A := by
  rw [Bsub, LinearMap.mem_range]

lemma Psub_add_mem {A B : E2} (hA : A ∈ Psub) (hB : B ∈ Psub) : A + B ∈ Psub :=
  Psub.add_mem hA hB

lemma Psub_smul_mem (c : F2) {A : E2} (hA : A ∈ Psub) : c • A ∈ Psub :=
  Psub.smul_mem c hA

lemma Bsub_add_mem {A B : E2} (hA : A ∈ Bsub) (hB : B ∈ Bsub) : A + B ∈ Bsub :=
  Bsub.add_mem hA hB

lemma Bsub_smul_mem (c : F2) {A : E2} (hA : A ∈ Bsub) : c • A ∈ Bsub :=
  Bsub.smul_mem c hA

lemma embP_mem_Psub (X : Mat42) : embP_E X ∈ Psub :=
  ⟨X, rfl⟩

lemma embB_mem_Bsub (Y : traceZero) : embBtrace Y ∈ Bsub :=
  ⟨Y, rfl⟩

/-- Projection of `E2` onto `Psub` along the decomposition. -/
def projP (A : E2) : E2 := embP_E (K4P A.val)

/-- Projection of `E2` onto `Bsub` along the decomposition. -/
def projB (A : E2) : E2 :=
  embBtrace ⟨K4B A.val, K4_trace_B A.2⟩

lemma projP_mem_Psub (A : E2) : projP A ∈ Psub := embP_mem_Psub (K4P A.val)

lemma projB_mem_Bsub (A : E2) : projB A ∈ Bsub :=
  embB_mem_Bsub ⟨K4B A.val, K4_trace_B A.2⟩

lemma projP_add_projB (A : E2) : projP A + projB A = A := by
  apply Subtype.ext
  change embP (K4P A.val) + embB (K4B A.val) = A.val
  exact (K4_decomp A.2).symm

lemma Psub_sup_Bsub : Psub ⊔ Bsub = ⊤ := by
  rw [eq_top_iff]
  intro A hA
  rw [Submodule.mem_sup]
  exact ⟨projP A, projP_mem_Psub A, projB A, projB_mem_Bsub A, projP_add_projB A⟩

lemma Psub_inf_Bsub : Psub ⊓ Bsub = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro A hA
  rw [Submodule.mem_inf] at hA
  obtain ⟨hPA, hBA⟩ := hA
  obtain ⟨X, hX⟩ := (mem_Psub_iff A).mp hPA
  obtain ⟨Y, hY⟩ := (mem_Bsub_iff A).mp hBA
  have hvalP : A.val = embP X := by
    have h := congrArg Subtype.val hX.symm
    simpa using h
  have hvalB : A.val = embB Y.val := by
    have h := congrArg Subtype.val hY.symm
    simpa using h
  have h1 : K4B A.val = 0 := by rw [hvalP, K4B_embP]
  have h2 : K4B A.val = Y.val := by rw [hvalB, K4B_embB]
  have hY0 : Y.val = 0 := by rw [← h2, h1]
  apply Subtype.ext
  rw [hvalB, hY0, embB_zero]
  rfl

/-- Matrices `X : M_{4×2}` whose every row is orthogonal to `u`. -/
def Xmat (u : Fin 2 → F2) : Submodule F2 Mat42 where
  carrier := {X | ∀ r : Fin 4, X r 0 * u 0 + X r 1 * u 1 = 0}
  add_mem' := by
    intro X Z hX hZ r
    have h1 := hX r
    have h2 := hZ r
    change ((X + Z) r 0) * u 0 + ((X + Z) r 1) * u 1 = 0
    rw [Matrix.add_apply, Matrix.add_apply]
    calc (X r 0 + Z r 0) * u 0 + (X r 1 + Z r 1) * u 1
        = (X r 0 * u 0 + X r 1 * u 1) + (Z r 0 * u 0 + Z r 1 * u 1) := by ring
      _ = 0 := by rw [h1, h2, add_zero]
  zero_mem' := by
    intro r
    change (0 : Mat42) r 0 * u 0 + (0 : Mat42) r 1 * u 1 = 0
    simp only [Matrix.zero_apply, zero_mul, add_zero]
  smul_mem' := by
    intro c X hX r
    have h := hX r
    change ((c • X) r 0) * u 0 + ((c • X) r 1) * u 1 = 0
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    calc c * X r 0 * u 0 + c * X r 1 * u 1
        = c * (X r 0 * u 0 + X r 1 * u 1) := by ring
      _ = 0 := by rw [h, mul_zero]

/-- The `X u = 0` part inside `Psub`. -/
def Xsub (u : Fin 2 → F2) : Submodule F2 E2 := (Xmat u).map embP_E

/-- The `Y λ = 0` part inside `traceZero`. -/
def Bmat (lam : Fin 3 → F2) : Submodule F2 traceZero where
  carrier := {Y | Y.val.mulVec lam = 0}
  add_mem' := by
    intro A B hA hB
    change (A.val + B.val).mulVec lam = 0
    rw [Matrix.add_mulVec, hA, hB, add_zero]
  zero_mem' := by
    change (0 : traceZero).val.mulVec lam = 0
    change (0 : Mat33).mulVec lam = 0
    exact Matrix.zero_mulVec lam
  smul_mem' := by
    intro c A hA
    change (c • A.val).mulVec lam = 0
    funext i
    change ((c • A.val).mulVec lam) i = 0
    rw [mulVec_three]
    have h := congrFun hA i
    rw [mulVec_three] at h
    simp only [Pi.zero_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul]
    calc c * A.val i 0 * lam 0 + c * A.val i 1 * lam 1 + c * A.val i 2 * lam 2
        = c * (A.val i 0 * lam 0 + A.val i 1 * lam 1 + A.val i 2 * lam 2) := by ring
      _ = 0 := by rw [h, mul_zero]

/-- The bottom-block condition `Y λ = 0` inside `Bsub`. -/
def Blam (lam : Fin 3 → F2) : Submodule F2 E2 := (Bmat lam).map embBtrace

/-- The kernel block `K_λ = X_u ⊕ B_λ`. -/
def Klam (lam : Fin 3 → F2) : Submodule F2 E2 :=
  Xsub (uOf lam) ⊔ Blam lam

@[simp] lemma col2to3_zero : col2to3 (0 : Fin 2) = 1 := by
  apply Fin.ext
  norm_num [col2to3_val]

@[simp] lemma col2to3_one : col2to3 (1 : Fin 2) = 2 := by
  apply Fin.ext
  norm_num [col2to3_val]

/-- Evaluation `A ↦ A · λ` on `K₄`. -/
def evLam (lam : Fin 3 → F2) : E2 →ₗ[F2] (Fin 7 → F2) where
  toFun A := A.val.mulVec lam
  map_add' A B := by
    ext i
    exact congrFun (Matrix.add_mulVec A.val B.val lam) i
  map_smul' c A := by
    ext i
    change (((c • A.val) *ᵥ lam) i) = c * (A.val *ᵥ lam) i
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]

lemma evLam_apply (lam : Fin 3 → F2) (A : E2) (i : Fin 7) :
    evLam lam A i = A.val i 0 * lam 0 + A.val i 1 * lam 1 + A.val i 2 * lam 2 := by
  simp only [evLam, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

lemma K4P_mulVec_uOf (A : E2) (lam : Fin 3 → F2) (r : Fin 4) :
    (K4P A.val *ᵥ uOf lam) r =
      A.val (row4to7 r) 1 * lam 1 + A.val (row4to7 r) 2 * lam 2 := by
  simp only [K4P, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    col2to3_zero, col2to3_one, uOf_apply_zero, uOf_apply_one]

lemma evLam_top (lam : Fin 3 → F2) (A : E2) (r : Fin 4) :
    evLam lam A (row4to7 r) = (K4P A.val *ᵥ uOf lam) r := by
  have h0 : A.val (row4to7 r) (0 : Fin 3) = 0 := K4_top_col_zero A.2 r
  rw [evLam_apply, K4P_mulVec_uOf, h0, zero_mul, zero_add]

lemma evLam_bot (lam : Fin 3 → F2) (A : E2) (r : Fin 3) :
    evLam lam A (row3to7 r) = (K4B A.val *ᵥ lam) r := by
  simp only [evLam, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, K4B]

/-- Linear map `A ↦ K4P A` on `E2`. -/
def K4P_lm : E2 →ₗ[F2] Mat42 where
  toFun A := K4P A.val
  map_add' A B := by
    ext i j
    simp only [K4P, Submodule.coe_add, Matrix.add_apply]
  map_smul' c A := by
    ext i j
    simp only [K4P, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Linear map `A ↦ K4B A` on `E2`. -/
def K4B_lm : E2 →ₗ[F2] Mat33 where
  toFun A := K4B A.val
  map_add' A B := by
    ext i j
    simp only [K4B, Submodule.coe_add, Matrix.add_apply]
  map_smul' c A := by
    ext i j
    simp only [K4B, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- `X ↦ X u` from `M_{4×2}` to `F₂⁴`. -/
def mulVec42 (u : Fin 2 → F2) : Mat42 →ₗ[F2] (Fin 4 → F2) where
  toFun X := X.mulVec u
  map_add' X Y := by
    ext i
    exact congrFun (Matrix.add_mulVec X Y u) i
  map_smul' c X := by
    ext i
    change (((c • X) *ᵥ u) i) = c * (X *ᵥ u) i
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]

/-- `Y ↦ Y λ` from `M_{3×3}` to `F₂³`. -/
def mulVec33 (lam : Fin 3 → F2) : Mat33 →ₗ[F2] (Fin 3 → F2) where
  toFun Y := Y.mulVec lam
  map_add' Y Z := by
    ext i
    exact congrFun (Matrix.add_mulVec Y Z lam) i
  map_smul' c Y := by
    ext i
    change (((c • Y) *ᵥ lam) i) = c * (Y *ᵥ lam) i
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]

/-- Dot product with `a` on `F₂⁴`. -/
def dot4 (a : Fin 4 → F2) : (Fin 4 → F2) →ₗ[F2] F2 where
  toFun v := ∑ i : Fin 4, a i * v i
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Dot product with `s` on `F₂³`. -/
def dot3 (s : Fin 3 → F2) : (Fin 3 → F2) →ₗ[F2] F2 where
  toFun v := ∑ i : Fin 3, s i * v i
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The `P`-part `a ↦ (A ↦ a ⬝ (X u))` of a functional in `K_λ^⊥`. -/
def wP (u : Fin 2 → F2) (a : Fin 4 → F2) : Module.Dual F2 E2 :=
  (dot4 a).comp ((mulVec42 u).comp K4P_lm)

/-- The `B`-part `s ↦ (A ↦ s ⬝ (Y λ))` of a functional in `K_λ^⊥`. -/
def wB (lam : Fin 3 → F2) (s : Fin 3 → F2) : Module.Dual F2 E2 :=
  (dot3 s).comp ((mulVec33 lam).comp K4B_lm)

@[simp] lemma wP_apply (u : Fin 2 → F2) (a : Fin 4 → F2) (A : E2) :
    wP u a A = ∑ i : Fin 4, a i * (K4P A.val *ᵥ u) i := rfl

@[simp] lemma wB_apply (lam : Fin 3 → F2) (s : Fin 3 → F2) (A : E2) :
    wB lam s A = ∑ i : Fin 3, s i * (K4B A.val *ᵥ lam) i := rfl

/-- The annihilator `K_λ^⊥` of `K_λ = ker(A ↦ A λ)`. -/
def Hlam (lam : Fin 3 → F2) : Submodule F2 (Module.Dual F2 E2) :=
  (LinearMap.ker (evLam lam)).dualAnnihilator

lemma wP_mem_Hlam (lam : Fin 3 → F2) (a : Fin 4 → F2) :
    wP (uOf lam) a ∈ Hlam lam := by
  rw [Hlam, Submodule.mem_dualAnnihilator]
  intro A hA
  have htop : ∀ r : Fin 4, (K4P A.val *ᵥ uOf lam) r = 0 := by
    intro r
    have h := congrFun (LinearMap.mem_ker.mp hA) (row4to7 r)
    simp only [Pi.zero_apply] at h
    rw [evLam_top] at h
    exact h
  simp only [wP_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [htop i, mul_zero]

lemma wB_mem_Hlam (lam : Fin 3 → F2) (s : Fin 3 → F2) :
    wB lam s ∈ Hlam lam := by
  rw [Hlam, Submodule.mem_dualAnnihilator]
  intro A hA
  have hbot : ∀ r : Fin 3, (K4B A.val *ᵥ lam) r = 0 := by
    intro r
    have h := congrFun (LinearMap.mem_ker.mp hA) (row3to7 r)
    simp only [Pi.zero_apply] at h
    rw [evLam_bot] at h
    exact h
  simp only [wB_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [hbot i, mul_zero]

/-- `P^*`: functionals on `K₄` vanishing on `B`. -/
def Pdual : Submodule F2 (Module.Dual F2 E2) := Bsub.dualAnnihilator

/-- `B^*`: functionals on `K₄` vanishing on `P`. -/
def Bdual : Submodule F2 (Module.Dual F2 E2) := Psub.dualAnnihilator

lemma wP_mem_Pdual (u : Fin 2 → F2) (a : Fin 4 → F2) : wP u a ∈ Pdual := by
  rw [Pdual, Submodule.mem_dualAnnihilator]
  intro A hA
  obtain ⟨Y, hY⟩ := LinearMap.mem_range.mp hA
  rw [← hY]
  simp only [wP_apply, embBtrace_val, K4P_embB, Matrix.zero_mulVec, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]

lemma wB_mem_Bdual (lam : Fin 3 → F2) (s : Fin 3 → F2) : wB lam s ∈ Bdual := by
  rw [Bdual, Submodule.mem_dualAnnihilator]
  intro A hA
  obtain ⟨X, hX⟩ := LinearMap.mem_range.mp hA
  rw [← hX]
  simp only [wB_apply, embP_E_val, K4B_embP, Matrix.zero_mulVec, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]

lemma Pdual_inf_Bdual : Pdual ⊓ Bdual = ⊥ := by
  have h : Pdual ⊓ Bdual = (Bsub ⊔ Psub).dualAnnihilator := by
    rw [Pdual, Bdual, ← Submodule.dualAnnihilator_sup_eq]
  rw [h]
  have hsup : Bsub ⊔ Psub = ⊤ := by
    rw [sup_comm]
    exact Psub_sup_Bsub
  rw [hsup, Submodule.dualAnnihilator_top]

/-! ## Splitting functionals on `F₂⁷` -/

/-- Top coordinates of a functional on `F₂⁷`. -/
def tTop (t : Module.Dual F2 (Fin 7 → F2)) : Fin 4 → F2 :=
  fun i => t (Pi.single (row4to7 i) 1)

/-- Bottom coordinates of a functional on `F₂⁷`. -/
def tBot (t : Module.Dual F2 (Fin 7 → F2)) : Fin 3 → F2 :=
  fun j => t (Pi.single (row3to7 j) 1)

lemma row4to7_zero : row4to7 (0 : Fin 4) = (0 : Fin 7) := by
  apply Fin.ext; rfl
lemma row4to7_one : row4to7 (1 : Fin 4) = (1 : Fin 7) := by
  apply Fin.ext; rfl
lemma row4to7_two : row4to7 (2 : Fin 4) = (2 : Fin 7) := by
  apply Fin.ext; rfl
lemma row4to7_three : row4to7 (3 : Fin 4) = (3 : Fin 7) := by
  apply Fin.ext; rfl
lemma row3to7_zero : row3to7 (0 : Fin 3) = (4 : Fin 7) := by
  apply Fin.ext; norm_num [row3to7_val]
lemma row3to7_one : row3to7 (1 : Fin 3) = (5 : Fin 7) := by
  apply Fin.ext; norm_num [row3to7_val]
lemma row3to7_two : row3to7 (2 : Fin 3) = (6 : Fin 7) := by
  apply Fin.ext; norm_num [row3to7_val]

lemma sum_fin7_split (g : Fin 7 → F2) :
    ∑ k : Fin 7, g k = (∑ i : Fin 4, g (row4to7 i)) + ∑ j : Fin 3, g (row3to7 j) := by
  rw [Fin.sum_univ_seven, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [row4to7_zero, row4to7_one, row4to7_two, row4to7_three,
    row3to7_zero, row3to7_one, row3to7_two]
  ring

lemma dual_fin7_split (t : Module.Dual F2 (Fin 7 → F2)) (y : Fin 7 → F2) :
    t y = (∑ i : Fin 4, tTop t i * y (row4to7 i)) +
          (∑ j : Fin 3, tBot t j * y (row3to7 j)) := by
  have hy : y = ∑ k : Fin 7, Pi.single k (y k) := (Finset.univ_sum_single y).symm
  conv_lhs => rw [hy]
  rw [map_sum]
  have hterm : ∀ k : Fin 7, t (Pi.single k (y k)) = t (Pi.single k 1) * y k := by
    intro k
    rw [pi_single_eq_smul_single k (y k), map_smul, smul_eq_mul]
    exact mul_comm _ _
  simp only [hterm]
  rw [sum_fin7_split (fun k => t (Pi.single k 1) * y k)]
  rfl

/-- Every element of `K_λ^⊥` is a sum of a `P`-part and a `B`-part. -/
lemma Hlam_rep (lam : Fin 3 → F2) (w : Module.Dual F2 E2) (hw : w ∈ Hlam lam) :
    ∃ (a : Fin 4 → F2) (s : Fin 3 → F2), w = wP (uOf lam) a + wB lam s := by
  have hw' : w ∈ LinearMap.range (evLam lam).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact hw
  obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hw'
  refine ⟨tTop t, tBot t, ?_⟩
  ext A
  rw [LinearMap.dualMap_apply, LinearMap.add_apply, dual_fin7_split]
  have htop : ∀ i : Fin 4, tTop t i * evLam lam A (row4to7 i) =
      tTop t i * (K4P A.val *ᵥ uOf lam) i := by
    intro i; rw [evLam_top]
  have hbot : ∀ j : Fin 3, tBot t j * evLam lam A (row3to7 j) =
      tBot t j * (K4B A.val *ᵥ lam) j := by
    intro j; rw [evLam_bot]
  simp only [htop, hbot, wP_apply, wB_apply]

/-! ## `P`-side nondegeneracy of `wP` -/

/-- Elementary `4 × 2` matrix with a single `1` in row `r`, column `j`. -/
def E42 (r : Fin 4) (j : Fin 2) : Mat42 :=
  fun i k => if i = r ∧ k = j then 1 else 0

@[simp] lemma E42_mulVec (r : Fin 4) (j : Fin 2) (u : Fin 2 → F2) (i : Fin 4) :
    (E42 r j *ᵥ u) i = if i = r then u j else 0 := by
  simp only [E42, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · by_cases hir : i = r
    · rw [if_pos ⟨hir, rfl⟩, if_pos hir, one_mul]
    · rw [if_neg (fun h => hir h.1), if_neg hir, zero_mul]
  · intro k _ hkj
    have hnot : ¬ (i = r ∧ k = j) := fun h => hkj h.2
    rw [if_neg hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma wP_apply_embP (u : Fin 2 → F2) (a : Fin 4 → F2) (r : Fin 4) (j : Fin 2) :
    wP u a (embP_E (E42 r j)) = a r * u j := by
  simp only [wP_apply, embP_E_val, K4P_embP, E42_mulVec]
  rw [Finset.sum_eq_single r]
  · rw [if_pos rfl]
  · intro i _ hir; rw [if_neg hir, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma dual_apply_eq {f g : Module.Dual F2 E2} (h : f = g) (A : E2) : f A = g A := by
  rw [h]

lemma wP_zero_right (u : Fin 2 → F2) : wP u 0 = 0 := by
  ext A
  simp only [wP_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]

lemma wB_zero_right (lam : Fin 3 → F2) : wB lam 0 = 0 := by
  ext A
  simp only [wB_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]

lemma wP_eq_of_eq_of_ne {u : Fin 2 → F2} (hu : u ≠ 0) {a b : Fin 4 → F2}
    (h : wP u a = wP u b) : a = b := by
  funext r
  have h0 := dual_apply_eq h (embP_E (E42 r 0))
  rw [wP_apply_embP, wP_apply_embP] at h0
  have h1 := dual_apply_eq h (embP_E (E42 r 1))
  rw [wP_apply_embP, wP_apply_embP] at h1
  rcases f2_eq_zero_or_one (u 0) with hu0 | hu0 <;>
    rcases f2_eq_zero_or_one (u 1) with hu1 | hu1
  · exfalso; apply hu; funext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hu0, hu1, Pi.zero_apply]
  · simp only [hu1, mul_one] at h1; exact h1
  · simp only [hu0, mul_one] at h0; exact h0
  · simp only [hu0, mul_one] at h0; exact h0

lemma wP_eq_zero_of_ne {u : Fin 2 → F2} (hu : u ≠ 0) {a : Fin 4 → F2}
    (h : wP u a = 0) : a = 0 := by
  have h0 : wP u a = wP u 0 := by
    rw [h, wP_zero_right]
  exact wP_eq_of_eq_of_ne hu h0

lemma wP_eq_wP_imp_u_eq {u v : Fin 2 → F2} (hu : u ≠ 0) (hv : v ≠ 0)
    {a b : Fin 4 → F2} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : wP u a = wP v b) : u = v := by
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp ha
  have hr0' : a r0 ≠ 0 := by simpa only [Pi.zero_apply] using hr0
  have ha1 : a r0 = 1 := f2_eq_one_of_ne_zero hr0'
  have hu_eq : ∀ j : Fin 2, u j = b r0 * v j := by
    intro j
    have h0 := dual_apply_eq h (embP_E (E42 r0 j))
    rw [wP_apply_embP, wP_apply_embP, ha1] at h0
    simpa only [one_mul] using h0
  have hb1 : b r0 = 1 := by
    rcases f2_eq_zero_or_one (b r0) with h0 | h1
    · exfalso; apply hu; funext j
      rw [hu_eq j, h0]
      simp only [zero_mul, Pi.zero_apply]
    · exact h1
  funext j
  rw [hu_eq j, hb1, one_mul]

/-! ## Pairing and rank-one lemmas -/

/-- The trace-type pairing `∑ M i j * Y i j` on `M₃(F₂)`. -/
def pair33 (M Y : Mat33) : F2 := ∑ i : Fin 3, ∑ j : Fin 3, M i j * Y i j

lemma pair33_add_left (M₁ M₂ Y : Mat33) :
    pair33 (M₁ + M₂) Y = pair33 M₁ Y + pair33 M₂ Y := by
  simp only [pair33, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma pair33_add_right (M Y₁ Y₂ : Mat33) :
    pair33 M (Y₁ + Y₂) = pair33 M Y₁ + pair33 M Y₂ := by
  simp only [pair33, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma sum_mul_single3 (M : Mat33) (i j : Fin 3) (c : F2) :
    ∑ a : Fin 3, ∑ b : Fin 3, M a b * (Matrix.single i j c) a b = M i j * c := by
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro b _ hbj
      have hnot : ¬ (i = i ∧ j = b) := fun h => hbj h.2.symm
      rw [if_neg hnot, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    have hnot : ¬ (i = a ∧ j = b) := fun h => hai h.1.symm
    rw [if_neg hnot, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma pair33_single (M : Mat33) (i j : Fin 3) (c : F2) :
    pair33 M (Matrix.single i j c) = M i j * c :=
  sum_mul_single3 M i j c

/-- A matrix orthogonal to all traceless matrices is scalar. -/
lemma eq_scalar_of_pair33_sl_zero (M : Mat33)
    (h : ∀ Y : Mat33, Matrix.trace Y = 0 → pair33 M Y = 0) :
    ∃ c : F2, ∀ i j : Fin 3, M i j = if i = j then c else 0 := by
  have hoff : ∀ i j : Fin 3, i ≠ j → M i j = 0 := by
    intro i j hij
    have hY : Matrix.trace (Matrix.single i j (1 : F2)) = 0 :=
      Matrix.trace_single_eq_of_ne i j (1 : F2) hij
    have hh := h _ hY
    rw [pair33_single] at hh
    simpa using hh
  have h01 : M 0 0 = M 1 1 := by
    let Y : Mat33 := Matrix.single 0 0 (1 : F2) + Matrix.single 1 1 (1 : F2)
    have hY : Matrix.trace Y = 0 := by
      simp only [Y, Matrix.trace_add, Matrix.trace_single_eq_same]
      exact f2_add_self 1
    have hh := h Y hY
    rw [pair33_add_right, pair33_single, pair33_single] at hh
    simp only [mul_one] at hh
    exact f2_eq_of_add_eq_zero hh
  have h02 : M 0 0 = M 2 2 := by
    let Y : Mat33 := Matrix.single 0 0 (1 : F2) + Matrix.single 2 2 (1 : F2)
    have hY : Matrix.trace Y = 0 := by
      simp only [Y, Matrix.trace_add, Matrix.trace_single_eq_same]
      exact f2_add_self 1
    have hh := h Y hY
    rw [pair33_add_right, pair33_single, pair33_single] at hh
    simp only [mul_one] at hh
    exact f2_eq_of_add_eq_zero hh
  have hdiag : ∀ i : Fin 3, M i i = M 0 0 := by
    intro i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm
  refine ⟨M 0 0, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact hdiag i
  · rw [if_neg hij]
    exact hoff i j hij

lemma vecMulVec_eq_scalar_imp {lam s : Fin 3 → F2} (hlam : lam ≠ 0) {c : F2}
    (h : ∀ i j : Fin 3, s i * lam j = if i = j then c else 0) :
    s = 0 ∧ c = 0 := by
  have hc0 : c = 0 := by
    rcases f2_eq_zero_or_one c with hc | hc
    · exact hc
    · exfalso
      have hdiag : ∀ i : Fin 3, s i = 1 ∧ lam i = 1 := by
        intro i
        have hii := h i i
        rw [if_pos rfl, hc] at hii
        rcases f2_eq_zero_or_one (s i) with hs | hs <;>
          rcases f2_eq_zero_or_one (lam i) with hl | hl
        · rw [hs, hl] at hii; exact absurd hii (by norm_num)
        · rw [hs, hl] at hii; exact absurd hii (by norm_num)
        · rw [hs, hl] at hii; exact absurd hii (by norm_num)
        · exact ⟨hs, hl⟩
      have h01 := h 0 1
      have hne01 : (0 : Fin 3) ≠ 1 := by norm_num
      rw [if_neg hne01, (hdiag 0).1, (hdiag 1).2] at h01
      exact absurd h01 (by norm_num)
  have hs : s = 0 := by
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 3, lam j0 ≠ 0 := Function.ne_iff.mp hlam
    have hj01 : lam j0 = 1 := f2_eq_one_of_ne_zero hj0
    funext i
    have hii := h i j0
    rw [hc0, hj01, mul_one] at hii
    by_cases hij : i = j0
    · rw [if_pos hij] at hii; exact hii
    · rw [if_neg hij] at hii; exact hii
  exact ⟨hs, hc0⟩

lemma f2_pair_eq_zero {lam mu : Fin 3 → F2}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hne : lam ≠ mu) {a b : F2}
    (h : ∀ j : Fin 3, a * lam j + b * mu j = 0) : a = 0 ∧ b = 0 := by
  rcases f2_eq_zero_or_one a with ha | ha <;> rcases f2_eq_zero_or_one b with hb | hb
  · rw [ha, hb]; exact ⟨rfl, rfl⟩
  · exfalso; apply hmu
    funext j
    have hj := h j
    rw [ha, hb] at hj
    simpa using hj
  · exfalso; apply hlam
    funext j
    have hj := h j
    rw [ha, hb] at hj
    simpa using hj
  · exfalso; apply hne
    funext j
    have hj := h j
    rw [ha, hb] at hj
    exact f2_eq_of_add_eq_zero (by simpa only [one_mul] using hj)

lemma vecMulVec_add_scalar_imp {lam mu s s' : Fin 3 → F2} {c : F2}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hne : lam ≠ mu)
    (h : ∀ i j : Fin 3, s i * lam j + s' i * mu j = if i = j then c else 0) :
    s = 0 ∧ s' = 0 := by
  have hc0 : c = 0 := by
    rcases f2_eq_zero_or_one c with hc | hc
    · exact hc
    · exfalso
      have hmem : ∀ i : Fin 3,
          Pi.single i (1 : F2) ∈ Submodule.span F2 ({lam, mu} : Set (Fin 3 → F2)) := by
        intro i
        rw [Submodule.mem_span_pair]
        refine ⟨s i, s' i, ?_⟩
        funext j
        have hij := h i j
        rw [hc] at hij
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.add_apply]
        rw [hij]
        by_cases hcase : i = j
        · rw [if_pos hcase, if_pos hcase.symm]
        · rw [if_neg hcase, if_neg (fun hji : j = i => hcase hji.symm)]
      have htop : Submodule.span F2 ({lam, mu} : Set (Fin 3 → F2)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hxsum : x = ∑ i : Fin 3, x i • Pi.single i (1 : F2) := by
          conv_lhs => rw [← Finset.univ_sum_single x]
          apply Finset.sum_congr rfl
          intro i _
          exact pi_single_eq_smul_single i (x i)
        rw [hxsum]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) (hmem i))
      have hcard : ({lam, mu} : Set (Fin 3 → F2)).toFinset.card ≤ 2 := by
        have hsub : ({lam, mu} : Set (Fin 3 → F2)).toFinset ⊆
            ({lam} : Finset (Fin 3 → F2)) ∪ {mu} := by
          intro x hx
          rw [Set.mem_toFinset] at hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          simp only [Finset.mem_union, Finset.mem_singleton]
          exact hx
        refine le_trans (Finset.card_le_card hsub) ?_
        have h := Finset.card_union_le ({lam} : Finset (Fin 3 → F2)) {mu}
        simp only [Finset.card_singleton] at h
        exact le_trans h (by norm_num)
      have hle2 : Module.finrank F2 (Submodule.span F2 ({lam, mu} : Set (Fin 3 → F2))) ≤ 2 :=
        le_trans (finrank_span_le_card _) hcard
      rw [htop, finrank_top, Module.finrank_fin_fun] at hle2
      exact absurd hle2 (by norm_num)
  have hzero : ∀ i j : Fin 3, s i * lam j + s' i * mu j = 0 := by
    intro i j
    have hij := h i j
    rw [hc0] at hij
    by_cases hcase : i = j
    · rw [if_pos hcase] at hij; exact hij
    · rw [if_neg hcase] at hij; exact hij
  have hs : s = 0 := by
    funext i
    exact (f2_pair_eq_zero hlam hmu hne (fun j => hzero i j)).1
  have hs' : s' = 0 := by
    funext i
    exact (f2_pair_eq_zero hlam hmu hne (fun j => hzero i j)).2
  exact ⟨hs, hs'⟩

/-- `wB` evaluation on an embedded traceless matrix is the trace pairing. -/
lemma wB_apply_embB (lam : Fin 3 → F2) (s : Fin 3 → F2) (Y : traceZero) :
    wB lam s (embBtrace Y) = pair33 (Matrix.vecMulVec s lam) Y.val := by
  simp only [wB_apply, embBtrace_val, K4B_embB, pair33, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma wB_eq_zero_of_ne {lam : Fin 3 → F2} (hlam : lam ≠ 0) {s : Fin 3 → F2}
    (h : wB lam s = 0) : s = 0 := by
  have hpair : ∀ Y : Mat33, Matrix.trace Y = 0 →
      pair33 (Matrix.vecMulVec s lam) Y = 0 := by
    intro Y hY
    have hh : wB lam s (embBtrace ⟨Y, hY⟩) = 0 := by
      rw [h]
      simp only [LinearMap.zero_apply]
    rw [wB_apply_embB] at hh
    exact hh
  obtain ⟨c, hc⟩ := eq_scalar_of_pair33_sl_zero (Matrix.vecMulVec s lam) hpair
  have hmat : ∀ i j : Fin 3, s i * lam j = if i = j then c else 0 := by
    intro i j
    have := hc i j
    simpa only [Matrix.vecMulVec_apply] using this
  exact (vecMulVec_eq_scalar_imp hlam hmat).1

lemma wB_eq_wB_imp {lam mu s s' : Fin 3 → F2}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hne : lam ≠ mu)
    (h : wB lam s = wB mu s') : s = 0 ∧ s' = 0 := by
  have hpair : ∀ Y : Mat33, Matrix.trace Y = 0 →
      pair33 (Matrix.vecMulVec s lam + Matrix.vecMulVec s' mu) Y = 0 := by
    intro Y hY
    rw [pair33_add_left]
    have h1 : pair33 (Matrix.vecMulVec s lam) Y = wB lam s (embBtrace ⟨Y, hY⟩) :=
      (wB_apply_embB lam s ⟨Y, hY⟩).symm
    have h2 : pair33 (Matrix.vecMulVec s' mu) Y = wB mu s' (embBtrace ⟨Y, hY⟩) :=
      (wB_apply_embB mu s' ⟨Y, hY⟩).symm
    rw [h1, h2, h]
    exact f2_add_self _
  obtain ⟨c, hc⟩ :=
    eq_scalar_of_pair33_sl_zero (Matrix.vecMulVec s lam + Matrix.vecMulVec s' mu) hpair
  have hmat : ∀ i j : Fin 3, s i * lam j + s' i * mu j = if i = j then c else 0 := by
    intro i j
    have := hc i j
    simpa only [Matrix.add_apply, Matrix.vecMulVec_apply] using this
  exact vecMulVec_add_scalar_imp hlam hmu hne hmat

/-! ## The seven hyperplanes and the incidence count -/

lemma f2mod_add_self {M : Type*} [AddCommGroup M] [Module F2 M] (x : M) : x + x = 0 := by
  have hone : (1 : F2) + 1 = 2 := by ring
  have h2 : (2 : F2) = 0 := by
    rw [← hone]
    exact f2_add_self 1
  calc x + x = (2 : F2) • x := (two_smul F2 x).symm
    _ = (0 : F2) • x := by rw [h2]
    _ = 0 := zero_smul F2 x

lemma f2mod_eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module F2 M] {a b : M}
    (h : a + b = 0) : a = b := by
  have := congrArg (fun x => x + b) h
  simpa only [add_assoc, f2mod_add_self, add_zero, zero_add] using this

lemma f2mod_cross_eq {M : Type*} [AddCommGroup M] [Module F2 M] {a b c d : M}
    (h : a + b = c + d) : a + c = b + d := by
  have h' := congrArg (fun x => x + (c + b)) h
  have hl : (a + b) + (c + b) = a + c := by
    calc (a + b) + (c + b) = (a + c) + (b + b) := by abel
      _ = (a + c) + 0 := by rw [f2mod_add_self b]
      _ = a + c := by rw [add_zero]
  have hr : (c + d) + (c + b) = b + d := by
    calc (c + d) + (c + b) = (c + c) + (d + b) := by abel
      _ = 0 + (d + b) := by rw [f2mod_add_self c]
      _ = b + d := by rw [zero_add, add_comm]
  rw [hl, hr] at h'
  exact h'

@[simp] lemma fin3_two_eq : (⟨2, by norm_num⟩ : Fin 3) = 2 := by
  apply Fin.ext
  norm_num

lemma fin3_fun_ext {a b : Fin 3 → F2}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i
  fin_cases i
  · simpa only [Fin.zero_eta] using h0
  · simpa only [Fin.mk_one] using h1
  · simpa only [fin3_two_eq] using h2

lemma uOf_lam7_six : uOf (lam7 6) = 0 := by
  funext j
  fin_cases j
  · simp only [Fin.zero_eta, uOf_apply_zero, Pi.zero_apply]
    norm_num [lam7]
  · simp only [Fin.mk_one, uOf_apply_one, Pi.zero_apply]
    norm_num [lam7]

lemma lam7_injective : Function.Injective lam7 := by
  intro j k h
  fin_cases j <;> fin_cases k <;> simp_all [lam7]

lemma uOf_eq_disj {a b c : Fin 3 → F2}
    (ha : uOf a = uOf b) (hb : uOf a = uOf c) :
    a = b ∨ a = c ∨ b = c := by
  have a1b1 : a 1 = b 1 := by
    rw [← uOf_apply_zero a, ← uOf_apply_zero b, ha]
  have a2b2 : a 2 = b 2 := by
    rw [← uOf_apply_one a, ← uOf_apply_one b, ha]
  have a1c1 : a 1 = c 1 := by
    rw [← uOf_apply_zero a, ← uOf_apply_zero c, hb]
  have a2c2 : a 2 = c 2 := by
    rw [← uOf_apply_one a, ← uOf_apply_one c, hb]
  have eq_ab : a 0 = b 0 → a = b := fun h0 => fin3_fun_ext h0 a1b1 a2b2
  have eq_ac : a 0 = c 0 → a = c := fun h0 => fin3_fun_ext h0 a1c1 a2c2
  have eq_bc : b 0 = c 0 → b = c := by
    intro h0
    have b1c1 : b 1 = c 1 := by rw [← a1b1, a1c1]
    have b2c2 : b 2 = c 2 := by rw [← a2b2, a2c2]
    exact fin3_fun_ext h0 b1c1 b2c2
  rcases f2_eq_zero_or_one (a 0) with ha0 | ha0 <;>
    rcases f2_eq_zero_or_one (b 0) with hb0 | hb0 <;>
    rcases f2_eq_zero_or_one (c 0) with hc0 | hc0
  · exact Or.inl (eq_ab (by rw [ha0, hb0]))
  · exact Or.inl (eq_ab (by rw [ha0, hb0]))
  · exact Or.inr (Or.inl (eq_ac (by rw [ha0, hc0])))
  · exact Or.inr (Or.inr (eq_bc (by rw [hb0, hc0])))
  · exact Or.inr (Or.inr (eq_bc (by rw [hb0, hc0])))
  · exact Or.inr (Or.inl (eq_ac (by rw [ha0, hc0])))
  · exact Or.inl (eq_ab (by rw [ha0, hb0]))
  · exact Or.inl (eq_ab (by rw [ha0, hb0]))

lemma uOf_lam7_fiber_card_le_two (u0 : Fin 2 → F2) :
    (Finset.univ.filter (fun k : Fin 7 => uOf (lam7 k) = u0)).card ≤ 2 := by
  classical
  by_contra hle
  have h2 : 2 < (Finset.univ.filter (fun k : Fin 7 => uOf (lam7 k) = u0)).card :=
    Nat.lt_of_not_ge hle
  rw [Finset.two_lt_card_iff] at h2
  obtain ⟨k1, k2, k3, hk1, hk2, hk3, h12, h13, h23⟩ := h2
  rw [Finset.mem_filter] at hk1 hk2 hk3
  have h1 : uOf (lam7 k1) = uOf (lam7 k2) := by rw [hk1.2, hk2.2]
  have h2' : uOf (lam7 k1) = uOf (lam7 k3) := by rw [hk1.2, hk3.2]
  rcases uOf_eq_disj h1 h2' with heq | heq | heq
  · exact h12 (lam7_injective heq)
  · exact h13 (lam7_injective heq)
  · exact h23 (lam7_injective heq)

lemma wP_zero_u (a : Fin 4 → F2) : wP 0 a = 0 := by
  ext A
  simp only [wP_apply, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    LinearMap.zero_apply]

lemma Hlam_six_le_Bdual : Hlam (lam7 6) ≤ Bdual := by
  intro w hw
  obtain ⟨a, s, rfl⟩ := Hlam_rep (lam7 6) w hw
  have hp0 : wP (uOf (lam7 6)) a = 0 := by
    rw [uOf_lam7_six]
    exact wP_zero_u a
  simpa only [hp0, zero_add] using wB_mem_Bdual (lam7 6) s

lemma Hlam_inter_le_Pdual {j k : Fin 7} (hjk : j ≠ k) :
    Hlam (lam7 j) ⊓ Hlam (lam7 k) ≤ Pdual := by
  intro w hw
  rw [Submodule.mem_inf] at hw
  obtain ⟨a1, s1, h1⟩ := Hlam_rep (lam7 j) w hw.1
  obtain ⟨a2, s2, h2⟩ := Hlam_rep (lam7 k) w hw.2
  have hP1 : wP (uOf (lam7 j)) a1 ∈ Pdual := wP_mem_Pdual _ _
  have hP2 : wP (uOf (lam7 k)) a2 ∈ Pdual := wP_mem_Pdual _ _
  have hB1 : wB (lam7 j) s1 ∈ Bdual := wB_mem_Bdual _ _
  have hB2 : wB (lam7 k) s2 ∈ Bdual := wB_mem_Bdual _ _
  have heq : wP (uOf (lam7 j)) a1 + wB (lam7 j) s1 =
      wP (uOf (lam7 k)) a2 + wB (lam7 k) s2 := by rw [← h1, ← h2]
  have hswap : wP (uOf (lam7 j)) a1 + wP (uOf (lam7 k)) a2 =
      wB (lam7 j) s1 + wB (lam7 k) s2 := f2mod_cross_eq heq
  have hcommon_mem : wP (uOf (lam7 j)) a1 + wP (uOf (lam7 k)) a2 ∈ Pdual ⊓ Bdual := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact Pdual.add_mem hP1 hP2
    · rw [hswap]
      exact Bdual.add_mem hB1 hB2
  rw [Pdual_inf_Bdual] at hcommon_mem
  have hcommon_zero : wP (uOf (lam7 j)) a1 + wP (uOf (lam7 k)) a2 = 0 := by
    rw [Submodule.mem_bot] at hcommon_mem
    exact hcommon_mem
  have hsum : wB (lam7 j) s1 + wB (lam7 k) s2 = 0 := by
    rw [← hswap]
    exact hcommon_zero
  have hWeq : wB (lam7 j) s1 = wB (lam7 k) s2 := f2mod_eq_of_add_eq_zero hsum
  have hBres := wB_eq_wB_imp (lam7_ne_zero j) (lam7_ne_zero k)
    (fun h => hjk (lam7_injective h)) hWeq
  have hs1 : s1 = 0 := hBres.1
  have hwP : w = wP (uOf (lam7 j)) a1 := by
    rw [h1, hs1, wB_zero_right, add_zero]
  rw [hwP]
  exact hP1

lemma Hlam_Pdual_eq_wP {k : Fin 7} {w : Module.Dual F2 E2}
    (hP : w ∈ Pdual) (hk : w ∈ Hlam (lam7 k)) :
    ∃ a : Fin 4 → F2, w = wP (uOf (lam7 k)) a := by
  obtain ⟨a, s, hw⟩ := Hlam_rep (lam7 k) w hk
  have hPp : wP (uOf (lam7 k)) a ∈ Pdual := wP_mem_Pdual _ _
  have hBs : wB (lam7 k) s ∈ Bdual := wB_mem_Bdual _ _
  have hsub : wB (lam7 k) s = w - wP (uOf (lam7 k)) a := by
    rw [hw]
    abel
  have hmemP : wB (lam7 k) s ∈ Pdual := by
    rw [hsub]
    exact Submodule.sub_mem Pdual hP hPp
  have hmem : wB (lam7 k) s ∈ Pdual ⊓ Bdual := Submodule.mem_inf.mpr ⟨hmemP, hBs⟩
  rw [Pdual_inf_Bdual] at hmem
  have hzero : wB (lam7 k) s = 0 := by
    rw [Submodule.mem_bot] at hmem
    exact hmem
  have hs : s = 0 := wB_eq_zero_of_ne (lam7_ne_zero k) hzero
  refine ⟨a, ?_⟩
  rw [hw, hs, wB_zero_right, add_zero]

lemma Pdual_Hlam_eq {w : Module.Dual F2 E2} (hP : w ∈ Pdual) (hw : w ≠ 0)
    {j k : Fin 7} (hj : w ∈ Hlam (lam7 j)) (hk : w ∈ Hlam (lam7 k)) :
    uOf (lam7 j) = uOf (lam7 k) := by
  obtain ⟨a1, ha1⟩ := Hlam_Pdual_eq_wP hP hj
  obtain ⟨a2, ha2⟩ := Hlam_Pdual_eq_wP hP hk
  have ha1ne : a1 ≠ 0 := by
    intro h0
    apply hw
    rw [ha1, h0]
    exact wP_zero_right _
  have ha2ne : a2 ≠ 0 := by
    intro h0
    apply hw
    rw [ha2, h0]
    exact wP_zero_right _
  have hu1 : uOf (lam7 j) ≠ 0 := by
    intro h0
    apply hw
    rw [ha1, h0]
    exact wP_zero_u a1
  have hu2 : uOf (lam7 k) ≠ 0 := by
    intro h0
    apply hw
    rw [ha2, h0]
    exact wP_zero_u a2
  apply wP_eq_wP_imp_u_eq hu1 hu2 ha1ne ha2ne
  rw [← ha1, ← ha2]

lemma Hlam_Pdual_card_le_two {w : Module.Dual F2 E2} (hP : w ∈ Pdual) (hw : w ≠ 0) :
    (Finset.univ.filter (fun k : Fin 7 => w ∈ Hlam (lam7 k))).card ≤ 2 := by
  classical
  by_contra hle
  have h2 : 2 < (Finset.univ.filter (fun k : Fin 7 => w ∈ Hlam (lam7 k))).card :=
    Nat.lt_of_not_ge hle
  rw [Finset.two_lt_card_iff] at h2
  obtain ⟨k1, k2, k3, hk1, hk2, hk3, h12, h13, h23⟩ := h2
  rw [Finset.mem_filter] at hk1 hk2 hk3
  have h1 := Pdual_Hlam_eq hP hw hk1.2 hk2.2
  have h2' := Pdual_Hlam_eq hP hw hk1.2 hk3.2
  rcases uOf_eq_disj h1 h2' with heq | heq | heq
  · exact h12 (lam7_injective heq)
  · exact h13 (lam7_injective heq)
  · exact h23 (lam7_injective heq)

lemma Hlam_notPdual_card_le_one {w : Module.Dual F2 E2} (hP : w ∉ Pdual) :
    (Finset.univ.filter (fun k : Fin 7 => w ∈ Hlam (lam7 k))).card ≤ 1 := by
  classical
  by_contra hle
  have h1 : 1 < (Finset.univ.filter (fun k : Fin 7 => w ∈ Hlam (lam7 k))).card :=
    Nat.lt_of_not_ge hle
  rw [Finset.one_lt_card_iff] at h1
  obtain ⟨k1, k2, hk1, hk2, hne⟩ := h1
  rw [Finset.mem_filter] at hk1 hk2
  have hmem : w ∈ Hlam (lam7 k1) ⊓ Hlam (lam7 k2) :=
    Submodule.mem_inf.mpr ⟨hk1.2, hk2.2⟩
  exact hP (Hlam_inter_le_Pdual (j := k1) (k := k2) hne hmem)

lemma rank_le_two_of_mulVec_eq_zero {A : Mat73 F2} {lam : Fin 3 → F2}
    (hlam : lam ≠ 0) (h : A.mulVec lam = 0) : A.rank ≤ 2 := by
  have hmem : lam ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact h
  have hne : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    have hmem' : lam ∈ (⊥ : Submodule F2 (Fin 3 → F2)) := by
      rw [← hbot]
      exact hmem
    rw [Submodule.mem_bot] at hmem'
    exact hlam hmem'
  have hle1 : 1 ≤ Module.finrank F2 (LinearMap.ker A.mulVecLin) := by
    rw [Submodule.one_le_finrank_iff]
    exact hne
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  rw [← Matrix.finrank_range_mulVecLin]
  linarith

lemma rank_le_two_of_mem_ker_evLam {k : Fin 7} {A : E2}
    (hA : A ∈ LinearMap.ker (evLam (lam7 k))) : A.val.rank ≤ 2 := by
  have h := LinearMap.mem_ker.mp hA
  exact rank_le_two_of_mulVec_eq_zero (lam7_ne_zero k) h

/-! ## `thm:a4-s0` over `𝔽₂` -/

theorem statement_thm_a4_s0_F2 : Statement_thm_a4_s0 (K := ZMod 2) := by
  classical
  intro T hTcont hcodim
  by_contra hno
  have havoid : ∀ A ∈ T, 3 ≤ A.rank := by
    intro A hA
    have hnot : ¬ A.rank ≤ 2 := fun hle => hno ⟨A, hA, hle⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
  have hTne : (T : Set (Mat73 F2)).Nonempty := by
    by_contra hne
    have hbot : T = ⊥ := by
      by_contra hb
      exact hne ((AffineSubspace.nonempty_iff_ne_bot T).mpr hb)
    unfold AffCodim at hcodim
    rw [hbot, AffineSubspace.direction_bot, finrank_bot, Nat.sub_zero] at hcodim
    have h16 : Module.finrank F2 (paperK4 (K := F2)) = 16 := by
      change Module.finrank F2 (ZpdAffineRankA4.K4 (K := F2)) = 16
      exact ZpdAffineRankA4.finrank_K4 (K := F2)
    rw [h16] at hcodim
    norm_num at hcodim
  obtain ⟨p, hpT⟩ := hTne
  have h16 : Module.finrank F2 E2 = 16 := by
    change Module.finrank F2 (ZpdAffineRankA4.K4 (K := F2)) = 16
    exact ZpdAffineRankA4.finrank_K4 (K := F2)
  have hDle : T.direction ≤ paperK4 (K := F2) := by
    intro d hd
    have hsum : d +ᵥ p ∈ T := AffineSubspace.vadd_mem_of_mem_direction hd hpT
    rw [vadd_eq_add] at hsum
    have hdpK : d + p ∈ paperK4 (K := F2) := hTcont (d + p) hsum
    have hdK : (d + p) - p ∈ paperK4 (K := F2) :=
      Submodule.sub_mem (paperK4 (K := F2)) hdpK (hTcont p hpT)
    have hdp : (d + p) - p = d := by abel
    rwa [hdp] at hdK
  let D0 : Submodule F2 E2 := T.direction.comap E2.subtype
  have hD0fin : Module.finrank F2 D0 = Module.finrank F2 T.direction := by
    let e : D0 ≃ₗ[F2] T.direction := {
      toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun y => ⟨⟨y.1, hDle y.2⟩, y.2⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
    exact e.finrank_eq
  have hDdim : Module.finrank F2 T.direction = 13 := by
    unfold AffCodim at hcodim
    rw [h16] at hcodim
    have hle : Module.finrank F2 T.direction ≤ 16 := by
      have hmono : Module.finrank F2 T.direction ≤ Module.finrank F2 E2 :=
        Submodule.finrank_mono hDle
      rwa [h16] at hmono
    have h' : 16 = 3 + Module.finrank F2 T.direction := (Nat.sub_eq_iff_eq_add hle).mp hcodim
    linarith
  let W : Submodule F2 (Module.Dual F2 E2) := D0.dualAnnihilator
  have hWfin : Module.finrank F2 W = 3 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := F2) (V := E2) D0
    change Module.finrank F2 D0 + Module.finrank F2 D0.dualAnnihilator = Module.finrank F2 E2 at h
    rw [hD0fin, hDdim, h16] at h
    linarith
  let pE : E2 := ⟨p, hTcont p hpT⟩
  have hmemT : ∀ A : E2, A.val ∈ T ↔ A - pE ∈ D0 := by
    intro A
    constructor
    · intro hAT
      have hdir : A.val - p ∈ T.direction := by
        have h := (AffineSubspace.vsub_right_mem_direction_iff_mem hpT A.val).mpr hAT
        rwa [vsub_eq_sub] at h
      change A.val - p ∈ T.direction
      exact hdir
    · intro hAD
      have hdir : A.val - p ∈ T.direction := hAD
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hpT A.val, vsub_eq_sub]
      exact hdir
  have h0notT : (0 : Mat73 F2) ∉ T := by
    intro h0
    have h := havoid 0 h0
    rw [Matrix.rank_zero] at h
    norm_num at h
  have hpE_not_D0 : pE ∉ D0 := by
    intro hpD
    have hdir : p ∈ T.direction := by
      simpa only [D0, Submodule.mem_comap, pE, Submodule.coe_subtype] using hpD
    have hv : p +ᵥ p ∈ T := AffineSubspace.vadd_mem_of_mem_direction hdir hpT
    have hzero : p +ᵥ p = (0 : Mat73 F2) := by
      rw [vadd_eq_add]
      ext i j
      simp only [Matrix.add_apply, Pi.zero_apply]
      exact f2_add_self _
    rw [hzero] at hv
    exact h0notT hv
  obtain ⟨f0, hf0ne, hf0ker⟩ := Submodule.exists_le_ker_of_notMem (K := F2) hpE_not_D0
  have hf0W : f0 ∈ W := by
    change f0 ∈ D0.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    exact LinearMap.mem_ker.mp (hf0ker hx)
  have hf0val : f0 pE = 1 := f2_eq_one_of_ne_zero hf0ne
  let c : W →ₗ[F2] F2 := {
    toFun := fun w => (w : Module.Dual F2 E2) pE
    map_add' := by
      intro w1 w2
      simp only [Submodule.coe_add, LinearMap.add_apply]
    map_smul' := by
      intro a w
      simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h := LinearMap.ext_iff.mp hc0 ⟨f0, hf0W⟩
    have h2 : c ⟨f0, hf0W⟩ = 0 := by simpa only [LinearMap.zero_apply] using h
    change f0 pE = 0 at h2
    rw [hf0val] at h2
    norm_num at h2
  have hker_fin : Module.finrank F2 (LinearMap.ker c) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := F2) (V₁ := W) hc_ne
    rw [hWfin] at h
    linarith
  haveI : Module.Free F2 W := Module.Free.of_divisionRing F2 W
  let eW : Module.Basis (Fin 3) F2 W := Module.finBasisOfFinrankEq F2 W hWfin
  letI : Fintype W := Fintype.ofEquiv (Fin 3 → F2) eW.equivFun.toEquiv.symm
  let Xf : Finset W := Finset.univ.filter (fun w : W => c w = 1)
  let Kf : Finset W := Finset.univ.filter (fun w : W => c w = 0)
  have hWcard : Fintype.card W = 8 := by
    have hc := Fintype.card_congr eW.equivFun.toEquiv.symm
    rw [← hc, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  let w0W : W := ⟨f0, hf0W⟩
  have hcw0 : c w0W = 1 := by
    change f0 pE = 1
    exact hf0val
  have hXeq : Xf = Kf.image (fun w : W => w + w0W) := by
    ext w
    constructor
    · intro hw
      have hw1 : c w = 1 := by
        simpa only [Xf, Finset.mem_filter, Finset.mem_univ, true_and] using hw
      rw [Finset.mem_image]
      refine ⟨w + w0W, ?_, ?_⟩
      · simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_add, hw1, hcw0, f2_add_self]
      · rw [add_assoc, f2mod_add_self w0W, add_zero]
    · intro hw
      rw [Finset.mem_image] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Xf, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hu, hcw0, zero_add]
  have hinj : Function.Injective (fun w : W => w + w0W) := by
    intro u v h
    have h' := congrArg (fun x => x + w0W) h
    calc u = u + w0W + w0W := by rw [add_assoc, f2mod_add_self w0W, add_zero]
      _ = v + w0W + w0W := h'
      _ = v := by rw [add_assoc, f2mod_add_self w0W, add_zero]
  have hXK : Xf.card = Kf.card := by
    rw [hXeq, Finset.card_image_of_injective _ hinj]
  have hdisj : Disjoint Xf Kf := by
    rw [Finset.disjoint_left]
    intro w hwX hwK
    have h1 : c w = 1 := by
      simpa only [Xf, Finset.mem_filter, Finset.mem_univ, true_and] using hwX
    have h0 : c w = 0 := by
      simpa only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] using hwK
    rw [h1] at h0
    norm_num at h0
  have hunion : Xf ∪ Kf = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Xf, Kf]
    constructor
    · intro _; trivial
    · intro _
      rcases f2_eq_zero_or_one (c w) with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hsum8 : Xf.card + Kf.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hWcard]
  have hXcard : Xf.card = 4 := by linarith
  have hkcard : Kf.card = 4 := by linarith
  have h_nonempty : ∀ k : Fin 7,
      ∃ w : W, c w = 1 ∧ (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) := by
    intro k
    let Kk : Submodule F2 E2 := LinearMap.ker (evLam (lam7 k))
    have hpE_not_sup : pE ∉ D0 ⊔ Kk := by
      intro hp
      rcases Submodule.mem_sup.mp hp with ⟨d, hdD, q, hqK, hdq⟩
      have hqT : q.val ∈ T := by
        rw [hmemT q]
        have hqeq : q = pE - d := by
          rw [← hdq]
          abel
        rw [hqeq]
        have hsub : (pE - d) - pE = -d := by abel
        rw [hsub]
        exact Submodule.neg_mem D0 hdD
      have hqrank : q.val.rank ≤ 2 := rank_le_two_of_mem_ker_evLam hqK
      have hq3 : 3 ≤ q.val.rank := havoid q.val hqT
      exact (by norm_num : ¬ (3 : ℕ) ≤ 2) (le_trans hq3 hqrank)
    obtain ⟨f, hfne, hfker⟩ := Submodule.exists_le_ker_of_notMem (K := F2) hpE_not_sup
    have hfW : f ∈ W := by
      change f ∈ D0.dualAnnihilator
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact LinearMap.mem_ker.mp (hfker (show x ∈ D0 ⊔ Kk from
        Submodule.mem_sup.mpr ⟨x, hx, 0, Kk.zero_mem, add_zero x⟩))
    have hfH : f ∈ Hlam (lam7 k) := by
      rw [Hlam, Submodule.mem_dualAnnihilator]
      intro A hA
      have hA' : A ∈ D0 ⊔ Kk :=
        Submodule.mem_sup.mpr ⟨0, D0.zero_mem, A, hA, zero_add A⟩
      exact LinearMap.mem_ker.mp (hfker hA')
    refine ⟨⟨f, hfW⟩, ?_, hfH⟩
    exact f2_eq_one_of_ne_zero hfne
  let n : W → ℕ := fun w =>
    (Finset.univ.filter (fun k : Fin 7 => (w : Module.Dual F2 E2) ∈ Hlam (lam7 k))).card
  have hresh : ∀ w : W, n w =
      ∑ k : Fin 7, (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) := by
    intro w
    exact Finset.card_filter (fun k : Fin 7 => (w : Module.Dual F2 E2) ∈ Hlam (lam7 k))
      Finset.univ
  have h_lower : 7 ≤ ∑ w ∈ Xf, n w := by
    have h1 : ∑ w ∈ Xf, n w =
        ∑ k : Fin 7, ∑ w ∈ Xf,
          (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) := by
      calc ∑ w ∈ Xf, n w
          = ∑ w ∈ Xf, ∑ k : Fin 7,
              (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) := by
              apply Finset.sum_congr rfl
              intro w _; exact hresh w
        _ = ∑ k : Fin 7, ∑ w ∈ Xf,
              (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) := by
              rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ k : Fin 7, 1 ≤ ∑ w ∈ Xf,
        (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) := by
      intro k
      obtain ⟨w, hcw, hwH⟩ := h_nonempty k
      have hwX : w ∈ Xf := by
        simp only [Xf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcw
      have hinner : ∑ w ∈ Xf,
          (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) =
          (Xf.filter (fun w : ↥W => (w : Module.Dual F2 E2) ∈ Hlam (lam7 k))).card := by
        rw [Finset.card_filter]
      rw [hinner]
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwX, hwH⟩⟩
    calc (7 : ℕ) = ∑ k : Fin 7, (1 : ℕ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
      _ ≤ ∑ k : Fin 7, ∑ w ∈ Xf,
            (if (w : Module.Dual F2 E2) ∈ Hlam (lam7 k) then (1 : ℕ) else 0) := by
          apply Finset.sum_le_sum
          intro k _
          exact h2 k
  have h_upper : ∑ w ∈ Xf, n w ≤ 4 + (Xf.filter (fun w : ↥W => (w : Module.Dual F2 E2) ∈ Pdual)).card := by
    have h1 : ∑ w ∈ Xf, n w ≤
        ∑ w ∈ Xf, (if (w : Module.Dual F2 E2) ∈ Pdual then (2 : ℕ) else 1) := by
      apply Finset.sum_le_sum
      intro w hw
      have hw1 : c w = 1 := by
        simpa only [Xf, Finset.mem_filter, Finset.mem_univ, true_and] using hw
      have hwne : w ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hw1
        exact absurd hw1 (by norm_num)
      have hwneD : (w : Module.Dual F2 E2) ≠ 0 := fun h => hwne (Subtype.ext h)
      by_cases hP : (w : Module.Dual F2 E2) ∈ Pdual
      · rw [if_pos hP]
        exact Hlam_Pdual_card_le_two hP hwneD
      · rw [if_neg hP]
        exact Hlam_notPdual_card_le_one hP
    have h2 : ∑ w ∈ Xf, (if (w : Module.Dual F2 E2) ∈ Pdual then (2 : ℕ) else 1) =
        4 + (Xf.filter (fun w : ↥W => (w : Module.Dual F2 E2) ∈ Pdual)).card := by
      have hterm : ∀ w : W, (if (w : Module.Dual F2 E2) ∈ Pdual then (2 : ℕ) else 1) =
          (1 : ℕ) + (if (w : Module.Dual F2 E2) ∈ Pdual then 1 else 0) := by
        intro w
        by_cases hP : (w : Module.Dual F2 E2) ∈ Pdual
        · rw [if_pos hP, if_pos hP]
        · rw [if_neg hP, if_neg hP]
      calc ∑ w ∈ Xf, (if (w : Module.Dual F2 E2) ∈ Pdual then (2 : ℕ) else 1)
          = ∑ w ∈ Xf, ((1 : ℕ) + (if (w : Module.Dual F2 E2) ∈ Pdual then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro w _; exact hterm w
        _ = ∑ w ∈ Xf, (1 : ℕ) + ∑ w ∈ Xf,
              (if (w : Module.Dual F2 E2) ∈ Pdual then 1 else 0) := by
              rw [Finset.sum_add_distrib]
        _ = 4 + (Xf.filter (fun w : ↥W => (w : Module.Dual F2 E2) ∈ Pdual)).card := by
              have hA : ∑ w ∈ Xf, (1 : ℕ) = 4 := by
                rw [Finset.sum_const, hXcard]
                norm_num
              have hB : ∑ w ∈ Xf,
                  (if (w : Module.Dual F2 E2) ∈ Pdual then (1 : ℕ) else 0) =
                  (Xf.filter (fun w : ↥W => (w : Module.Dual F2 E2) ∈ Pdual)).card := by
                rw [Finset.card_filter]
              rw [hA, hB]
    exact le_trans h1 (le_of_eq h2)
  let Xp : Finset W := Xf.filter (fun w : ↥W => (w : Module.Dual F2 E2) ∈ Pdual)
  have hr3 : 3 ≤ Xp.card := by
    have h := le_trans h_lower h_upper
    have h' : (7 : ℕ) ≤ 4 + Xp.card := by simpa only [Xp] using h
    linarith
  have h2lt : 2 < Xp.card := by linarith
  rw [Finset.two_lt_card_iff] at h2lt
  obtain ⟨x1, x2, x3, hx1, hx2, hx3, h12, h13, h23⟩ := h2lt
  have hx1X : x1 ∈ Xf := (Finset.mem_filter.mp hx1).1
  have hx2X : x2 ∈ Xf := (Finset.mem_filter.mp hx2).1
  have hx3X : x3 ∈ Xf := (Finset.mem_filter.mp hx3).1
  have hx1P : (x1 : Module.Dual F2 E2) ∈ Pdual := (Finset.mem_filter.mp hx1).2
  have hx2P : (x2 : Module.Dual F2 E2) ∈ Pdual := (Finset.mem_filter.mp hx2).2
  have hx3P : (x3 : Module.Dual F2 E2) ∈ Pdual := (Finset.mem_filter.mp hx3).2
  have hx1c : c x1 = 1 := by
    simpa only [Xf, Finset.mem_filter, Finset.mem_univ, true_and] using hx1X
  have hx2c : c x2 = 1 := by
    simpa only [Xf, Finset.mem_filter, Finset.mem_univ, true_and] using hx2X
  have hx3c : c x3 = 1 := by
    simpa only [Xf, Finset.mem_filter, Finset.mem_univ, true_and] using hx3X
  let x4 : W := x1 + x2 + x3
  have hx4c : c x4 = 1 := by
    simp only [x4, map_add, hx1c, hx2c, hx3c, f2_add_self, zero_add]
  have hx4P : (x4 : Module.Dual F2 E2) ∈ Pdual := by
    have hco : (x4 : Module.Dual F2 E2) = (x1 : Module.Dual F2 E2) +
        (x2 : Module.Dual F2 E2) + (x3 : Module.Dual F2 E2) := by
      simp only [x4, Submodule.coe_add]
    rw [hco]
    exact Pdual.add_mem (Pdual.add_mem hx1P hx2P) hx3P
  have hx4X : x4 ∈ Xf := by
    simp only [Xf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx4c
  have hx4ne1 : x4 ≠ x1 := by
    intro h
    change x1 + x2 + x3 = x1 at h
    have h' := congrArg (fun y => y + x1) h
    have hl : (x1 + x2 + x3) + x1 = x2 + x3 := by
      calc (x1 + x2 + x3) + x1 = (x1 + x1) + (x2 + x3) := by abel
        _ = 0 + (x2 + x3) := by rw [f2mod_add_self x1]
        _ = x2 + x3 := by rw [zero_add]
    have hr : x1 + x1 = 0 := f2mod_add_self x1
    rw [hl, hr] at h'
    exact h23 (f2mod_eq_of_add_eq_zero h')
  have hx4ne2 : x4 ≠ x2 := by
    intro h
    change x1 + x2 + x3 = x2 at h
    have h' := congrArg (fun y => y + x2) h
    have hl : (x1 + x2 + x3) + x2 = x1 + x3 := by
      calc (x1 + x2 + x3) + x2 = x1 + (x2 + x2) + x3 := by abel
        _ = x1 + 0 + x3 := by rw [f2mod_add_self x2]
        _ = x1 + x3 := by rw [add_zero]
    have hr : x2 + x2 = 0 := f2mod_add_self x2
    rw [hl, hr] at h'
    exact h13 (f2mod_eq_of_add_eq_zero h')
  have hx4ne3 : x4 ≠ x3 := by
    intro h
    change x1 + x2 + x3 = x3 at h
    have h' := congrArg (fun y => y + x3) h
    have hl : (x1 + x2 + x3) + x3 = x1 + x2 := by
      calc (x1 + x2 + x3) + x3 = x1 + x2 + (x3 + x3) := by abel
        _ = x1 + x2 + 0 := by rw [f2mod_add_self x3]
        _ = x1 + x2 := by rw [add_zero]
    have hr : x3 + x3 = 0 := f2mod_add_self x3
    rw [hl, hr] at h'
    exact h12 (f2mod_eq_of_add_eq_zero h')
  have hx4Xp : x4 ∈ Xp := Finset.mem_filter.mpr ⟨hx4X, hx4P⟩
  have hsubset4 : ({x1, x2, x3, x4} : Finset W) ⊆ Xp := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy1 | hy2 | hy3 | hy4
    · rw [hy1]; exact hx1
    · rw [hy2]; exact hx2
    · rw [hy3]; exact hx3
    · rw [hy4]; exact hx4Xp
  have hcard4 : ({x1, x2, x3, x4} : Finset W).card = 4 := by
    have hnot1 : x1 ∉ ({x2, x3, x4} : Finset W) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact h12 h
      · exact h13 h
      · exact hx4ne1 h.symm
    have hnot2 : x2 ∉ ({x3, x4} : Finset W) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact h23 h
      · exact hx4ne2 h.symm
    have hnot3 : x3 ∉ ({x4} : Finset W) := by
      simp only [Finset.mem_singleton]
      intro h
      exact hx4ne3 h.symm
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_insert_of_notMem hnot3, Finset.card_singleton]
  have hXp4 : 4 ≤ Xp.card := by
    have := Finset.card_le_card hsubset4
    rw [hcard4] at this
    exact this
  have hXp_eq : Xp = Xf :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hXcard]; exact hXp4)
  have hXsubP : ∀ w ∈ Xf, (w : Module.Dual F2 E2) ∈ Pdual := by
    intro w hw
    have hwXp : w ∈ Xp := by
      rw [hXp_eq]
      exact hw
    exact (Finset.mem_filter.mp hwXp).2
  obtain ⟨w6, hc6, hH6⟩ := h_nonempty 6
  have hw6X : w6 ∈ Xf := by
    simp only [Xf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc6
  have hw6P : (w6 : Module.Dual F2 E2) ∈ Pdual := hXsubP w6 hw6X
  have hw6B : (w6 : Module.Dual F2 E2) ∈ Bdual := Hlam_six_le_Bdual hH6
  have hw6mem : (w6 : Module.Dual F2 E2) ∈ Pdual ⊓ Bdual :=
    Submodule.mem_inf.mpr ⟨hw6P, hw6B⟩
  rw [Pdual_inf_Bdual] at hw6mem
  have hw6zero : (w6 : Module.Dual F2 E2) = 0 := by
    rw [Submodule.mem_bot] at hw6mem
    exact hw6mem
  have hc0 : c w6 = 0 := by
    change (w6 : Module.Dual F2 E2) pE = 0
    rw [hw6zero]
    simp only [LinearMap.zero_apply]
  rw [hc6] at hc0
  exact absurd hc0 (by norm_num)


end F2A4

end ZpdPaperAudit
