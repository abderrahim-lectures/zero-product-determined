import Research.Zpd.MultilinearNullstellensatz

open scoped BigOperators
open Matrix

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Research.Zpd
namespace M2Deg4

def tr4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a | 1 => b | 2 => c | 3 => d

@[simp] lemma tr4_zero {α} (a b c d : α) : tr4 a b c d 0 = a := rfl
@[simp] lemma tr4_one {α} (a b c d : α) : tr4 a b c d 1 = b := rfl
@[simp] lemma tr4_two {α} (a b c d : α) : tr4 a b c d 2 = c := rfl
@[simp] lemma tr4_three {α} (a b c d : α) : tr4 a b c d 3 = d := rfl

def w4 : Fin 24 → Fin 4 → Fin 4 := ![tr4 0 1 2 3, tr4 0 1 3 2, tr4 0 2 1 3, tr4 0 2 3 1, tr4 0 3 1 2, tr4 0 3 2 1, tr4 1 0 2 3, tr4 1 0 3 2, tr4 1 2 0 3, tr4 1 2 3 0, tr4 1 3 0 2, tr4 1 3 2 0, tr4 2 0 1 3, tr4 2 0 3 1, tr4 2 1 0 3, tr4 2 1 3 0, tr4 2 3 0 1, tr4 2 3 1 0, tr4 3 0 1 2, tr4 3 0 2 1, tr4 3 1 0 2, tr4 3 1 2 0, tr4 3 2 0 1, tr4 3 2 1 0]

def s4Sign : Fin 24 → ℤ := ![1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]

abbrev P4 (F : Type*) [Field F] := Fin 24 → F

def word4 {F : Type*} [Field F] (j : Fin 24) (x : Fin 4 → M2 F) : M2 F :=
  x (w4 j 0) * x (w4 j 1) * x (w4 j 2) * x (w4 j 3)

def evalP4 {F : Type*} [Field F] (f : P4 F) (x : Fin 4 → M2 F) : M2 F :=
  ∑ j : Fin 24, f j • word4 j x

lemma sum_fin24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) :
    ∑ i : Fin 24, f i = (((((((((((((((((((((((f 0 + f 1) + f 2) + f 3) + f 4) + f 5) + f 6) + f 7) + f 8) + f 9) + f 10) + f 11) + f 12) + f 13) + f 14) + f 15) + f 16) + f 17) + f 18) + f 19) + f 20) + f 21) + f 22) + f 23) := by
  rw [Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

def E4 {F : Type*} [Field F] : Fin 4 → M2 F
  | 0 => E 0 0 | 1 => E 0 1 | 2 => E 1 0 | 3 => E 1 1

def unitTuple4 {F : Type*} [Field F] (q : Fin 4 → Fin 4) : Fin 4 → M2 F :=
  fun k => E4 (q k)

lemma eval_row0 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 0 0)) 0 0 =
      (((((((((((((((((((((((g 0 + g 1) + g 2) + g 3) + g 4) + g 5) + g 6) + g 7) + g 8) + g 9) + g 10) + g 11) + g 12) + g 13) + g 14) + g 15) + g 16) + g 17) + g 18) + g 19) + g 20) + g 21) + g 22) + g 23) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row1 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 0 1)) 0 1 =
      (((((g 0 + g 2) + g 6) + g 8) + g 12) + g 14) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row2 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 0 2)) 1 0 =
      (((((g 18 + g 19) + g 20) + g 21) + g 22) + g 23) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row3 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 1 0)) 0 1 =
      (((((g 1 + g 4) + g 7) + g 10) + g 18) + g 20) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row4 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 1 2)) 0 0 =
      (((((g 0 + g 3) + g 6) + g 9) + g 16) + g 17) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row5 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 1 2)) 1 1 =
      (g 18 + g 20) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row6 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 1 3)) 0 1 =
      (g 0 + g 6) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row7 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 2 0)) 1 0 =
      (((((g 12 + g 13) + g 14) + g 15) + g 16) + g 17) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row8 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 2 1)) 0 0 =
      (((((g 1 + g 5) + g 7) + g 11) + g 22) + g 23) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row9 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 2 1)) 1 1 =
      (g 12 + g 14) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row10 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 2 3)) 1 0 =
      (g 22 + g 23) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row11 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 0 3 1)) 0 1 =
      (g 1 + g 7) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row12 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 0 0)) 0 1 =
      (((((g 3 + g 5) + g 13) + g 16) + g 19) + g 22) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row13 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 0 2)) 0 0 =
      (((((g 1 + g 2) + g 10) + g 11) + g 12) + g 15) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row14 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 0 2)) 1 1 =
      (g 19 + g 22) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row15 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 0 3)) 0 1 =
      (g 2 + g 12) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row16 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 2 0)) 0 0 =
      (((((g 0 + g 4) + g 8) + g 9) + g 18) + g 21) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row17 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 2 0)) 1 1 =
      (g 13 + g 16) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row18 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 2 1)) 0 1 =
      (((g 0 + g 5) + g 8) + g 22) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row19 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 2 2)) 1 0 =
      (((g 12 + g 15) + g 18) + g 21) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row20 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 1 2 3)) 0 0 =
      (g 1 + g 11) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row21 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 2 0 0)) 1 0 =
      (((((g 6 + g 7) + g 8) + g 9) + g 10) + g 11) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma eval_row22 {F : Type*} [Field F] (g : P4 F) :
    evalP4 g (unitTuple4 (tr4 0 2 0 1)) 0 0 =
      (((((g 3 + g 4) + g 13) + g 17) + g 20) + g 21) := by
  rw [evalP4, sum_fin24]
  norm_num [word4, w4, tr4, unitTuple4, E4, E, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]

lemma B_linear_invertible {F : Type*} [Field F] (x : Fin 24 → F) (hx23 : x 23 = 0)
    (h0 : ((((((((((((((((((((((x 0 + x 1) + x 2) + x 3) + x 4) + x 5) + x 6) + x 7) + x 8) + x 9) + x 10) + x 11) + x 12) + x 13) + x 14) + x 15) + x 16) + x 17) + x 18) + x 19) + x 20) + x 21) + x 22) = 0)
    (h1 : (((((x 0 + x 2) + x 6) + x 8) + x 12) + x 14) = 0)
    (h2 : ((((x 18 + x 19) + x 20) + x 21) + x 22) = 0)
    (h3 : (((((x 1 + x 4) + x 7) + x 10) + x 18) + x 20) = 0)
    (h4 : (((((x 0 + x 3) + x 6) + x 9) + x 16) + x 17) = 0)
    (h5 : (x 18 + x 20) = 0)
    (h6 : (x 0 + x 6) = 0)
    (h7 : (((((x 12 + x 13) + x 14) + x 15) + x 16) + x 17) = 0)
    (h8 : ((((x 1 + x 5) + x 7) + x 11) + x 22) = 0)
    (h9 : (x 12 + x 14) = 0)
    (h10 : x 22 = 0)
    (h11 : (x 1 + x 7) = 0)
    (h12 : (((((x 3 + x 5) + x 13) + x 16) + x 19) + x 22) = 0)
    (h13 : (((((x 1 + x 2) + x 10) + x 11) + x 12) + x 15) = 0)
    (h14 : (x 19 + x 22) = 0)
    (h15 : (x 2 + x 12) = 0)
    (h16 : (((((x 0 + x 4) + x 8) + x 9) + x 18) + x 21) = 0)
    (h17 : (x 13 + x 16) = 0)
    (h18 : (((x 0 + x 5) + x 8) + x 22) = 0)
    (h19 : (((x 12 + x 15) + x 18) + x 21) = 0)
    (h20 : (x 1 + x 11) = 0)
    (h21 : (((((x 6 + x 7) + x 8) + x 9) + x 10) + x 11) = 0)
    (h22 : (((((x 3 + x 4) + x 13) + x 17) + x 20) + x 21) = 0)
    : ∀ j : Fin 24, x j = 0 := by
  have hx0 : x 0 = 0 := by linear_combination -3 * h0 + 2 * h1 + h2 + h4 + h5 + h7 + 3 * h8 - 2 * h10 + h12 + 3 * h13 + h14 - 2 * h15 + 2 * h16 - h18 - h19 - 3 * h20 + h22
  have hx1 : x 1 = 0 := by linear_combination 2 * h0 - 2 * h1 - h4 - h5 + h6 - 3 * h8 + 2 * h10 + h11 - 2 * h13 - 2 * h14 + 2 * h15 - h16 - h17 + h18 + 3 * h20 - h22
  have hx2 : x 2 = 0 := by linear_combination -h0 + h1 + h2 + h7 + h8 - h9 + h12 + h13 - h14 + h16 - h17 - h18 - h19 - h20
  have hx3 : x 3 = 0 := by linear_combination -2 * h0 + 2 * h1 + h4 + h5 - h6 + 2 * h8 - h10 + h12 + 2 * h13 + h14 - 2 * h15 + h16 - h18 - 2 * h20 + h22
  have hx4 : x 4 = 0 := by linear_combination 3 * h0 - h1 - 3 * h2 - h6 - 3 * h7 - h8 + h9 - h11 - 3 * h12 - 2 * h13 + 3 * h14 - 2 * h16 + 3 * h17 + h18 + 2 * h19 + h20 - h21
  have hx5 : x 5 = 0 := by linear_combination 2 * h0 - 2 * h1 - h4 - h5 + h6 - 2 * h8 + h10 - 2 * h13 - 2 * h14 + 2 * h15 - h16 - h17 + h18 + 2 * h20 - h22
  have hx6 : x 6 = 0 := by linear_combination 3 * h0 - 2 * h1 - h2 - h4 - h5 + h6 - h7 - 3 * h8 + 2 * h10 - h12 - 3 * h13 - h14 + 2 * h15 - 2 * h16 + h18 + h19 + 3 * h20 - h22
  have hx7 : x 7 = 0 := by linear_combination -2 * h0 + 2 * h1 + h4 + h5 - h6 + 3 * h8 - 2 * h10 + 2 * h13 + 2 * h14 - 2 * h15 + h16 + h17 - h18 - 3 * h20 + h22
  have hx8 : x 8 = 0 := by linear_combination h0 - h2 - h6 - h7 - h8 - h12 - h13 + h14 - h16 + h17 + h18 + h19 + h20
  have hx9 : x 9 = 0 := by linear_combination 3 * h0 - 3 * h1 - h2 - h3 - h4 + h6 - h7 - 3 * h8 + h9 + 2 * h10 + h11 - h12 - 2 * h13 - h14 + 2 * h15 - h16 + h18 + 2 * h20 - h22
  have hx10 : x 10 = 0 := by linear_combination -3 * h0 + h1 + 3 * h2 + h3 - h5 + h6 + 3 * h7 + h8 - h9 + 3 * h12 + 2 * h13 - 3 * h14 + 2 * h16 - 3 * h17 - h18 - 2 * h19 - h20 + h21
  have hx11 : x 11 = 0 := by linear_combination -2 * h0 + 2 * h1 + h4 + h5 - h6 + 3 * h8 - 2 * h10 - h11 + 2 * h13 + 2 * h14 - 2 * h15 + h16 + h17 - h18 - 2 * h20 + h22
  have hx12 : x 12 = 0 := by linear_combination h0 - h1 - h2 - h7 - h8 + h9 - h12 - h13 + h14 + h15 - h16 + h17 + h18 + h19 + h20
  have hx13 : x 13 = 0 := by linear_combination -2 * h0 + 2 * h2 - h4 + 2 * h6 + 3 * h7 - h9 + h10 + h11 + 3 * h12 + h13 - 3 * h14 + h15 + 2 * h16 - 3 * h17 - h18 - 2 * h19 + h21
  have hx14 : x 14 = 0 := by linear_combination -h0 + h1 + h2 + h7 + h8 + h12 + h13 - h14 - h15 + h16 - h17 - h18 - h19 - h20
  have hx15 : x 15 = 0 := by linear_combination 3 * h0 - h1 - 3 * h2 - h3 + h5 - h6 - 3 * h7 - h8 + h9 - 3 * h12 - h13 + 3 * h14 - h15 - 2 * h16 + 3 * h17 + h18 + 2 * h19 - h21
  have hx16 : x 16 = 0 := by linear_combination 2 * h0 - 2 * h2 + h4 - 2 * h6 - 3 * h7 + h9 - h10 - h11 - 3 * h12 - h13 + 3 * h14 - h15 - 2 * h16 + 4 * h17 + h18 + 2 * h19 - h21
  have hx17 : x 17 = 0 := by linear_combination -3 * h0 + h1 + 3 * h2 + h3 - h5 + h6 + 4 * h7 + h8 - 2 * h9 + 3 * h12 + h13 - 3 * h14 + h15 + 2 * h16 - 4 * h17 - h18 - 2 * h19 + h21
  have hx18 : x 18 = 0 := by linear_combination -4 * h0 + 2 * h1 + 3 * h2 + h3 + h6 + 4 * h7 + 2 * h8 - 2 * h9 + 4 * h12 + 2 * h13 - 3 * h14 + 3 * h16 - 4 * h17 - 2 * h18 - 2 * h19 - h20 + h21
  have hx19 : x 19 = 0 := by linear_combination -h10 + h14
  have hx20 : x 20 = 0 := by linear_combination 4 * h0 - 2 * h1 - 3 * h2 - h3 + h5 - h6 - 4 * h7 - 2 * h8 + 2 * h9 - 4 * h12 - 2 * h13 + 3 * h14 - 3 * h16 + 4 * h17 + 2 * h18 + 2 * h19 + h20 - h21
  have hx21 : x 21 = 0 := by linear_combination h2 - h5 - h14
  have hx22 : x 22 = 0 := by linear_combination h10
  intro j
  fin_cases j
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3
  · exact hx4
  · exact hx5
  · exact hx6
  · exact hx7
  · exact hx8
  · exact hx9
  · exact hx10
  · exact hx11
  · exact hx12
  · exact hx13
  · exact hx14
  · exact hx15
  · exact hx16
  · exact hx17
  · exact hx18
  · exact hx19
  · exact hx20
  · exact hx21
  · exact hx22
  · exact hx23

def s4 (F : Type*) [Field F] : P4 F := fun j => (s4Sign j : F)

lemma s4_eval_zero {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    evalP4 (s4 F) x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [evalP4, sum_fin24]
  all_goals norm_num [s4, s4Sign, word4, w4, tr4, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two]
  all_goals ring

lemma evalP4_add {F : Type*} [Field F] (f g : P4 F) (x : Fin 4 → M2 F) :
    evalP4 (f + g) x = evalP4 f x + evalP4 g x := by
  rw [evalP4, evalP4, evalP4, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.add_apply, add_smul]

lemma evalP4_smul {F : Type*} [Field F] (c : F) (f : P4 F) (x : Fin 4 → M2 F) :
    evalP4 (c • f) x = c • evalP4 f x := by
  rw [evalP4, evalP4, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply, smul_eq_mul, smul_smul]

lemma evalP4_zero {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    evalP4 (0 : P4 F) x = 0 := by
  rw [evalP4]
  apply Finset.sum_eq_zero
  intro j _
  rw [Pi.zero_apply, zero_smul]

lemma evalP4_neg {F : Type*} [Field F] (f : P4 F) (x : Fin 4 → M2 F) :
    evalP4 (-f) x = - evalP4 f x := by
  rw [evalP4, evalP4, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.neg_apply, neg_smul]

lemma evalP4_sub {F : Type*} [Field F] (f g : P4 F) (x : Fin 4 → M2 F) :
    evalP4 (f - g) x = evalP4 f x - evalP4 g x := by
  rw [sub_eq_add_neg, evalP4_add, evalP4_neg, sub_eq_add_neg]

def ZP4 {F : Type*} [Field F] (f : P4 F) : Set (Fin 4 → M2 F) :=
  {x | evalP4 f x = 0}

def PI24 (F : Type*) [Field F] : Submodule F (P4 F) where
  carrier := {f | ∀ x, evalP4 f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP4_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    exact evalP4_zero x
  smul_mem' := by
    intro c f hf x
    rw [evalP4_smul, hf x, smul_zero]

lemma s4_mem_PI24 (F : Type*) [Field F] : s4 F ∈ PI24 F := by
  intro x
  exact s4_eval_zero x

lemma PI24_eq_smul_s4 {F : Type*} [Field F] (g : P4 F)
    (hg : ∀ x : Fin 4 → M2 F, evalP4 g x = 0) :
    g = g 23 • s4 F := by
  let h : P4 F := g - g 23 • s4 F
  have hmem : h ∈ PI24 F := by
    intro x
    rw [show h = g - g 23 • s4 F from rfl, evalP4_sub, evalP4_smul,
      s4_eval_zero x, hg x]
    rw [smul_zero, sub_self]
  have h23 : h 23 = 0 := by
    have hs4_23 : s4 F 23 = 1 := by norm_num [s4, s4Sign]
    dsimp [h]
    rw [hs4_23, mul_one, sub_self]
  have hm0 : ((((((((((((((((((((((h 0 + h 1) + h 2) + h 3) + h 4) + h 5) + h 6) + h 7) + h 8) + h 9) + h 10) + h 11) + h 12) + h 13) + h 14) + h 15) + h 16) + h 17) + h 18) + h 19) + h 20) + h 21) + h 22) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 0 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 0 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 0 0)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row0 h] at hentry
    rw [h23, add_zero] at hentry
    exact hentry
  have hm1 : (((((h 0 + h 2) + h 6) + h 8) + h 12) + h 14) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 0 1)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 0 1))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 0 1)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row1 h] at hentry
    exact hentry
  have hm2 : ((((h 18 + h 19) + h 20) + h 21) + h 22) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 0 2)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 0 2))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 0 2)) 1 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row2 h] at hentry
    rw [h23, add_zero] at hentry
    exact hentry
  have hm3 : (((((h 1 + h 4) + h 7) + h 10) + h 18) + h 20) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 1 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 1 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 1 0)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row3 h] at hentry
    exact hentry
  have hm4 : (((((h 0 + h 3) + h 6) + h 9) + h 16) + h 17) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 1 2)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 1 2))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 1 2)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row4 h] at hentry
    exact hentry
  have hm5 : (h 18 + h 20) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 1 2)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 1 2))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 1 2)) 1 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row5 h] at hentry
    exact hentry
  have hm6 : (h 0 + h 6) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 1 3)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 1 3))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 1 3)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row6 h] at hentry
    exact hentry
  have hm7 : (((((h 12 + h 13) + h 14) + h 15) + h 16) + h 17) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 2 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 2 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 2 0)) 1 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row7 h] at hentry
    exact hentry
  have hm8 : ((((h 1 + h 5) + h 7) + h 11) + h 22) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 2 1)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 2 1))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 2 1)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row8 h] at hentry
    rw [h23, add_zero] at hentry
    exact hentry
  have hm9 : (h 12 + h 14) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 2 1)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 2 1))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 2 1)) 1 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row9 h] at hentry
    exact hentry
  have hm10 : h 22 = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 2 3)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 2 3))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 2 3)) 1 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row10 h] at hentry
    rw [h23, add_zero] at hentry
    exact hentry
  have hm11 : (h 1 + h 7) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 0 3 1)) = 0 :=
      hmem (unitTuple4 (tr4 0 0 3 1))
    have hentry : evalP4 h (unitTuple4 (tr4 0 0 3 1)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row11 h] at hentry
    exact hentry
  have hm12 : (((((h 3 + h 5) + h 13) + h 16) + h 19) + h 22) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 0 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 0 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 0 0)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row12 h] at hentry
    exact hentry
  have hm13 : (((((h 1 + h 2) + h 10) + h 11) + h 12) + h 15) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 0 2)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 0 2))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 0 2)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row13 h] at hentry
    exact hentry
  have hm14 : (h 19 + h 22) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 0 2)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 0 2))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 0 2)) 1 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row14 h] at hentry
    exact hentry
  have hm15 : (h 2 + h 12) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 0 3)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 0 3))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 0 3)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row15 h] at hentry
    exact hentry
  have hm16 : (((((h 0 + h 4) + h 8) + h 9) + h 18) + h 21) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 2 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 2 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 2 0)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row16 h] at hentry
    exact hentry
  have hm17 : (h 13 + h 16) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 2 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 2 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 2 0)) 1 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row17 h] at hentry
    exact hentry
  have hm18 : (((h 0 + h 5) + h 8) + h 22) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 2 1)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 2 1))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 2 1)) 0 1 = 0 := by
      rw [heq]
      rfl
    rw [eval_row18 h] at hentry
    exact hentry
  have hm19 : (((h 12 + h 15) + h 18) + h 21) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 2 2)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 2 2))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 2 2)) 1 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row19 h] at hentry
    exact hentry
  have hm20 : (h 1 + h 11) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 1 2 3)) = 0 :=
      hmem (unitTuple4 (tr4 0 1 2 3))
    have hentry : evalP4 h (unitTuple4 (tr4 0 1 2 3)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row20 h] at hentry
    exact hentry
  have hm21 : (((((h 6 + h 7) + h 8) + h 9) + h 10) + h 11) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 2 0 0)) = 0 :=
      hmem (unitTuple4 (tr4 0 2 0 0))
    have hentry : evalP4 h (unitTuple4 (tr4 0 2 0 0)) 1 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row21 h] at hentry
    exact hentry
  have hm22 : (((((h 3 + h 4) + h 13) + h 17) + h 20) + h 21) = 0 := by
    have heq : evalP4 h (unitTuple4 (tr4 0 2 0 1)) = 0 :=
      hmem (unitTuple4 (tr4 0 2 0 1))
    have hentry : evalP4 h (unitTuple4 (tr4 0 2 0 1)) 0 0 = 0 := by
      rw [heq]
      rfl
    rw [eval_row22 h] at hentry
    exact hentry
  have hzero : ∀ j : Fin 24, h j = 0 :=
    B_linear_invertible h h23 hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11
      hm12 hm13 hm14 hm15 hm16 hm17 hm18 hm19 hm20 hm21 hm22
  funext j
  have hj := hzero j
  have hj' : g j - g 23 * s4 F j = 0 := by
    simpa only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hj
  rw [Pi.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mp hj'

theorem PI24_eq_span_s4 (F : Type*) [Field F] :
    PI24 F = Submodule.span F {s4 F} := by
  apply le_antisymm
  · intro g hg
    have hgv : ∀ x : Fin 4 → M2 F, evalP4 g x = 0 := hg
    rw [PI24_eq_smul_s4 g hgv]
    exact Submodule.smul_mem (Submodule.span F {s4 F}) (g 23)
      (Submodule.subset_span (Set.mem_singleton (s4 F)))
  · rw [Submodule.span_le]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact s4_mem_PI24 F


def tr2 {α : Type*} (a b : α) : Fin 2 → α
  | 0 => a | 1 => b

@[simp] lemma tr2_zero {α} (a b : α) : tr2 a b 0 = a := rfl
@[simp] lemma tr2_one {α} (a b : α) : tr2 a b 1 = b := rfl

lemma E00_mul_E01 {F : Type*} [Field F] :
    (E 0 0 : M2 F) * E 0 1 = E 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E] <;> norm_num

lemma E01_mul_E00 {F : Type*} [Field F] :
    (E 0 1 : M2 F) * E 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.zero_apply] <;> norm_num

lemma E01_mul_diag {F : Type*} [Field F] (a b : F) :
    (E 0 1 : M2 F) * diag2 a b = b • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, E, diag2,
      smul_eq_mul] <;> norm_num

lemma diag_mul_E01 {F : Type*} [Field F] (a b : F) :
    diag2 a b * (E 0 1 : M2 F) = a • (E 0 1 : M2 F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, E, diag2,
      smul_eq_mul] <;> norm_num

abbrev P2 (F : Type*) [Field F] := Fin 2 → F

def evalP2 {F : Type*} [Field F] (f : P2 F) (x : Fin 2 → M2 F) : M2 F :=
  f 0 • (x 0 * x 1) + f 1 • (x 1 * x 0)

def ZP2 {F : Type*} [Field F] (f : P2 F) : Set (Fin 2 → M2 F) :=
  {x | evalP2 f x = 0}

lemma evalP2_add {F : Type*} [Field F] (f g : P2 F) (x : Fin 2 → M2 F) :
    evalP2 (f + g) x = evalP2 f x + evalP2 g x := by
  rw [evalP2, evalP2, evalP2]
  rw [Pi.add_apply, Pi.add_apply, add_smul, add_smul]
  ac_rfl

lemma evalP2_smul {F : Type*} [Field F] (c : F) (f : P2 F) (x : Fin 2 → M2 F) :
    evalP2 (c • f) x = c • evalP2 f x := by
  rw [evalP2, evalP2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_add, smul_smul, smul_smul]

lemma evalP2_zero {F : Type*} [Field F] (x : Fin 2 → M2 F) :
    evalP2 (0 : P2 F) x = 0 := by
  rw [evalP2, Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul, add_zero]

def PI22 (F : Type*) [Field F] : Submodule F (P2 F) where
  carrier := {f | ∀ x, evalP2 f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP2_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    exact evalP2_zero x
  smul_mem' := by
    intro c f hf x
    rw [evalP2_smul, hf x, smul_zero]

lemma evalP2_E00_E01 {F : Type*} [Field F] (f : P2 F) :
    evalP2 f (tr2 (E 0 0) (E 0 1)) = f 0 • (E 0 1 : M2 F) := by
  simp only [evalP2, tr2_zero, tr2_one, E00_mul_E01, E01_mul_E00,
    smul_zero, add_zero]

lemma evalP2_E01_E00 {F : Type*} [Field F] (f : P2 F) :
    evalP2 f (tr2 (E 0 1) (E 0 0)) = f 1 • (E 0 1 : M2 F) := by
  simp only [evalP2, tr2_zero, tr2_one, E01_mul_E00, E00_mul_E01,
    smul_zero, zero_add]

lemma evalP2_E01_diag {F : Type*} [Field F] (f : P2 F) (a b : F) :
    evalP2 f (tr2 (E 0 1) (diag2 a b)) =
      (f 1 * a + f 0 * b) • (E 0 1 : M2 F) := by
  simp only [evalP2, tr2_zero, tr2_one, E01_mul_diag, diag_mul_E01, smul_smul]
  rw [← add_smul, add_comm]

lemma evalP2_E01_diag_neg {F : Type*} [Field F] (f : P2 F) :
    evalP2 f (tr2 (E 0 1) (diag2 (f 0) (-(f 1)))) = 0 := by
  rw [evalP2_E01_diag]
  have h : f 1 * f 0 + f 0 * (-(f 1)) = 0 := by ring
  rw [h, zero_smul]

lemma PI22_eq_bot (F : Type*) [Field F] : PI22 F = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have h0 := hf (tr2 (E 0 0) (E 0 1))
  rw [evalP2_E00_E01] at h0
  have hf0 : f 0 = 0 := smul_E_eq_zero h0
  have h1 := hf (tr2 (E 0 1) (E 0 0))
  rw [evalP2_E01_E00] at h1
  have hf1 : f 1 = 0 := smul_E_eq_zero h1
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  · exact hf0
  · exact hf1

lemma P2_ext {F : Type*} [Field F] (f g : P2 F)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem P2_nullstellensatz {F : Type*} [Field F] (f g : P2 F)
    (h : ∀ x : Fin 2 → M2 F, evalP2 f x = 0 → evalP2 g x = 0) :
    ∃ lam : F, g = lam • f := by
  by_cases hfz : f 0 = 0 ∧ f 1 = 0
  · have hf0 : f = 0 := P2_ext f 0 hfz.1 hfz.2
    have hgPI : g ∈ PI22 F := by
      intro x
      have hfx : evalP2 f x = 0 := by
        rw [hf0]
        exact evalP2_zero x
      exact h x hfx
    have hgmem : g ∈ (⊥ : Submodule F (P2 F)) := by
      rw [← PI22_eq_bot F]
      exact hgPI
    have hg0 : g = 0 := by
      rw [Submodule.mem_bot] at hgmem
      exact hgmem
    exact ⟨0, by rw [hg0, zero_smul]⟩
  · have hf_eval : evalP2 f (tr2 (E 0 1) (diag2 (f 0) (-(f 1)))) = 0 :=
      evalP2_E01_diag_neg f
    have hg_eval := h _ hf_eval
    rw [evalP2_E01_diag] at hg_eval
    have hEq : g 1 * f 0 + g 0 * (-(f 1)) = 0 := smul_E_eq_zero hg_eval
    by_cases h0 : f 0 = 0
    · have h1 : f 1 ≠ 0 := by
        intro h1
        exact hfz ⟨h0, h1⟩
      have hg0 : g 0 = 0 := by
        have h' : g 0 * (-(f 1)) = 0 := by
          rw [h0, mul_zero, zero_add] at hEq
          exact hEq
        have h'' : g 0 * f 1 = 0 := by linear_combination -h'
        exact (mul_eq_zero.mp h'').resolve_right h1
      refine ⟨g 1 / f 1, ?_⟩
      apply P2_ext
      · simp only [Pi.smul_apply, smul_eq_mul, hg0, h0, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (g 1) h1).symm
    · refine ⟨g 0 / f 0, ?_⟩
      apply P2_ext
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (g 0) h0).symm
      · simp only [Pi.smul_apply, smul_eq_mul]
        have hmul : g 1 * f 0 = g 0 * f 1 := by linear_combination hEq
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        exact hmul

theorem P2_nullstellensatz_ZP2 {F : Type*} [Field F] (f g : P2 F)
    (h : ZP2 f ⊆ ZP2 g) : ∃ lam : F, g = lam • f := by
  apply P2_nullstellensatz f g
  intro x hx
  exact h hx



/-! ## Degree-one and the `N(2) = 4` threshold -/

abbrev P1 (F : Type*) [Field F] := Fin 1 → F

def evalP1 {F : Type*} [Field F] (f : P1 F) (x : Fin 1 → M2 F) : M2 F :=
  f 0 • x 0

def ZP1 {F : Type*} [Field F] (f : P1 F) : Set (Fin 1 → M2 F) :=
  {x | evalP1 f x = 0}

lemma evalP1_add {F : Type*} [Field F] (f g : P1 F) (x : Fin 1 → M2 F) :
    evalP1 (f + g) x = evalP1 f x + evalP1 g x := by
  rw [evalP1, evalP1, evalP1, Pi.add_apply, add_smul]

lemma evalP1_smul {F : Type*} [Field F] (c : F) (f : P1 F) (x : Fin 1 → M2 F) :
    evalP1 (c • f) x = c • evalP1 f x := by
  rw [evalP1, evalP1, Pi.smul_apply, smul_eq_mul, smul_smul]

lemma evalP1_zero {F : Type*} [Field F] (x : Fin 1 → M2 F) :
    evalP1 (0 : P1 F) x = 0 := by
  rw [evalP1, Pi.zero_apply, zero_smul]

def PI21 (F : Type*) [Field F] : Submodule F (P1 F) where
  carrier := {f | ∀ x, evalP1 f x = 0}
  add_mem' := by
    intro f g hf hg x
    rw [evalP1_add, hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    exact evalP1_zero x
  smul_mem' := by
    intro c f hf x
    rw [evalP1_smul, hf x, smul_zero]

lemma PI21_eq_bot (F : Type*) [Field F] : PI21 F = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have h := hf (fun _ => (E 0 0 : M2 F))
  rw [evalP1] at h
  have hf0 : f 0 = 0 := smul_E_eq_zero h
  rw [Submodule.mem_bot]
  funext i
  fin_cases i
  exact hf0

def Good1 (F : Type*) [Field F] : Prop :=
  ∀ f g : P1 F, ZP1 f ⊆ ZP1 g →
    ∃ lam : F, ∃ h : P1 F, h ∈ PI21 F ∧ g = lam • f + h

def Good2 (F : Type*) [Field F] : Prop :=
  ∀ f g : P2 F, ZP2 f ⊆ ZP2 g →
    ∃ lam : F, ∃ h : P2 F, h ∈ PI22 F ∧ g = lam • f + h

def Good3 (F : Type*) [Field F] : Prop :=
  ∀ f g : P3 F, ZP3 f ⊆ ZP3 g →
    ∃ lam : F, ∃ h : P3 F, h ∈ PI23 F ∧ g = lam • f + h

def Good4 (F : Type*) [Field F] : Prop :=
  ∀ f g : P4 F, ZP4 f ⊆ ZP4 g →
    ∃ lam : F, ∃ h : P4 F, h ∈ PI24 F ∧ g = lam • f + h

theorem good_one (F : Type*) [Field F] : Good1 F := by
  intro f g hZ
  by_cases hf : f = 0
  · refine ⟨0, g, ?_, ?_⟩
    · intro x
      have hfx : evalP1 f x = 0 := by
        rw [hf]
        exact evalP1_zero x
      exact hZ hfx
    · simp only [hf, zero_smul, zero_add]
  · have hf0 : f 0 ≠ 0 := by
      intro h0
      apply hf
      funext i
      fin_cases i
      exact h0
    refine ⟨g 0 / f 0, 0, (PI21 F).zero_mem, ?_⟩
    funext i
    fin_cases i
    rw [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero]
    exact (div_mul_cancel₀ (g 0) hf0).symm

theorem good_two (F : Type*) [Field F] : Good2 F := by
  intro f g hZ
  obtain ⟨lam, hlam⟩ := P2_nullstellensatz_ZP2 f g hZ
  exact ⟨lam, 0, (PI22 F).zero_mem, by simp only [hlam, add_zero]⟩

theorem good_three (F : Type*) [Field F] : Good3 F := by
  intro f g hZ
  obtain ⟨lam, hlam⟩ := P3_nullstellensatz_ZP3 f g hZ
  exact ⟨lam, 0, (PI23 F).zero_mem, by simp only [hlam, add_zero]⟩

/-! ## Degree-four polynomials `f_4`, `g_4` and Proposition 4.5 -/

def singleCoeff (F : Type*) [Field F] (j : Fin 24) : P4 F :=
  fun k => if k = j then (1 : F) else 0

lemma evalP4_single {F : Type*} [Field F] (j : Fin 24) (x : Fin 4 → M2 F) :
    evalP4 (singleCoeff F j) x = word4 j x := by
  unfold evalP4 singleCoeff
  rw [Finset.sum_eq_single (s := Finset.univ) j]
  · rw [ite_eq_left rfl, one_smul]
  · intro k _ hk
    rw [ite_eq_right hk, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ j) h

def f4poly (F : Type*) [Field F] : P4 F :=
  singleCoeff F 0 - singleCoeff F 1 - singleCoeff F 6 + singleCoeff F 7

def g4poly (F : Type*) [Field F] : P4 F :=
  singleCoeff F 16 - singleCoeff F 17 - singleCoeff F 22 + singleCoeff F 23

lemma evalP4_f4poly {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    evalP4 (f4poly F) x = f4 x := by
  rw [f4poly, evalP4_add, evalP4_sub, evalP4_sub,
    evalP4_single, evalP4_single, evalP4_single, evalP4_single]
  have h0 : word4 0 x = x 0 * x 1 * x 2 * x 3 := rfl
  have h1 : word4 1 x = x 0 * x 1 * x 3 * x 2 := rfl
  have h6 : word4 6 x = x 1 * x 0 * x 2 * x 3 := rfl
  have h7 : word4 7 x = x 1 * x 0 * x 3 * x 2 := rfl
  rw [h0, h1, h6, h7]
  unfold f4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

lemma evalP4_g4poly {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    evalP4 (g4poly F) x = g4 x := by
  rw [g4poly, evalP4_add, evalP4_sub, evalP4_sub,
    evalP4_single, evalP4_single, evalP4_single, evalP4_single]
  have h16 : word4 16 x = x 2 * x 3 * x 0 * x 1 := rfl
  have h17 : word4 17 x = x 2 * x 3 * x 1 * x 0 := rfl
  have h22 : word4 22 x = x 3 * x 2 * x 0 * x 1 := rfl
  have h23 : word4 23 x = x 3 * x 2 * x 1 * x 0 := rfl
  rw [h16, h17, h22, h23]
  unfold g4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

def wit4 (F : Type*) [Field F] : Fin 4 → M2 F
  | 0 => E 0 0
  | 1 => E 0 1
  | 2 => E 1 1
  | 3 => - E 1 0

@[simp] lemma wit4_zero {F : Type*} [Field F] : wit4 F 0 = E 0 0 := rfl
@[simp] lemma wit4_one {F : Type*} [Field F] : wit4 F 1 = E 0 1 := rfl
@[simp] lemma wit4_two {F : Type*} [Field F] : wit4 F 2 = E 1 1 := rfl
@[simp] lemma wit4_three {F : Type*} [Field F] : wit4 F 3 = - E 1 0 := rfl

lemma E11_mul_negE10 {F : Type*} [Field F] :
    (E 1 1 : M2 F) * (- E 1 0) = - E 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.neg_apply] <;> norm_num

lemma negE10_mul_E11 {F : Type*} [Field F] :
    (- E 1 0 : M2 F) * E 1 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.neg_apply,
      Matrix.zero_apply] <;> norm_num

lemma E01_mul_negE10 {F : Type*} [Field F] :
    (E 0 1 : M2 F) * (- E 1 0) = - E 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.neg_apply] <;> norm_num

lemma negE10_mul_E01 {F : Type*} [Field F] :
    (- E 1 0 : M2 F) * E 0 1 = - E 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.neg_apply] <;> norm_num

lemma f4_wit {F : Type*} [Field F] : f4 (wit4 F) = - E 0 0 := by
  unfold f4
  rw [wit4_zero, wit4_one, wit4_two, wit4_three]
  rw [show (E 0 0 : M2 F) * E 0 1 - E 0 1 * E 0 0 = E 0 1 by
    rw [E00_mul_E01, E01_mul_E00, sub_zero]]
  rw [E11_mul_negE10, negE10_mul_E11, sub_zero]
  rw [E01_mul_negE10]

lemma g4_wit {F : Type*} [Field F] : g4 (wit4 F) = - E 1 1 := by
  unfold g4
  rw [wit4_zero, wit4_one, wit4_two, wit4_three]
  rw [show (E 1 1 : M2 F) * (- E 1 0) - (- E 1 0) * E 1 1 = - E 1 0 by
    rw [E11_mul_negE10, negE10_mul_E11, sub_zero]]
  rw [show (E 0 0 : M2 F) * E 0 1 - E 0 1 * E 0 0 = E 0 1 by
    rw [E00_mul_E01, E01_mul_E00, sub_zero]]
  rw [negE10_mul_E01]

lemma evalP4_f4poly_wit {F : Type*} [Field F] :
    evalP4 (f4poly F) (wit4 F) = - E 0 0 := by
  rw [evalP4_f4poly, f4_wit]

lemma evalP4_g4poly_wit {F : Type*} [Field F] :
    evalP4 (g4poly F) (wit4 F) = - E 1 1 := by
  rw [evalP4_g4poly, g4_wit]

theorem f4poly_zero_set_subset_g4poly (F : Type*) [Field F] :
    ZP4 (f4poly F) ⊆ ZP4 (g4poly F) := by
  intro x hx
  have hf : f4 x = 0 := by
    rw [← evalP4_f4poly]
    exact hx
  have hg : g4 x = 0 := (f4_zero_iff_g4_zero x).mp hf
  change evalP4 (g4poly F) x = 0
  rw [evalP4_g4poly]
  exact hg

lemma E00_val_11 {F : Type*} [Field F] : (E (0 : Fin 2) 0 : M2 F) 1 1 = 0 := by
  change (if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then (1 : F) else 0) = 0
  rw [if_neg (by intro h; exact absurd h.1 (by decide))]

lemma E11_val_11 {F : Type*} [Field F] : (E (1 : Fin 2) 1 : M2 F) 1 1 = 1 := by
  change (if (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then (1 : F) else 0) = 1
  rw [if_pos ⟨rfl, rfl⟩]

lemma neg_E11_ne_smul_neg_E00 {F : Type*} [Field F] (c : F) :
    (- E 1 1 : M2 F) ≠ c • (- E 0 0) := by
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.neg_apply, E00_val_11, E11_val_11,
    neg_zero, smul_zero] at h11
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) h11

theorem prop45_not_mem (F : Type*) [Field F] :
    ∀ (lam : F) (h : P4 F), h ∈ PI24 F → g4poly F ≠ lam • f4poly F + h := by
  intro lam h hh heq
  have hEval : evalP4 (g4poly F) (wit4 F) = lam • evalP4 (f4poly F) (wit4 F) := by
    rw [heq, evalP4_add, evalP4_smul, hh (wit4 F), add_zero]
  rw [evalP4_g4poly_wit, evalP4_f4poly_wit] at hEval
  exact neg_E11_ne_smul_neg_E00 lam hEval

theorem g4poly_not_mem_span_sup (F : Type*) [Field F] :
    g4poly F ∉ (Submodule.span F {f4poly F} ⊔ PI24 F) := by
  intro hmem
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨y, hy, z, hz, hyz⟩
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, hc⟩
  have hEval : evalP4 (g4poly F) (wit4 F) = c • evalP4 (f4poly F) (wit4 F) := by
    rw [← hyz, evalP4_add, show y = c • f4poly F from hc.symm, evalP4_smul]
    rw [hz (wit4 F), add_zero]
  rw [evalP4_g4poly_wit, evalP4_f4poly_wit] at hEval
  exact neg_E11_ne_smul_neg_E00 c hEval

theorem not_good_four (F : Type*) [Field F] : ¬ Good4 F := by
  intro hgood
  obtain ⟨lam, h, hh, hg⟩ :=
    hgood (f4poly F) (g4poly F) (f4poly_zero_set_subset_g4poly F)
  exact prop45_not_mem F lam h hh hg

def Threshold2_4 (F : Type*) [Field F] : Prop :=
  Good1 F ∧ Good2 F ∧ Good3 F ∧ ¬ Good4 F

theorem N2_eq_four (F : Type*) [Field F] : Threshold2_4 F :=
  ⟨good_one F, good_two F, good_three F, not_good_four F⟩

end M2Deg4
end Research.Zpd
