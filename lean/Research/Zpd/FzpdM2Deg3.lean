import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Char2

/-!
# Algebraic degree-three f-zpd layer for `zpd-fzpd-m2.tex`

This module collects field-independent algebraic facts for the degree-three
classification of the paper *Low-Degree f-Zero-Product-Determined Forms on
M₂(F)*.

* `E_mul_E`: multiplication of the four matrix units of `M₂(F)`.
* `x12`, `x21`: the two standard matrix-unit triples isolating one word.
* `paper_lem_image_rank`: the image rank lemma (`lem:image-rank`) in the
  paper's coefficient convention: for nonzero `α ∈ P₃(F)`, `r_f = 3` iff
  `C₊ = C₋ = 0`, and `r_f = 4` otherwise.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.PaperDeg3

open Zpd Zpd.FzpdM2 Zpd.FZPDM2

variable {F : Type*} [Field F]

/-! ## Basic vector and matrix helpers -/

/-- A three-tuple of elements, indexed by `0,1,2`, avoiding vector notation
in definitional reductions. -/
def trip3 {X : Type*} (a b c : X) : Fin 3 → X
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | _ => c

@[simp] lemma trip3_zero {X : Type*} (a b c : X) : trip3 a b c 0 = a := rfl
@[simp] lemma trip3_one {X : Type*} (a b c : X) : trip3 a b c 1 = b := rfl
@[simp] lemma trip3_two {X : Type*} (a b c : X) : trip3 a b c 2 = c := rfl

/-- Explicit values of the coefficient permutation `lexPos3`. -/
@[simp] lemma lp0 : lexPos3 0 = 0 := rfl
@[simp] lemma lp1 : lexPos3 1 = 1 := rfl
@[simp] lemma lp2 : lexPos3 2 = 4 := rfl
@[simp] lemma lp3 : lexPos3 3 = 5 := rfl
@[simp] lemma lp4 : lexPos3 4 = 3 := rfl
@[simp] lemma lp5 : lexPos3 5 = 2 := rfl

/-- Multiplication of matrix units `E_{i j} E_{k l}` in `M₂(F)`. -/
lemma E_mul_E (i j k l : Fin 2) :
    (Zpd.E i j : Zpd.M2 F) * Zpd.E k l = if j = k then Zpd.E i l else 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Zpd.E]

/-- The paper's six word coordinates evaluated on a matrix-unit triple.  The
`lexPos3` permutation maps the paper index to the canonical `w` index. -/
lemma eval3_eq_toML3 (α : Zpd.FzpdM2.P3c F) (x : Fin 3 → Zpd.M2 F) :
    Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α) x = Zpd.FzpdM2.eval3 α x := by
  rw [Zpd.FZPDM2.toML3_apply]
  rfl

/-! ## Matrix-unit triples isolating a single word -/

/-- Triple placing `E₁₁, E₁₂, E₂₂` in the positions given by `σ`; only the
word `σ` has nonzero product, equal to `E₁₂`. -/
def x12 (σ : Equiv.Perm (Fin 3)) : Fin 3 → Zpd.M2 F :=
  fun k => if k = σ 0 then Zpd.E 0 0 else if k = σ 1 then Zpd.E 0 1 else Zpd.E 1 1

/-- Triple placing `E₂₂, E₂₁, E₁₁` in the positions given by `σ`; only the
word `σ` has nonzero product, equal to `E₂₁`. -/
def x21 (σ : Equiv.Perm (Fin 3)) : Fin 3 → Zpd.M2 F :=
  fun k => if k = σ 0 then Zpd.E 1 1 else if k = σ 1 then Zpd.E 1 0 else Zpd.E 0 0

/-- Only the word `σ` evaluates nontrivially on `x12 σ`, to `E₁₂`. -/
lemma wordEval_x12 (i j : Fin 6) :
    Zpd.wordEval F (Zpd.w j) (x12 (Zpd.w i)) =
      if j = i then Zpd.E 0 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Zpd.wordEval, x12, Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three,
      Zpd.w_four, Zpd.w_five, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2,
      Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2, Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2,
      Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2, Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2,
      Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2, E_mul_E]

/-- Only the word `σ` evaluates nontrivially on `x21 σ`, to `E₂₁`. -/
lemma wordEval_x21 (i j : Fin 6) :
    Zpd.wordEval F (Zpd.w j) (x21 (Zpd.w i)) =
      if j = i then Zpd.E 1 0 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Zpd.wordEval, x21, Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three,
      Zpd.w_four, Zpd.w_five, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2,
      Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2, Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2,
      Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2, Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2,
      Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2, E_mul_E]

/-- Evaluation at `x12 (w i)` isolates the coefficient `α (lexPos3 i)`. -/
lemma eval3_x12 (α : Zpd.FzpdM2.P3c F) (i : Fin 6) :
    Zpd.FzpdM2.eval3 α (x12 (Zpd.w i)) =
      α (lexPos3 i) • Zpd.E 0 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  fin_cases i <;>
    simp only [Fin.sum_univ_six, wordEval_x12, lp0, lp1, lp2, lp3, lp4, lp5,
      Fin.reduceEq, Fin.reduceFinMk, ite_true, ite_false, zero_smul, smul_zero,
      add_zero, zero_add, smul_eq_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Evaluation at `x21 (w i)` isolates the coefficient `α (lexPos3 i)`. -/
lemma eval3_x21 (α : Zpd.FzpdM2.P3c F) (i : Fin 6) :
    Zpd.FzpdM2.eval3 α (x21 (Zpd.w i)) =
      α (lexPos3 i) • Zpd.E 1 0 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  fin_cases i <;>
    simp only [Fin.sum_univ_six, wordEval_x21, lp0, lp1, lp2, lp3, lp4, lp5,
      Fin.reduceEq, Fin.reduceFinMk, ite_true, ite_false, zero_smul, smul_zero,
      add_zero, zero_add, smul_eq_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- `lexPos3` is surjective on `Fin 6`. -/
lemma lexPos3_surj (j : Fin 6) : ∃ i : Fin 6, lexPos3 i = j := by
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

/-- Every nonzero coefficient vector has a nonzero paper coefficient. -/
lemma exists_coeff_ne_zero {α : Zpd.FzpdM2.P3c F} (hα : α ≠ 0) :
    ∃ j : Fin 6, α j ≠ 0 := by
  by_contra h
  apply hα
  funext j
  by_contra hj
  exact h ⟨j, hj⟩


/-! ## Evaluations on diagonal triples -/

/-- Evaluation on `(E₁₁,E₁₂,E₂₁)`: diagonal `(α₀+α₃, α₄)`. -/
lemma eval3_trip_E00_E01_E10 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.eval3 α (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0)) =
      (α 0 + α 3) • Zpd.E 0 0 + α 4 • Zpd.E 1 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, trip3_zero, trip3_one, trip3_two,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    E_mul_E, zero_mul, mul_zero, Fin.reduceEq, ite_true, ite_false, zero_smul, smul_zero,
    add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, smul_eq_mul]
  all_goals try ring

/-- Evaluation on `(E₁₁,E₂₁,E₁₂)`: diagonal `(α₁+α₅, α₂)`. -/
lemma eval3_trip_E00_E10_E01 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.eval3 α (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 1)) =
      (α 1 + α 5) • Zpd.E 0 0 + α 2 • Zpd.E 1 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, trip3_zero, trip3_one, trip3_two,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    E_mul_E, zero_mul, mul_zero, Fin.reduceEq, ite_true, ite_false, zero_smul, smul_zero,
    add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, smul_eq_mul]
  all_goals try ring

/-- Evaluation on `(E₁₂,E₂₁,E₁₁)`: diagonal `(α₀+α₄, α₃)`. -/
lemma eval3_trip_E01_E10_E00 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.eval3 α (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0)) =
      (α 0 + α 4) • Zpd.E 0 0 + α 3 • Zpd.E 1 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, trip3_zero, trip3_one, trip3_two,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    E_mul_E, zero_mul, mul_zero, Fin.reduceEq, ite_true, ite_false, zero_smul, smul_zero,
    add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, smul_eq_mul]
  all_goals try ring

/-- Evaluation on `(E₂₁,E₁₂,E₂₂)`: diagonal `(α₃, α₀+α₄)`. -/
lemma eval3_trip_E10_E01_E11 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.eval3 α (trip3 (Zpd.E 1 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 1)) =
      α 3 • Zpd.E 0 0 + (α 0 + α 4) • Zpd.E 1 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, trip3_zero, trip3_one, trip3_two,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    E_mul_E, zero_mul, mul_zero, Fin.reduceEq, ite_true, ite_false, zero_smul, smul_zero,
    add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, smul_eq_mul]
  all_goals try ring

/-- Evaluation on `(E₁₂,E₂₂,E₂₁)`: diagonal `(α₀, α₃+α₄)`. -/
lemma eval3_trip_E01_E11_E10 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.eval3 α (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 1) (Zpd.E 1 0)) =
      α 0 • Zpd.E 0 0 + (α 3 + α 4) • Zpd.E 1 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, trip3_zero, trip3_one, trip3_two,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    E_mul_E, zero_mul, mul_zero, Fin.reduceEq, ite_true, ite_false, zero_smul, smul_zero,
    add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, smul_eq_mul]
  all_goals try ring

/-- Evaluation on `(E₁₂,E₂₁,E₂₂)`: diagonal `(α₁, α₂+α₅)`. -/
lemma eval3_trip_E01_E10_E11 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.eval3 α (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 1 1)) =
      α 1 • Zpd.E 0 0 + (α 2 + α 5) • Zpd.E 1 1 := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, trip3_zero, trip3_one, trip3_two,
    Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    E_mul_E, zero_mul, mul_zero, Fin.reduceEq, ite_true, ite_false, zero_smul, smul_zero,
    add_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, smul_eq_mul]
  all_goals try ring


/-! ## Range-span membership and the trace identity -/

/-- Evaluation value of `f ∈ P₃(F)` lies in its image span. -/
lemma eval_mem_rangeSpan (α : Zpd.FzpdM2.P3c F) (z : Fin 3 → Zpd.M2 F) :
    Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α) z ∈
      Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) :=
  Submodule.subset_span ⟨z, rfl⟩

lemma traceM_add (X Y : Zpd.M2 F) : Zpd.FzpdM2.traceM (X + Y) =
    Zpd.FzpdM2.traceM X + Zpd.FzpdM2.traceM Y := by
  simp only [Zpd.FzpdM2.traceM, Matrix.add_apply]
  ring

lemma traceM_smul (c : F) (X : Zpd.M2 F) :
    Zpd.FzpdM2.traceM (c • X) = c * Zpd.FzpdM2.traceM X := by
  simp only [Zpd.FzpdM2.traceM, Matrix.smul_apply, smul_eq_mul]
  ring

lemma traceM_cyclic (x y z : Zpd.M2 F) :
    Zpd.FzpdM2.traceM (x * y * z) = Zpd.FzpdM2.traceM (y * z * x) := by
  simp only [Zpd.FzpdM2.traceM, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma traceM_cyclic2 (x y z : Zpd.M2 F) :
    Zpd.FzpdM2.traceM (x * y * z) = Zpd.FzpdM2.traceM (z * x * y) := by
  simp only [Zpd.FzpdM2.traceM, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The trace of `f(a,b,c)` depends only on the two cyclic trace forms:
`tr f(a,b,c) = C₊ tr(abc) + C₋ tr(acb)`. -/
lemma trace_eval3 (α : Zpd.FzpdM2.P3c F) (x : Fin 3 → Zpd.M2 F) :
    Zpd.FzpdM2.traceM (Zpd.FzpdM2.eval3 α x) =
      Zpd.FzpdM2.Cplus α * Zpd.FzpdM2.traceM (x 0 * x 1 * x 2) +
        Zpd.FzpdM2.Cminus α * Zpd.FzpdM2.traceM (x 0 * x 2 * x 1) := by
  rw [Zpd.FzpdM2.eval3_eq_sum]
  simp only [Fin.sum_univ_six, lp0, lp1, lp2, lp3, lp4, lp5, Zpd.w_zero, Zpd.w_one,
    Zpd.w_two, Zpd.w_three, Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    traceM_add, traceM_smul]
  simp only [Zpd.FzpdM2.Cplus, Zpd.FzpdM2.Cminus]
  rw [← traceM_cyclic (x 0) (x 1) (x 2), ← traceM_cyclic2 (x 0) (x 1) (x 2),
    ← traceM_cyclic (x 0) (x 2) (x 1), ← traceM_cyclic2 (x 0) (x 2) (x 1)]
  ring

/-- Membership of `E₁₂` in the image span of any nonzero ternary form. -/
lemma E01_mem_rangeSpan {α : Zpd.FzpdM2.P3c F} (hα : α ≠ 0) :
    (Zpd.E 0 1 : Zpd.M2 F) ∈
      Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) := by
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero hα
  obtain ⟨i, hi⟩ := lexPos3_surj j
  have hval : Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α) (x12 (Zpd.w i)) =
      α j • Zpd.E 0 1 := by
    rw [eval3_eq_toML3, eval3_x12, hi]
  have hmem : α j • (Zpd.E 0 1 : Zpd.M2 F) ∈
      Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) := by
    rw [← hval]
    exact eval_mem_rangeSpan α (x12 (Zpd.w i))
  have hinv : (α j)⁻¹ • (α j • (Zpd.E 0 1 : Zpd.M2 F)) = Zpd.E 0 1 := by
    rw [smul_smul, inv_mul_cancel₀ hj, one_smul]
  rw [← hinv]
  exact Submodule.smul_mem _ _ hmem

/-- Membership of `E₂₁` in the image span of any nonzero ternary form. -/
lemma E10_mem_rangeSpan {α : Zpd.FzpdM2.P3c F} (hα : α ≠ 0) :
    (Zpd.E 1 0 : Zpd.M2 F) ∈
      Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) := by
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero hα
  obtain ⟨i, hi⟩ := lexPos3_surj j
  have hval : Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α) (x21 (Zpd.w i)) =
      α j • Zpd.E 1 0 := by
    rw [eval3_eq_toML3, eval3_x21, hi]
  have hmem : α j • (Zpd.E 1 0 : Zpd.M2 F) ∈
      Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) := by
    rw [← hval]
    exact eval_mem_rangeSpan α (x21 (Zpd.w i))
  have hinv : (α j)⁻¹ • (α j • (Zpd.E 1 0 : Zpd.M2 F)) = Zpd.E 1 0 := by
    rw [smul_smul, inv_mul_cancel₀ hj, one_smul]
  rw [← hinv]
  exact Submodule.smul_mem _ _ hmem


/-! ## The trace-zero plane computations -/

@[simp] lemma tz0 (A B C D : F) : Zpd.FzpdM2.traceZeroAlpha A B C D 0 = A := rfl
@[simp] lemma tz1' (A B C D : F) : Zpd.FzpdM2.traceZeroAlpha A B C D 1 = B := rfl
@[simp] lemma tz2' (A B C D : F) : Zpd.FzpdM2.traceZeroAlpha A B C D 2 = C := rfl
@[simp] lemma tz3' (A B C D : F) : Zpd.FzpdM2.traceZeroAlpha A B C D 3 = D := rfl
@[simp] lemma tz4' (A B C D : F) :
    Zpd.FzpdM2.traceZeroAlpha A B C D 4 = -A - D := rfl
@[simp] lemma tz5' (A B C D : F) :
    Zpd.FzpdM2.traceZeroAlpha A B C D 5 = -B - C := rfl

lemma traceZeroAlpha_eq_zero_iff (A B C D : F) :
    Zpd.FzpdM2.traceZeroAlpha A B C D = 0 ↔
      A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [tz0, tz1', tz2', tz3', Pi.zero_apply] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> simp [Zpd.FzpdM2.traceZeroAlpha]

/-- `sum3 α = C₊ + C₋` in the paper's coefficient convention. -/
lemma sum3_eq_Cplus_add_Cminus (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.sum3 α = Zpd.FzpdM2.Cplus α + Zpd.FzpdM2.Cminus α := by
  rw [Zpd.FzpdM2.sum3, Fin.sum_univ_six]
  simp only [Zpd.FzpdM2.Cplus, Zpd.FzpdM2.Cminus]
  ring

/-- The coefficient sum of `coeffP3 α` is `sum3 α`. -/
lemma coeffSum3_coeffP3 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FZPDM2.coeffSum3 (Zpd.FzpdM2.coeffP3 α) = Zpd.FzpdM2.sum3 α := by
  have h1 := Equiv.sum_comp Zpd.w
    (fun σ : Equiv.Perm (Fin 3) => Zpd.FzpdM2.coeffP3 α σ)
  rw [Zpd.FZPDM2.coeffSum3, ← h1]
  have h2 : ∀ i : Fin 6,
      Zpd.FzpdM2.coeffP3 α (Zpd.w i) = α (lexPos3 i) := by
    intro i
    simp only [Zpd.FzpdM2.coeffP3, Equiv.symm_apply_apply]
  simp only [h2]
  rw [Zpd.FzpdM2.sum3, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [lp0, lp1, lp2, lp3, lp4, lp5]
  ring


/-- The traceless diagonal matrix `H = E₁₁ - E₂₂`. -/
def Hmat : Zpd.M2 F := Zpd.E 0 0 - Zpd.E 1 1

lemma eval3_tz1 (A B C D : F) :
    Zpd.FzpdM2.eval3 (Zpd.FzpdM2.traceZeroAlpha A B C D)
      (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0)) =
      (A + D) • Hmat := by
  rw [eval3_trip_E00_E01_E10]
  simp only [tz0, tz3', tz4']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hmat, Zpd.E, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  all_goals try ring

lemma eval3_tz2 (A B C D : F) :
    Zpd.FzpdM2.eval3 (Zpd.FzpdM2.traceZeroAlpha A B C D)
      (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 1)) =
      (-C) • Hmat := by
  rw [eval3_trip_E00_E10_E01]
  simp only [tz1', tz2', tz5']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hmat, Zpd.E, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  all_goals try ring

lemma eval3_tz3 (A B C D : F) :
    Zpd.FzpdM2.eval3 (Zpd.FzpdM2.traceZeroAlpha A B C D)
      (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0)) =
      (-D) • Hmat := by
  rw [eval3_trip_E01_E10_E00]
  simp only [tz0, tz3', tz4']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hmat, Zpd.E, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  all_goals try ring

lemma eval3_tz4 (A B C D : F) :
    Zpd.FzpdM2.eval3 (Zpd.FzpdM2.traceZeroAlpha A B C D)
      (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 1) (Zpd.E 1 0)) =
      A • Hmat := by
  rw [eval3_trip_E01_E11_E10]
  simp only [tz0, tz3', tz4']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hmat, Zpd.E, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  all_goals try ring

lemma eval3_tz5 (A B C D : F) :
    Zpd.FzpdM2.eval3 (Zpd.FzpdM2.traceZeroAlpha A B C D)
      (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 1 1)) =
      B • Hmat := by
  rw [eval3_trip_E01_E10_E11]
  simp only [tz1', tz2', tz5']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hmat, Zpd.E, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  all_goals try ring


/-- Expansion of a traceless matrix in the basis `E₁₂, E₂₁, H`. -/
lemma eq_units_of_trace_zero (X : Zpd.M2 F) (h : Zpd.FzpdM2.traceM X = 0) :
    X = X 0 1 • (Zpd.E 0 1 : Zpd.M2 F) + X 1 0 • Zpd.E 1 0 + X 0 0 • Hmat := by
  simp only [Zpd.FzpdM2.traceM] at h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Zpd.E, Hmat, Matrix.sub_apply,
      smul_eq_mul]
  all_goals try linear_combination h

/-- For a nonzero form in the trace-zero plane, the image span is exactly the
space `sl₂(F)` of traceless matrices. -/
lemma rangeSpan_traceZero_eq_traceKer (A B C D : F)
    (hα : Zpd.FzpdM2.traceZeroAlpha A B C D ≠ 0) :
    Zpd.FZPDM2.rangeSpan
        (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 (Zpd.FzpdM2.traceZeroAlpha A B C D))) =
      LinearMap.ker (Zpd.FzpdM2.traceLM F) := by
  set α : Zpd.FzpdM2.P3c F := Zpd.FzpdM2.traceZeroAlpha A B C D
  let RS := Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α))
  have hCplus : Zpd.FzpdM2.Cplus α = 0 := by
    simp only [α, Zpd.FzpdM2.Cplus, tz0, tz3', tz4']
    ring
  have hCminus : Zpd.FzpdM2.Cminus α = 0 := by
    simp only [α, Zpd.FzpdM2.Cminus, tz1', tz2', tz5']
    ring
  have hle : RS ≤ LinearMap.ker (Zpd.FzpdM2.traceLM F) := by
    rw [show RS = Zpd.FZPDM2.rangeSpan
        (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) from rfl]
    rw [Zpd.FZPDM2.rangeSpan, Submodule.span_le]
    rintro y ⟨z, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Zpd.FzpdM2.traceLM_apply]
    have htr := trace_eval3 α z
    rw [hCplus, hCminus, zero_mul, zero_mul, add_zero] at htr
    rw [eval3_eq_toML3]
    exact htr
  have hE01 : (Zpd.E 0 1 : Zpd.M2 F) ∈ RS := E01_mem_rangeSpan hα
  have hE10 : (Zpd.E 1 0 : Zpd.M2 F) ∈ RS := E10_mem_rangeSpan hα
  -- The five evaluations giving scalar multiples of `H`.
  have hm1 : (A + D) • Hmat ∈ RS := by
    have h := eval_mem_rangeSpan α (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0))
    rw [eval3_eq_toML3, eval3_tz1] at h
    exact h
  have hm2 : (-C) • Hmat ∈ RS := by
    have h := eval_mem_rangeSpan α (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 1))
    rw [eval3_eq_toML3, eval3_tz2] at h
    exact h
  have hm3 : (-D) • Hmat ∈ RS := by
    have h := eval_mem_rangeSpan α (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0))
    rw [eval3_eq_toML3, eval3_tz3] at h
    exact h
  have hm4 : A • Hmat ∈ RS := by
    have h := eval_mem_rangeSpan α (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 1) (Zpd.E 1 0))
    rw [eval3_eq_toML3, eval3_tz4] at h
    exact h
  have hm5 : B • Hmat ∈ RS := by
    have h := eval_mem_rangeSpan α (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 1 1))
    rw [eval3_eq_toML3, eval3_tz5] at h
    exact h
  have hsome : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨hA, hB, hC, hD⟩ := h
    exact hα ((traceZeroAlpha_eq_zero_iff A B C D).mpr ⟨hA, hB, hC, hD⟩)
  have hH : Hmat ∈ RS := by
    by_cases h1 : A + D ≠ 0
    · have := Submodule.smul_mem RS (A + D)⁻¹ hm1
      rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
    · by_cases h2 : C ≠ 0
      · have hneg : -C ≠ 0 := neg_ne_zero.mpr h2
        have := Submodule.smul_mem RS (-C)⁻¹ hm2
        rwa [smul_smul, inv_mul_cancel₀ hneg, one_smul] at this
      · by_cases h3 : D ≠ 0
        · have hneg : -D ≠ 0 := neg_ne_zero.mpr h3
          have := Submodule.smul_mem RS (-D)⁻¹ hm3
          rwa [smul_smul, inv_mul_cancel₀ hneg, one_smul] at this
        · by_cases h4 : A ≠ 0
          · have := Submodule.smul_mem RS A⁻¹ hm4
            rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at this
          · have hB : B ≠ 0 := by
              rcases hsome with hA | hB | hC | hD
              · exact absurd hA h4
              · exact hB
              · exact absurd hC h2
              · exact absurd hD h3
            have := Submodule.smul_mem RS B⁻¹ hm5
            rwa [smul_smul, inv_mul_cancel₀ hB, one_smul] at this
  -- Show that `RS` contains the span of `E₁₂, E₂₁, H`.
  have hspan_le : Submodule.span F
      {(Zpd.E 0 1 : Zpd.M2 F), (Zpd.E 1 0 : Zpd.M2 F), Hmat} ≤ RS := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hE01
    · exact hE10
    · exact hH
  -- Conversely, every traceless matrix lies in that span.
  have hker_le : LinearMap.ker (Zpd.FzpdM2.traceLM F) ≤
      Submodule.span F {(Zpd.E 0 1 : Zpd.M2 F), (Zpd.E 1 0 : Zpd.M2 F), Hmat} := by
    intro X hX
    have htr : Zpd.FzpdM2.traceM X = 0 := by
      simpa [Zpd.FzpdM2.traceLM_apply] using hX
    rw [eq_units_of_trace_zero X htr]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  change RS = LinearMap.ker (Zpd.FzpdM2.traceLM F)
  apply le_antisymm hle
  exact le_trans hker_le hspan_le


/-- Every `2 × 2` matrix is the sum of its four matrix-unit coordinates. -/
lemma M2_eq_sum_units (X : Zpd.M2 F) :
    X = X 0 0 • (Zpd.E 0 0 : Zpd.M2 F) + X 0 1 • Zpd.E 0 1 +
      X 1 0 • Zpd.E 1 0 + X 1 1 • Zpd.E 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Zpd.E]

/-- Dividing a membership by a nonzero scalar. -/
lemma mem_of_smul_mem {V : Type*} [AddCommGroup V] [Module F V]
    {M : Submodule F V} {s : F} (hs : s ≠ 0) {v : V} (h : s • v ∈ M) : v ∈ M := by
  have h' := Submodule.smul_mem M s⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h'

/-- Two independent diagonal vectors in a subspace yield the two diagonal
matrix units. -/
lemma units_diag_mem {M : Submodule F (Zpd.M2 F)} {p q r s : F}
    (h1 : p • (Zpd.E 0 0 : Zpd.M2 F) + q • Zpd.E 1 1 ∈ M)
    (h2 : r • (Zpd.E 0 0 : Zpd.M2 F) + s • Zpd.E 1 1 ∈ M)
    (hdet : p * s - q * r ≠ 0) :
    (Zpd.E 0 0 : Zpd.M2 F) ∈ M ∧ (Zpd.E 1 1 : Zpd.M2 F) ∈ M := by
  let d : F := p * s - q * r
  have hd : d ≠ 0 := hdet
  have hE00 : (Zpd.E 0 0 : Zpd.M2 F) =
      (s / d) • (p • (Zpd.E 0 0 : Zpd.M2 F) + q • Zpd.E 1 1) +
        (-q / d) • (r • (Zpd.E 0 0 : Zpd.M2 F) + s • Zpd.E 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Zpd.E, d, smul_eq_mul]
    all_goals field_simp [hdet, mul_comm]; ring
  have hE11 : (Zpd.E 1 1 : Zpd.M2 F) =
      (-r / d) • (p • (Zpd.E 0 0 : Zpd.M2 F) + q • Zpd.E 1 1) +
        (p / d) • (r • (Zpd.E 0 0 : Zpd.M2 F) + s • Zpd.E 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Zpd.E, d, smul_eq_mul]
    all_goals field_simp [hdet, mul_comm]; ring
  constructor
  · rw [hE00]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  · rw [hE11]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- Membership of a diagonal evaluation in the image span. -/
lemma diag_eval_mem (α : Zpd.FzpdM2.P3c F) (z : Fin 3 → Zpd.M2 F)
    {p q : F}
    (h : Zpd.FzpdM2.eval3 α z =
      p • (Zpd.E 0 0 : Zpd.M2 F) + q • Zpd.E 1 1) :
    p • (Zpd.E 0 0 : Zpd.M2 F) + q • Zpd.E 1 1 ∈
      Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) := by
  have hv := eval_mem_rangeSpan α z
  rw [eval3_eq_toML3, h] at hv
  exact hv

/-- If the coefficient sum is nonzero, the image span is all of `M₂(F)`. -/
lemma rangeSpan_eq_top_of_sum3_ne_zero {α : Zpd.FzpdM2.P3c F}
    (hS : Zpd.FzpdM2.sum3 α ≠ 0) :
    Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) = ⊤ := by
  apply eq_top_iff.mpr
  intro X _
  let RS := Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α))
  have hval : Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)
      (Zpd.FZPDM2.singleAt3 0 ((Zpd.FzpdM2.sum3 α)⁻¹ • X)) = X := by
    rw [Zpd.FZPDM2.toML3_apply]
    rw [Zpd.FZPDM2.evalP3_single_slot]
    rw [coeffSum3_coeffP3]
    rw [smul_smul, mul_inv_cancel₀ hS, one_smul]
  have hmem : Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)
      (Zpd.FZPDM2.singleAt3 0 ((Zpd.FzpdM2.sum3 α)⁻¹ • X)) ∈ RS :=
    eval_mem_rangeSpan α _
  change X ∈ RS
  rw [← hval]
  exact hmem

/-- In the non-trace-zero case with `S = 0`, the image span is all of `M₂(F)`. -/
lemma rangeSpan_eq_top_of_sum3_zero_nonT {α : Zpd.FzpdM2.P3c F}
    (hS : Zpd.FzpdM2.sum3 α = 0)
    (hCp : Zpd.FzpdM2.Cplus α ≠ 0) :
    Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) = ⊤ := by
  let RS := Zpd.FZPDM2.rangeSpan (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α))
  have hE01 : (Zpd.E 0 1 : Zpd.M2 F) ∈ RS :=
    E01_mem_rangeSpan (by
      intro hzero
      have hCp0 : Zpd.FzpdM2.Cplus α = 0 := by simp [hzero, Zpd.FzpdM2.Cplus]
      exact hCp hCp0)
  -- We need nonzero α; derive it from Cplus ≠ 0.
  have hα : α ≠ 0 := by
    intro hzero
    apply hCp
    simp [hzero, Zpd.FzpdM2.Cplus]
  have hE10 : (Zpd.E 1 0 : Zpd.M2 F) ∈ RS := E10_mem_rangeSpan hα
  have hdiag : (Zpd.E 0 0 : Zpd.M2 F) ∈ RS ∧ (Zpd.E 1 1 : Zpd.M2 F) ∈ RS := by
    by_cases h0 : α 0 ≠ 0
    · have hD1d := diag_eval_mem α
        (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0))
        (eval3_trip_E00_E01_E10 α)
      have hD2d := diag_eval_mem α
        (trip3 (Zpd.E 1 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 1))
        (eval3_trip_E10_E01_E11 α)
      have hdet : (α 0 + α 3) * (α 0 + α 4) - α 4 * α 3 ≠ 0 := by
        have hEq : (α 0 + α 3) * (α 0 + α 4) - α 4 * α 3 =
            α 0 * Zpd.FzpdM2.Cplus α := by
          simp only [Zpd.FzpdM2.Cplus]; ring
        rw [hEq]
        exact mul_ne_zero h0 hCp
      exact units_diag_mem hD1d hD2d hdet
    · have hz0 : α 0 = 0 := by
        by_contra h; exact h0 h
      by_cases h3 : α 3 ≠ 0
      · have hD1d := diag_eval_mem α
          (trip3 (Zpd.E 0 0 : Zpd.M2 F) (Zpd.E 0 1) (Zpd.E 1 0))
          (eval3_trip_E00_E01_E10 α)
        have hD2d := diag_eval_mem α
          (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 1) (Zpd.E 1 0))
          (eval3_trip_E01_E11_E10 α)
        have hdet : (α 0 + α 3) * (α 3 + α 4) - α 4 * α 0 ≠ 0 := by
          have hEq : (α 0 + α 3) * (α 3 + α 4) - α 4 * α 0 =
              α 3 * Zpd.FzpdM2.Cplus α := by
            simp only [Zpd.FzpdM2.Cplus]; ring
          rw [hEq]
          exact mul_ne_zero h3 hCp
        exact units_diag_mem hD1d hD2d hdet
      · have hz3 : α 3 = 0 := by
          by_contra h; exact h3 h
        have h4 : α 4 ≠ 0 := by
          intro hz4
          apply hCp
          simp only [Zpd.FzpdM2.Cplus, hz0, hz3, hz4]
          ring
        have hD1d := diag_eval_mem α
          (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 0) (Zpd.E 0 0))
          (eval3_trip_E01_E10_E00 α)
        have hD2d := diag_eval_mem α
          (trip3 (Zpd.E 0 1 : Zpd.M2 F) (Zpd.E 1 1) (Zpd.E 1 0))
          (eval3_trip_E01_E11_E10 α)
        have hdet : (α 0 + α 4) * (α 3 + α 4) - α 3 * α 0 ≠ 0 := by
          have hEq : (α 0 + α 4) * (α 3 + α 4) - α 3 * α 0 =
              α 4 * Zpd.FzpdM2.Cplus α := by
            simp only [Zpd.FzpdM2.Cplus]; ring
          rw [hEq]
          exact mul_ne_zero h4 hCp
        exact units_diag_mem hD1d hD2d hdet
  apply eq_top_iff.mpr
  intro X _
  have hsum := M2_eq_sum_units X
  rw [show X = X 0 0 • (Zpd.E 0 0 : Zpd.M2 F) + X 0 1 • Zpd.E 0 1 +
      X 1 0 • Zpd.E 1 0 + X 1 1 • Zpd.E 1 1 from hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hdiag.1) (Submodule.smul_mem _ _ hE01))
    (Submodule.smul_mem _ _ hE10)) (Submodule.smul_mem _ _ hdiag.2)

/-- Every form satisfying `C₊ = C₋ = 0` is a trace-zero form. -/
lemma eq_traceZeroAlpha_of_Cplus_Cminus_eq_zero (α : Zpd.FzpdM2.P3c F)
    (hCp : Zpd.FzpdM2.Cplus α = 0) (hCm : Zpd.FzpdM2.Cminus α = 0) :
    α = Zpd.FzpdM2.traceZeroAlpha (α 0) (α 1) (α 2) (α 3) := by
  funext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change α 4 = -α 0 - α 3
    simp only [Zpd.FzpdM2.Cplus] at hCp
    linear_combination hCp
  · change α 5 = -α 1 - α 2
    simp only [Zpd.FzpdM2.Cminus] at hCm
    linear_combination hCm

/-- `sl₂(F)` has dimension `3`. -/
lemma finrank_traceKer : Module.finrank F
    (LinearMap.ker (Zpd.FzpdM2.traceLM F)) = 3 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Zpd.FzpdM2.traceLM F)
  have htop : LinearMap.range (Zpd.FzpdM2.traceLM F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨c • (Zpd.E 0 0 : Zpd.M2 F), ?_⟩
    simp [Zpd.FzpdM2.traceLM_apply, Zpd.FzpdM2.traceM, Zpd.E, smul_eq_mul]
  have hrange : Module.finrank F (LinearMap.range (Zpd.FzpdM2.traceLM F)) = 1 := by
    rw [htop, finrank_top]
    simp
  rw [hrange] at hrn
  have hM := Zpd.FZPDM2.finrank_M2 (F := F)
  rw [hM] at hrn
  have hk : (1 : ℕ) + Module.finrank F (LinearMap.ker (Zpd.FzpdM2.traceLM F)) =
      (1 : ℕ) + 3 := by
    rw [hrn]
  exact Nat.add_left_cancel hk

/-- Lemma `lem:image-rank` in the paper's coefficient convention. -/
theorem paper_lem_image_rank :
    Zpd.FzpdM2.Statement_image_rank := by
  intro F _ α hα
  constructor
  · intro hT
    have hCp : Zpd.FzpdM2.Cplus α = 0 := hT.1
    have hCm : Zpd.FzpdM2.Cminus α = 0 := hT.2
    have hαtz : α = Zpd.FzpdM2.traceZeroAlpha (α 0) (α 1) (α 2) (α 3) :=
      eq_traceZeroAlpha_of_Cplus_Cminus_eq_zero α hCp hCm
    have hα' : Zpd.FzpdM2.traceZeroAlpha (α 0) (α 1) (α 2) (α 3) ≠ 0 := by
      rwa [← hαtz]
    have hspan := rangeSpan_traceZero_eq_traceKer (α 0) (α 1) (α 2) (α 3) hα'
    have hrf : Zpd.FzpdM2.rf3 α = 3 := by
      change Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) = 3
      rw [Zpd.FZPDM2.rf]
      rw [hαtz, hspan]
      exact finrank_traceKer
    exact hrf
  · intro hnotT
    have hrf : Zpd.FzpdM2.rf3 α = 4 := by
      change Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) = 4
      rw [Zpd.FZPDM2.rf]
      by_cases hS : Zpd.FzpdM2.sum3 α = 0
      · have hCp : Zpd.FzpdM2.Cplus α ≠ 0 := by
          intro hc
          apply hnotT
          refine ⟨hc, ?_⟩
          have hsum := sum3_eq_Cplus_add_Cminus α
          rw [hS] at hsum
          rw [hc] at hsum
          simpa using hsum.symm
        have htop := rangeSpan_eq_top_of_sum3_zero_nonT hS hCp
        rw [htop, finrank_top, Zpd.FZPDM2.finrank_M2]
      · have htop := rangeSpan_eq_top_of_sum3_ne_zero hS
        rw [htop, finrank_top, Zpd.FZPDM2.finrank_M2]
    exact hrf

end Zpd.FZPDM2.PaperDeg3
