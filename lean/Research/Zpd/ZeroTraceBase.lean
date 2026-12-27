import Research.Zpd.FzpdM2DiagSlices
import Research.Zpd.FzpdM2G3Invariance
import Research.Zpd.FzpdM2SwarmBridge

/-!
# Shared framework for the zero-trace-pair theorem

This module defines the zero families, factor transforms and common reduction lemmas.
-/

open scoped BigOperators
open Matrix

namespace Zpd.FzpdM2.ZeroTrace

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

variable {F : Type*} [Field F]

/-- A matrix from its four row-major entries. -/
def mat (a b c d : F) : M2 F := !![a, b; c, d]

/-- The six words in the paper's order, expanded on a fixed triple. -/
lemma eval3_paper (α : P3c F) (a b c : M2 F) :
    eval3At α a b c =
      α 0 • (a * b * c) + α 1 • (a * c * b) + α 2 • (b * a * c) +
        α 3 • (b * c * a) + α 4 • (c * a * b) + α 5 • (c * b * a) := by
  rw [eval3At, DiagSlices.eval3_eq_sum_paper]
  simp only [Fin.sum_univ_six, DiagSlices.lexInv3_zero, DiagSlices.lexInv3_one,
    DiagSlices.lexInv3_two, DiagSlices.lexInv3_three, DiagSlices.lexInv3_four,
    DiagSlices.lexInv3_five, Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three,
    Zpd.w_four, Zpd.w_five, Zpd.wordEval,
    Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2, Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2,
    Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2, Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2,
    Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2, Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Existence of a zero with nonzero cyclic trace pair. -/
def Good (α : P3c F) : Prop :=
  ∃ a b c : M2 F, eval3At α a b c = 0 ∧ tracePair a b c ≠ (0, 0)

/-- The determinant occurring in the first explicit family. -/
def D0 (α : P3c F) : F := α 2 * (α 0 + α 3) - α 4 * (α 1 + α 5)

/-- Auxiliary factors in the trace formula of the polynomial family. -/
def G3 (α : P3c F) : F := α 0 * α 3 - α 1 * α 4 - α 1 * α 5 + α 2 * α 3

def H4 (α : P3c F) : F :=
  α 1 * α 2 * α 3 + α 1 * α 2 * α 4 + α 1 * α 3 * α 4 + α 2 * α 3 * α 4

def HH (α : P3c F) : F := α 0 * α 2 * α 3 + α 1 * α 4 * α 5

def ww (α : P3c F) : F := α 2 + α 4

def P1 (α : P3c F) : F := ww α * D0 α * G3 α * H4 α

def W (α : P3c F) : F := ww α * HH α

/-- Parameters of the polynomial zero family. -/
def pB0 (α : P3c F) : F :=
  α 2 * (α 1 + α 4) * α 3 - α 1 * (-α 4 * (α 2 + α 3))

def pZ (α : P3c F) : F := α 1 * (α 4 + α 5) - (α 0 + α 2) * α 3

def pB3 (α : P3c F) : F :=
  (α 0 + α 2) * (-α 4 * (α 2 + α 3)) - α 2 * (α 1 + α 4) * (α 4 + α 5)

def pC1 (α : P3c F) : F := -(sum3 α) * pB0 α * pZ α * D0 α

/-- The three matrices of the polynomial zero family. -/
def pA (F : Type*) [Field F] : M2 F := mat 1 0 0 0

def pB (α : P3c F) : M2 F :=
  mat (pB0 α * D0 α) (α 2 * pC1 α) (-α 4) (pB3 α * D0 α)

def pC (α : P3c F) : M2 F := mat (pZ α * D0 α) (pC1 α) 1 0

/-- Two elementary identities for the cyclic trace forms. -/
lemma D0_sub_eq (α : P3c F) : sum3 α * α 2 - D0 α = ww α * Cminus α := by
  simp only [D0, ww, Cminus, sum3, Fin.sum_univ_six]
  ring

lemma D0_add_eq (α : P3c F) : D0 α + sum3 α * α 4 = ww α * Cplus α := by
  simp only [D0, ww, Cplus, sum3, Fin.sum_univ_six]
  ring

/-- The product of the two main parameters is `-G₃H₄`. -/
lemma pB0_mul_pZ (α : P3c F) : pB0 α * pZ α = -(G3 α * H4 α) := by
  simp only [pB0, pZ, G3, H4]
  ring

/-- The two off-diagonal vanishing relations of the polynomial family. -/
lemma p_rel01 (α : P3c F) :
    pB0 α * (α 0 + α 2) + pB3 α * α 1 + pZ α * α 1 * α 2 +
      pZ α * α 2 * α 4 = 0 := by
  simp only [pB0, pB3, pZ]
  ring

lemma p_rel10 (α : P3c F) :
    -pB0 α * (α 4 + α 5) - pB3 α * α 3 + pZ α * α 2 * α 4 +
      pZ α * α 3 * α 4 = 0 := by
  simp only [pB0, pB3, pZ]
  ring

/-- The polynomial family is a zero for every coefficient vector. -/
lemma p_zero (α : P3c F) : eval3At α (pA F) (pB α) (pC α) = 0 := by
  rw [eval3_paper]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [pA, pB, pC, pC1, D0, sum3, Fin.sum_univ_six, mat,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add]
    ring
  · simp only [pA, pB, pC, pC1, mat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
      zero_mul, one_mul, add_zero, zero_add]
    linear_combination (-pB0 α * D0 α ^ 2 * sum3 α * pZ α) * p_rel01 α
  · simp only [pA, pB, pC, pC1, mat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
      zero_mul, one_mul, add_zero, zero_add]
    linear_combination (-D0 α) * p_rel10 α
  · simp only [pA, pB, pC, pC1, mat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
      zero_mul, one_mul, add_zero, zero_add]
    ring

/-- Its trace pair is `P₁ (C₋, -C₊)`. -/
lemma p_trace (α : P3c F) :
    tracePair (pA F) (pB α) (pC α) =
      (P1 α * Cminus α, -(P1 α * Cplus α)) := by
  apply Prod.ext
  · simp only [tracePair, pA, pB, pC, pC1, mat, traceM, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, P1]
    linear_combination
      (-D0 α * (sum3 α * α 2 - D0 α)) * pB0_mul_pZ α +
        (D0 α * G3 α * H4 α) * D0_sub_eq α
  · simp only [tracePair, pA, pB, pC, pC1, mat, traceM, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, P1]
    linear_combination
      (D0 α * (D0 α + sum3 α * α 4)) * pB0_mul_pZ α +
        (-D0 α * G3 α * H4 α) * D0_add_eq α

/-- A nonzero scalar multiple of `(C₋, -C₊)` is nonzero when `C₊ + C₋` is. -/
lemma scaled_trace_ne {P cp cm : F} (hP : P ≠ 0) (hs : cp + cm ≠ 0) :
    (P * cm, -(P * cp)) ≠ (0, 0) := by
  intro h
  have h1 : P * cm = 0 := congrArg Prod.fst h
  have h2 : -(P * cp) = 0 := congrArg Prod.snd h
  have hcm : cm = 0 := (mul_eq_zero.mp h1).resolve_left hP
  have hcp : cp = 0 := by
    have hz : P * cp = 0 := neg_eq_zero.mp h2
    exact (mul_eq_zero.mp hz).resolve_left hP
  exact hs (by rw [hcp, hcm, add_zero])

/-- The polynomial family gives a good triple whenever `P₁ ≠ 0` and `S ≠ 0`. -/
lemma good_of_P1_ne (α : P3c F) (hP : P1 α ≠ 0) (hS : sum3 α ≠ 0) : Good α := by
  refine ⟨pA F, pB α, pC α, p_zero α, ?_⟩
  rw [p_trace]
  apply scaled_trace_ne hP
  rw [← sum3_eq_Cplus_add_Cminus]
  exact hS

/-- Parameters of the denominator-free second polynomial family. -/
def hR1 (α : P3c F) : F :=
  -(α 0 + α 2) * sum3 α + (α 1 + α 4) * α 2 * D0 α

def hR2 (α : P3c F) : F :=
  -(α 4 + α 5) * sum3 α - (α 2 + α 3) * α 4 * D0 α

def hRb3 (α : P3c F) : F := α 4 * α 5 * hR1 α + α 0 * α 2 * hR2 α

def hRc3 (α : P3c F) : F := α 3 * hR1 α - α 1 * hR2 α

/-- The three matrices obtained by clearing denominators in family H. -/
def hB (α : P3c F) : M2 F :=
  mat (sum3 α * HH α) (α 2 * (sum3 α * HH α))
    (-α 4 * (sum3 α * HH α)) (hRb3 α)

def hC (α : P3c F) : M2 F :=
  mat (-D0 α * HH α) (sum3 α * HH α) (sum3 α * HH α) (hRc3 α)

/-- The two off-diagonal vanishing relations after clearing denominators. -/
lemma h_rel01 (α : P3c F) :
    -D0 α * HH α * α 1 * α 2 - D0 α * HH α * α 2 * α 4 +
      HH α * sum3 α * (α 0 + α 2) + hR1 α * HH α = 0 := by
  simp only [D0, HH, hR1, sum3, Fin.sum_univ_six]
  ring

lemma h_rel10 (α : P3c F) :
    D0 α * HH α * α 2 * α 4 + D0 α * HH α * α 3 * α 4 +
      HH α * sum3 α * (α 4 + α 5) + hR2 α * HH α = 0 := by
  simp only [D0, HH, hR2, sum3, Fin.sum_univ_six]
  ring

lemma HH_eq (α : P3c F) : HH α = α 0 * α 2 * α 3 + α 1 * α 4 * α 5 := rfl

/-- The denominator-free H family is a zero for every coefficient vector. -/
lemma h_zero (α : P3c F) : eval3At α (pA F) (hB α) (hC α) = 0 := by
  rw [eval3_paper]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [pA, hB, hC, hRb3, hRc3, D0, HH, sum3, Fin.sum_univ_six, mat,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add]
    ring
  · simp only [pA, hB, hC, hRb3, hRc3, mat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
      zero_mul, one_mul, add_zero, zero_add]
    linear_combination (HH α * sum3 α) * h_rel01 α +
      (-sum3 α * HH α * hR1 α) * HH_eq α
  · simp only [pA, hB, hC, hRb3, hRc3, mat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
      zero_mul, one_mul, add_zero, zero_add]
    linear_combination (HH α * sum3 α) * h_rel10 α +
      (-sum3 α * HH α * hR2 α) * HH_eq α
  · simp only [pA, hB, hC, hRb3, hRc3, mat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
      zero_mul, one_mul, add_zero, zero_add]
    ring

/-- Its trace pair is `w S H² (C₋, -C₊)`. -/
lemma h_trace (α : P3c F) :
    tracePair (pA F) (hB α) (hC α) =
      ((ww α * sum3 α * HH α ^ 2) * Cminus α,
        -((ww α * sum3 α * HH α ^ 2) * Cplus α)) := by
  apply Prod.ext
  · simp only [tracePair, pA, hB, hC, hRb3, hRc3, mat, traceM, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
    linear_combination (HH α ^ 2 * sum3 α) * D0_sub_eq α
  · simp only [tracePair, pA, hB, hC, hRb3, hRc3, mat, traceM, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
    linear_combination (-HH α ^ 2 * sum3 α) * D0_add_eq α

/-- The H family gives a good triple whenever `S ≠ 0` and `wH ≠ 0`. -/
lemma good_of_W_ne (α : P3c F) (hW : W α ≠ 0) (hS : sum3 α ≠ 0) : Good α := by
  have hw : ww α ≠ 0 := fun hw => hW (by rw [W, hw, zero_mul])
  have hH : HH α ≠ 0 := fun hH => hW (by rw [W, hH, mul_zero])
  have hP : ww α * sum3 α * HH α ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hw hS) (pow_ne_zero 2 hH)
  refine ⟨pA F, hB α, hC α, h_zero α, ?_⟩
  rw [h_trace]
  apply scaled_trace_ne hP
  rw [← sum3_eq_Cplus_add_Cminus]
  exact hS

/-- The singular `2 × 2` matrix used in the determinant-zero branch. -/
def dM (α : P3c F) : Matrix (Fin 2) (Fin 2) F :=
  !![α 0 + α 3, α 1 + α 5; α 4, α 2]

lemma dM_det (α : P3c F) : (dM α).det = D0 α := by
  simp only [dM, Matrix.det_fin_two, D0, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The two matrices multiplied on the right of `E₀₀` in the D₀ branch. -/
def dB (X Y : F) : M2 F := mat 0 X Y 0

def dC (F : Type*) [Field F] : M2 F := mat 0 1 1 0

lemma d_trace (X Y : F) : tracePair (pA F) (dB X Y) (dC F) = (X, Y) := by
  apply Prod.ext <;>
    simp only [tracePair, pA, dB, dC, mat, traceM, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add] <;> ring

/-- If `D₀ = 0`, a nonzero kernel vector gives a good triple. -/
lemma good_of_D0_eq (α : P3c F) (hD : D0 α = 0) : Good α := by
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (dM α).det = 0 by rw [dM_det, hD])
  have h0 := congrFun hMv 0
  have h1 := congrFun hMv 1
  simp only [dM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1
  refine ⟨pA F, dB (v 0) (v 1), dC F, ?_, ?_⟩
  · rw [eval3_paper]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [pA, dB, dC, mat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
      linear_combination h0
    · simp only [pA, dB, dC, mat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add] <;>
      ring
    · simp only [pA, dB, dC, mat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add] <;>
      ring
    · simp only [pA, dB, dC, mat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add]
      linear_combination h1
  · rw [d_trace]
    intro hpair
    apply hv
    funext i
    fin_cases i
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair

/-- The six coefficient permutations in the order of the covering table. -/
def beta (i : Fin 6) (α : P3c F) : P3c F := match i.val with
  | 0 => α
  | 1 => ![α 1, α 0, α 4, α 5, α 2, α 3]
  | 2 => ![α 2, α 3, α 0, α 1, α 5, α 4]
  | 3 => ![α 4, α 5, α 1, α 0, α 3, α 2]
  | 4 => ![α 3, α 2, α 5, α 4, α 0, α 1]
  | _ => ![α 5, α 4, α 3, α 2, α 1, α 0]

/-- Evaluation on a permuted coefficient vector is evaluation at permuted inputs. -/
lemma eval3_beta (i : Fin 6) (α : P3c F) (a b c : M2 F) :
    eval3At (beta i α) a b c = match i.val with
      | 0 => eval3At α a b c
      | 1 => eval3At α a c b
      | 2 => eval3At α b a c
      | 3 => eval3At α b c a
      | 4 => eval3At α c a b
      | _ => eval3At α c b a := by
  fin_cases i <;> simp only [beta, eval3_paper, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val, Matrix.cons_val_zero',
    Matrix.head_cons, Matrix.tail_cons] <;> module

/-- The coefficient permutations preserve the coefficient sum. -/
lemma sum3_beta (i : Fin 6) (α : P3c F) : sum3 (beta i α) = sum3 α := by
  fin_cases i <;> simp only [beta, sum3, Fin.sum_univ_six, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val, Matrix.cons_val_zero',
    Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- A cyclic trace identity in a form convenient for the transport cases. -/
lemma trace_pair_bac (a b c : M2 F) : tracePair b a c = (tracePair a b c).swap := by
  apply Prod.ext <;>
    simp only [tracePair, traceM, Matrix.mul_apply, Fin.sum_univ_two,
      Prod.fst, Prod.snd, Prod.swap] <;> ring

lemma trace_pair_bca (a b c : M2 F) : tracePair b c a = tracePair a b c := by
  apply Prod.ext <;>
    simp only [tracePair, traceM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma trace_pair_cab (a b c : M2 F) : tracePair c a b = tracePair a b c := by
  apply Prod.ext <;>
    simp only [tracePair, traceM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma trace_pair_cba (a b c : M2 F) : tracePair c b a = (tracePair a b c).swap := by
  apply Prod.ext <;>
    simp only [tracePair, traceM, Matrix.mul_apply, Fin.sum_univ_two,
      Prod.fst, Prod.snd, Prod.swap] <;> ring

/-- Good triples transport back through every coefficient permutation. -/
lemma good_beta (i : Fin 6) (α : P3c F) (h : Good (beta i α)) : Good α := by
  obtain ⟨a, b, c, hz, ht⟩ := h
  fin_cases i
  · exact ⟨a, b, c, by rwa [eval3_beta] at hz, ht⟩
  · refine ⟨a, c, b, by rwa [eval3_beta] at hz, ?_⟩
    rw [show tracePair a c b = (tracePair a b c).swap from rfl]
    exact fun heq => ht (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  · refine ⟨b, a, c, by rwa [eval3_beta] at hz, ?_⟩
    rw [trace_pair_bac]
    exact fun heq => ht (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  · refine ⟨b, c, a, by rwa [eval3_beta] at hz, ?_⟩
    rwa [trace_pair_bca]
  · refine ⟨c, a, b, by rwa [eval3_beta] at hz, ?_⟩
    rwa [trace_pair_cab]
  · refine ⟨c, b, a, by rwa [eval3_beta] at hz, ?_⟩
    rw [trace_pair_cba]
    exact fun heq => ht (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))

/-- The eighteen polynomial factors of the covering certificate. -/
def fac (n : Fin 18) (α : P3c F) : F := ![
  α 0 + α 5,
  α 1 + α 3,
  α 2 + α 4,
  α 0 * α 1 + α 0 * α 2 - α 3 * α 5 - α 4 * α 5,
  α 0 * α 1 + α 0 * α 4 - α 2 * α 5 - α 3 * α 5,
  α 0 * α 1 + α 1 * α 2 - α 3 * α 4 - α 3 * α 5,
  α 0 * α 1 + α 1 * α 4 - α 2 * α 3 - α 3 * α 5,
  α 0 * α 2 + α 0 * α 3 - α 1 * α 5 - α 4 * α 5,
  α 0 * α 2 + α 1 * α 2 - α 3 * α 4 - α 4 * α 5,
  α 0 * α 2 - α 1 * α 4 + α 2 * α 3 - α 4 * α 5,
  α 0 * α 3 - α 1 * α 4 - α 1 * α 5 + α 2 * α 3,
  α 0 * α 4 + α 1 * α 4 - α 2 * α 3 - α 2 * α 5,
  α 0 * α 1 * α 2 + α 3 * α 4 * α 5,
  α 0 * α 1 * α 3 + α 0 * α 1 * α 5 + α 0 * α 3 * α 5 + α 1 * α 3 * α 5,
  α 0 * α 1 * α 4 + α 2 * α 3 * α 5,
  α 0 * α 2 * α 3 + α 1 * α 4 * α 5,
  α 0 * α 2 * α 4 + α 0 * α 2 * α 5 + α 0 * α 4 * α 5 + α 2 * α 4 * α 5,
  α 1 * α 2 * α 3 + α 1 * α 2 * α 4 + α 1 * α 3 * α 4 + α 2 * α 3 * α 4] n

/-- The transform table for the determinant. -/
lemma D0_beta (i : Fin 6) (α : P3c F) : D0 (beta i α) = match i.val with
  | 0 => fac 9 α
  | 1 => -fac 9 α
  | 2 => fac 3 α
  | 3 => fac 6 α
  | 4 => -fac 3 α
  | _ => -fac 6 α := by
  fin_cases i <;> simp only [D0, beta, fac, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val, Matrix.cons_val_zero',
    Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The transform table for the polynomial-family trace factor. -/
lemma P1_beta (i : Fin 6) (α : P3c F) : P1 (beta i α) = match i.val with
  | 0 => fac 2 α * fac 9 α * fac 10 α * fac 17 α
  | 1 => fac 2 α * fac 7 α * fac 9 α * fac 16 α
  | 2 => fac 0 α * fac 3 α * fac 5 α * fac 13 α
  | 3 => fac 1 α * fac 4 α * fac 6 α * fac 13 α
  | 4 => fac 0 α * fac 3 α * fac 8 α * fac 16 α
  | _ => fac 1 α * fac 6 α * fac 11 α * fac 17 α := by
  fin_cases i <;> simp only [P1, ww, D0, G3, H4, beta, fac, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val, Matrix.cons_val_zero',
    Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The transform table for the H-family factor. -/
lemma W_beta (i : Fin 6) (α : P3c F) : W (beta i α) = match i.val with
  | 0 | 1 => fac 2 α * fac 15 α
  | 2 | 4 => fac 0 α * fac 12 α
  | _ => fac 1 α * fac 14 α := by
  fin_cases i <;> simp only [W, ww, HH, beta, fac, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val, Matrix.cons_val_zero',
    Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The nine products in the covering identity. -/
def Qfac (k : Fin 9) (α : P3c F) : F := ![
  fac 0 α * fac 5 α * fac 13 α,
  fac 0 α * fac 8 α * fac 16 α,
  fac 0 α * fac 12 α,
  fac 1 α * fac 4 α * fac 13 α,
  fac 1 α * fac 11 α * fac 17 α,
  fac 1 α * fac 14 α,
  fac 2 α * fac 7 α * fac 16 α,
  fac 2 α * fac 10 α * fac 17 α,
  fac 2 α * fac 15 α] k

/-- If there is no good triple, every transformed family is unavailable. -/
lemma bad_data (α : P3c F) (hS : sum3 α ≠ 0) (hNo : ¬ Good α) (i : Fin 6) :
    D0 (beta i α) ≠ 0 ∧ P1 (beta i α) = 0 ∧ W (beta i α) = 0 := by
  have hSb : sum3 (beta i α) ≠ 0 := by rw [sum3_beta]; exact hS
  have hNb : ¬ Good (beta i α) := fun hg => hNo (good_beta i α hg)
  have hD : D0 (beta i α) ≠ 0 := fun hD => hNb (good_of_D0_eq _ hD)
  have hP : P1 (beta i α) = 0 := by
    by_contra hP
    exact hNb (good_of_P1_ne _ hP hSb)
  have hW : W (beta i α) = 0 := by
    by_contra hW
    exact hNb (good_of_W_ne _ hW hSb)
  exact ⟨hD, hP, hW⟩

/-- Nonvanishing of the three determinant factors. -/
lemma fac3_ne_of_bad (α : P3c F) (hS : sum3 α ≠ 0) (hNo : ¬ Good α) : fac 3 α ≠ 0 := by
  have h := (bad_data α hS hNo 2).1
  rw [D0_beta] at h
  change fac 3 α ≠ 0 at h
  exact h

lemma fac6_ne_of_bad (α : P3c F) (hS : sum3 α ≠ 0) (hNo : ¬ Good α) : fac 6 α ≠ 0 := by
  have h := (bad_data α hS hNo 3).1
  rw [D0_beta] at h
  change fac 6 α ≠ 0 at h
  exact h

lemma fac9_ne_of_bad (α : P3c F) (hS : sum3 α ≠ 0) (hNo : ¬ Good α) : fac 9 α ≠ 0 := by
  have h := (bad_data α hS hNo 0).1
  rw [D0_beta] at h
  change fac 9 α ≠ 0 at h
  exact h

/-- All nine products vanish when no transformed family applies. -/
lemma Qfac_zero_of_bad (α : P3c F) (hS : sum3 α ≠ 0) (hNo : ¬ Good α)
    (k : Fin 9) : Qfac k α = 0 := by
  have h3 := fac3_ne_of_bad α hS hNo
  have h6 := fac6_ne_of_bad α hS hNo
  have h9 := fac9_ne_of_bad α hS hNo
  fin_cases k
  · change fac 0 α * fac 5 α * fac 13 α = 0
    have hp := (bad_data α hS hNo 2).2.1
    rw [P1_beta] at hp
    change fac 0 α * fac 3 α * fac 5 α * fac 13 α = 0 at hp
    have hp' : (fac 0 α * fac 5 α * fac 13 α) * fac 3 α = 0 := by
      calc
        _ = fac 0 α * fac 3 α * fac 5 α * fac 13 α := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hp').resolve_right h3
  · change fac 0 α * fac 8 α * fac 16 α = 0
    have hp := (bad_data α hS hNo 4).2.1
    rw [P1_beta] at hp
    change fac 0 α * fac 3 α * fac 8 α * fac 16 α = 0 at hp
    have hp' : (fac 0 α * fac 8 α * fac 16 α) * fac 3 α = 0 := by
      calc
        _ = fac 0 α * fac 3 α * fac 8 α * fac 16 α := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hp').resolve_right h3
  · change fac 0 α * fac 12 α = 0
    have hw := (bad_data α hS hNo 2).2.2
    rw [W_beta] at hw
    change fac 0 α * fac 12 α = 0 at hw
    exact hw
  · change fac 1 α * fac 4 α * fac 13 α = 0
    have hp := (bad_data α hS hNo 3).2.1
    rw [P1_beta] at hp
    change fac 1 α * fac 4 α * fac 6 α * fac 13 α = 0 at hp
    have hp' : (fac 1 α * fac 4 α * fac 13 α) * fac 6 α = 0 := by
      calc
        _ = fac 1 α * fac 4 α * fac 6 α * fac 13 α := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hp').resolve_right h6
  · change fac 1 α * fac 11 α * fac 17 α = 0
    have hp := (bad_data α hS hNo 5).2.1
    rw [P1_beta] at hp
    change fac 1 α * fac 6 α * fac 11 α * fac 17 α = 0 at hp
    have hp' : (fac 1 α * fac 11 α * fac 17 α) * fac 6 α = 0 := by
      calc
        _ = fac 1 α * fac 6 α * fac 11 α * fac 17 α := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hp').resolve_right h6
  · change fac 1 α * fac 14 α = 0
    have hw := (bad_data α hS hNo 3).2.2
    rw [W_beta] at hw
    change fac 1 α * fac 14 α = 0 at hw
    exact hw
  · change fac 2 α * fac 7 α * fac 16 α = 0
    have hp := (bad_data α hS hNo 1).2.1
    rw [P1_beta] at hp
    change fac 2 α * fac 7 α * fac 9 α * fac 16 α = 0 at hp
    have hp' : (fac 2 α * fac 7 α * fac 16 α) * fac 9 α = 0 := by
      calc
        _ = fac 2 α * fac 7 α * fac 9 α * fac 16 α := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hp').resolve_right h9
  · change fac 2 α * fac 10 α * fac 17 α = 0
    have hp := (bad_data α hS hNo 0).2.1
    rw [P1_beta] at hp
    change fac 2 α * fac 9 α * fac 10 α * fac 17 α = 0 at hp
    have hp' : (fac 2 α * fac 10 α * fac 17 α) * fac 9 α = 0 := by
      calc
        _ = fac 2 α * fac 9 α * fac 10 α * fac 17 α := by ring
        _ = 0 := hp
    exact (mul_eq_zero.mp hp').resolve_right h9
  · change fac 2 α * fac 15 α = 0
    have hw := (bad_data α hS hNo 0).2.2
    rw [W_beta] at hw
    change fac 2 α * fac 15 α = 0 at hw
    exact hw

end Zpd.FzpdM2.ZeroTrace
