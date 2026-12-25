import Research.Zpd.Dim7Kernels
import Research.Zpd.Dim7Invariants

/-!
# Kernel certificates for the thirteen explicit seven-dimensional models

This file links the structure-constant algebras `Zpd.Dim7.R2`, ..., `Zpd.Dim7.Ndist`
to the matrix slice kernels of `thm:kernels`.  For each model it gives explicit
three-dimensional complements `X1` and `Y1` of the two annihilators, evaluates
the multiplication slice `beta6` on the actual multiplication table, and proves
that its kernel is the corresponding normal form (or is left-right equivalent
to it).

Two corrections to the basis choices displayed in the paper proof of
`thm:kernels` are incorporated:

* for `R_4i` and `R_4p`, the paper's displayed triples cannot span `A^2`:
  the slice has rank three (kernel dimension six).  The valid complements used
  here are `X1 = <e,y,u1>` with `Y1 = <e,x,u2>` for `R_4i` and `<e,x,u1>` for
  `R_4p`;
* for the nilpotent classes the complements of the annihilators depend on the
  class.  The displayed set `<x,y,x^2,xy>` has four elements and is not a
  three-dimensional complement.  The corrected class-dependent complements are
  recorded explicitly below.
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

open Zpd.Dim7
open scoped BigOperators

namespace ZpdDim7Cert

variable {K : Type*} [Field K]

/-! ## Generic slice and assembly lemmas -/

lemma mul_bvec_apply (A : Alg7 K) (i j k : Fin 7) :
    A.mul (bvec i) (bvec j) k = A.c i j k := by
  simp only [Alg7.mul_apply, bvec, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul]
    · intro b _ hb
      simp only [hb, ↓reduceIte, mul_zero, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    simp only [ha, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The multiplication slice of an algebra on the ordered bases
`(x0,x1,x2)` and `(y0,y1,y2)`, as a linear map `M3 K -> K^7`. -/
noncomputable def beta6 (A : Alg7 K) (x0 x1 x2 y0 y1 y2 : Fin 7 → K) :
    ZpdDim7.M3 K →ₗ[K] (Fin 7 → K) where
  toFun M :=
    M 0 0 • A.mul x0 y0 + M 0 1 • A.mul x0 y1 + M 0 2 • A.mul x0 y2 +
    M 1 0 • A.mul x1 y0 + M 1 1 • A.mul x1 y1 + M 1 2 • A.mul x1 y2 +
    M 2 0 • A.mul x2 y0 + M 2 1 • A.mul x2 y1 + M 2 2 • A.mul x2 y2
  map_add' := by
    intro M N
    simp only [Matrix.add_apply, add_smul]
    ac_rfl
  map_smul' := by
    intro c M
    simp only [Matrix.smul_apply, smul_eq_mul, smul_smul, smul_add, RingHom.id_apply]

/-- Assemble a linear combination along a five-tuple of standard basis vectors. -/
def assemble (out : Fin 5 → Fin 7) (b : Fin 5 → K) : Fin 7 → K :=
  ∑ k : Fin 5, b k • bvec (out k)

lemma bvec_eq_self (i : Fin 7) : bvec (K := K) i i = 1 := by
  simp only [bvec, Pi.single_eq_same]

lemma bvec_of_ne {i j : Fin 7} (h : j ≠ i) : bvec (K := K) i j = 0 := by
  simp only [bvec, Pi.single_eq_of_ne h]

lemma assemble_apply {out : Fin 5 → Fin 7} (hout : Function.Injective out)
    (b : Fin 5 → K) (k : Fin 5) :
    (assemble out b) (out k) = b k := by
  simp only [assemble, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · rw [bvec_eq_self, mul_one]
  · intro l _ hl
    have hne : out k ≠ out l := fun hh => hl (hout hh).symm
    rw [bvec_of_ne hne, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma assemble_zero_iff {out : Fin 5 → Fin 7} (hout : Function.Injective out)
    (b : Fin 5 → K) : assemble out b = 0 ↔ b = 0 := by
  constructor
  · intro h
    funext k
    have hcoord := congrFun h (out k)
    rw [assemble_apply hout b k] at hcoord
    exact hcoord
  · intro h
    rw [h]
    simp only [assemble, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-! ## Index embeddings used for the five output vectors -/

def outId : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
def outR3a : Fin 5 → Fin 7 := ![0, 2, 1, 3, 4]
def outR3b : Fin 5 → Fin 7 := ![0, 1, 2, 4, 3]
def outR4 : Fin 5 → Fin 7 := ![0, 1, 2, 5, 6]
def outR6 : Fin 5 → Fin 7 := ![0, 3, 4, 5, 6]
def outN : Fin 5 → Fin 7 := ![2, 3, 4, 5, 6]
def outNnl : Fin 5 → Fin 7 := ![5, 4, 3, 2, 6]

lemma outId_eq : outId = Fin.castLE (by norm_num : 5 ≤ 7) := by
  funext i; fin_cases i <;> rfl
lemma outR3a_eq : outR3a = (Fin.castLE (by norm_num : 5 ≤ 7)) ∘ (Equiv.swap (1 : Fin 5) 2) := by
  funext i; fin_cases i <;> rfl
lemma outR3b_eq : outR3b = (Fin.castLE (by norm_num : 5 ≤ 7)) ∘ (Equiv.swap (3 : Fin 5) 4) := by
  funext i; fin_cases i <;> rfl
lemma outR4_eq : outR4 = fun i : Fin 5 => (4 : Fin 7).succAbove ((3 : Fin 6).succAbove i) := by
  funext i; fin_cases i <;> rfl
lemma outR6_eq : outR6 = fun i : Fin 5 => (1 : Fin 7).succAbove ((1 : Fin 6).succAbove i) := by
  funext i; fin_cases i <;> rfl
lemma outN_eq : outN = fun i : Fin 5 => (0 : Fin 7).succAbove ((0 : Fin 6).succAbove i) := by
  funext i; fin_cases i <;> rfl
lemma outNnl_eq : outNnl = fun i : Fin 5 =>
    outN ((Equiv.swap (0 : Fin 5) 3) ((Equiv.swap (1 : Fin 5) 2) i)) := by
  funext i; fin_cases i <;> rfl

lemma outId_inj : Function.Injective outId := by
  rw [outId_eq]
  exact Fin.castLE_injective (by norm_num : 5 ≤ 7)
lemma outR3a_inj : Function.Injective outR3a := by
  rw [outR3a_eq]
  exact (Fin.castLE_injective (by norm_num : 5 ≤ 7)).comp (Equiv.injective _)
lemma outR3b_inj : Function.Injective outR3b := by
  rw [outR3b_eq]
  exact (Fin.castLE_injective (by norm_num : 5 ≤ 7)).comp (Equiv.injective _)
lemma outR4_inj : Function.Injective outR4 := by
  rw [outR4_eq]
  exact (Fin.succAbove_right_injective (p := (4 : Fin 7))).comp
    (Fin.succAbove_right_injective (p := (3 : Fin 6)))
lemma outR6_inj : Function.Injective outR6 := by
  rw [outR6_eq]
  exact (Fin.succAbove_right_injective (p := (1 : Fin 7))).comp
    (Fin.succAbove_right_injective (p := (1 : Fin 6)))
lemma outN_inj : Function.Injective outN := by
  rw [outN_eq]
  exact (Fin.succAbove_right_injective (p := (0 : Fin 7))).comp
    (Fin.succAbove_right_injective (p := (0 : Fin 6)))
lemma outNnl_inj : Function.Injective outNnl := by
  rw [outNnl_eq]
  exact outN_inj.comp ((Equiv.injective _).comp (Equiv.injective _))

/-! ## Model-by-model product evaluations and slice kernels -/

/-! ### Model `R2` -/
lemma prod_R2_00 : (R2 (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_01 : (R2 (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_02 : (R2 (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_10 : (R2 (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_11 : (R2 (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_12 : (R2 (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_20 : (R2 (K := K)).mul (bvec 4) (bvec 0) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_21 : (R2 (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R2_22 : (R2 (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R2_eq (M : ZpdDim7.M3 K) :
    beta6 (R2 (K := K)) (bvec 0) (bvec 3) (bvec 4)
      (bvec 0) (bvec 1) (bvec 2) M =
      assemble outId (ZpdDim7.betaR2 (K := K) M) := by
  change ((M 0 0 • (R2 (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R2 (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R2 (K := K)).mul (bvec 0) (bvec 2)) +
    (M 1 0 • (R2 (K := K)).mul (bvec 3) (bvec 0)) +
    (M 1 1 • (R2 (K := K)).mul (bvec 3) (bvec 1)) +
    (M 1 2 • (R2 (K := K)).mul (bvec 3) (bvec 2)) +
    (M 2 0 • (R2 (K := K)).mul (bvec 4) (bvec 0)) +
    (M 2 1 • (R2 (K := K)).mul (bvec 4) (bvec 1)) +
    (M 2 2 • (R2 (K := K)).mul (bvec 4) (bvec 2))) = _
  rw [prod_R2_00, prod_R2_01, prod_R2_02, prod_R2_10, prod_R2_11, prod_R2_12, prod_R2_20, prod_R2_21, prod_R2_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outId, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR2, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R2 :
    LinearMap.ker (beta6 (R2 (K := K)) (bvec 0) (bvec 3) (bvec 4)
      (bvec 0) (bvec 1) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaR2 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R2_eq]
  exact assemble_zero_iff outId_inj _

theorem kernel_R2_from_alg7 :
    LinearMap.ker (beta6 (R2 (K := K)) (bvec 0) (bvec 3) (bvec 4)
      (bvec 0) (bvec 1) (bvec 2)) = ZpdDim7.KA := by
  rw [ker_beta6_R2, ZpdDim7.ker_betaR2_eq_KA]

/-! ### Model `R3a` -/
lemma prod_R3a_00 : (R3a (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_01 : (R3a (K := K)).mul (bvec 0) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_02 : (R3a (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_10 : (R3a (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_11 : (R3a (K := K)).mul (bvec 1) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_12 : (R3a (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_20 : (R3a (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_21 : (R3a (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3a_22 : (R3a (K := K)).mul (bvec 3) (bvec 2) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R3a_eq (M : ZpdDim7.M3 K) :
    beta6 (R3a (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 2) M =
      assemble outR3a (ZpdDim7.betaR3a (K := K) M) := by
  change ((M 0 0 • (R3a (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R3a (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R3a (K := K)).mul (bvec 0) (bvec 2)) +
    (M 1 0 • (R3a (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (R3a (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (R3a (K := K)).mul (bvec 1) (bvec 2)) +
    (M 2 0 • (R3a (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (R3a (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (R3a (K := K)).mul (bvec 3) (bvec 2))) = _
  rw [prod_R3a_00, prod_R3a_01, prod_R3a_02, prod_R3a_10, prod_R3a_11, prod_R3a_12, prod_R3a_20, prod_R3a_21, prod_R3a_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outR3a, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR3a, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R3a :
    LinearMap.ker (beta6 (R3a (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaR3a (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R3a_eq]
  exact assemble_zero_iff outR3a_inj _

theorem kernel_R3a_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KB
      (LinearMap.ker (beta6 (R3a (K := K)) (bvec 0) (bvec 1) (bvec 3)
        (bvec 0) (bvec 1) (bvec 2))) := by
  rw [ker_beta6_R3a]
  exact ZpdDim7.ker_betaR3a_lr_KB

/-! ### Model `R3b` -/
lemma prod_R3b_00 : (R3b (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_01 : (R3b (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_02 : (R3b (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_10 : (R3b (K := K)).mul (bvec 2) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_11 : (R3b (K := K)).mul (bvec 2) (bvec 1) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_12 : (R3b (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_20 : (R3b (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_21 : (R3b (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3b_22 : (R3b (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R3b_eq (M : ZpdDim7.M3 K) :
    beta6 (R3b (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 6) M =
      assemble outR3b (ZpdDim7.betaR3b (K := K) M) := by
  change ((M 0 0 • (R3b (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R3b (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R3b (K := K)).mul (bvec 0) (bvec 6)) +
    (M 1 0 • (R3b (K := K)).mul (bvec 2) (bvec 0)) +
    (M 1 1 • (R3b (K := K)).mul (bvec 2) (bvec 1)) +
    (M 1 2 • (R3b (K := K)).mul (bvec 2) (bvec 6)) +
    (M 2 0 • (R3b (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (R3b (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (R3b (K := K)).mul (bvec 3) (bvec 6))) = _
  rw [prod_R3b_00, prod_R3b_01, prod_R3b_02, prod_R3b_10, prod_R3b_11, prod_R3b_12, prod_R3b_20, prod_R3b_21, prod_R3b_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outR3b, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR3b, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R3b :
    LinearMap.ker (beta6 (R3b (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 6)) =
      LinearMap.ker (ZpdDim7.betaR3b (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R3b_eq]
  exact assemble_zero_iff outR3b_inj _

theorem kernel_R3b_from_alg7 :
    LinearMap.ker (beta6 (R3b (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 6)) = ZpdDim7.KAp := by
  rw [ker_beta6_R3b, ZpdDim7.ker_betaR3b_eq_KAp]

/-! ### Model `R3c` -/
lemma prod_R3c_00 : (R3c (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_01 : (R3c (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_02 : (R3c (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_10 : (R3c (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_11 : (R3c (K := K)).mul (bvec 3) (bvec 1) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_12 : (R3c (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_20 : (R3c (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_21 : (R3c (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3c_22 : (R3c (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R3c_eq (M : ZpdDim7.M3 K) :
    beta6 (R3c (K := K)) (bvec 0) (bvec 3) (bvec 6)
      (bvec 0) (bvec 1) (bvec 2) M =
      assemble outId (ZpdDim7.betaR3c (K := K) M) := by
  change ((M 0 0 • (R3c (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R3c (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R3c (K := K)).mul (bvec 0) (bvec 2)) +
    (M 1 0 • (R3c (K := K)).mul (bvec 3) (bvec 0)) +
    (M 1 1 • (R3c (K := K)).mul (bvec 3) (bvec 1)) +
    (M 1 2 • (R3c (K := K)).mul (bvec 3) (bvec 2)) +
    (M 2 0 • (R3c (K := K)).mul (bvec 6) (bvec 0)) +
    (M 2 1 • (R3c (K := K)).mul (bvec 6) (bvec 1)) +
    (M 2 2 • (R3c (K := K)).mul (bvec 6) (bvec 2))) = _
  rw [prod_R3c_00, prod_R3c_01, prod_R3c_02, prod_R3c_10, prod_R3c_11, prod_R3c_12, prod_R3c_20, prod_R3c_21, prod_R3c_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outId, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR3c, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R3c :
    LinearMap.ker (beta6 (R3c (K := K)) (bvec 0) (bvec 3) (bvec 6)
      (bvec 0) (bvec 1) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaR3c (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R3c_eq]
  exact assemble_zero_iff outId_inj _

theorem kernel_R3c_from_alg7 :
    LinearMap.ker (beta6 (R3c (K := K)) (bvec 0) (bvec 3) (bvec 6)
      (bvec 0) (bvec 1) (bvec 2)) = ZpdDim7.KApp := by
  rw [ker_beta6_R3c, ZpdDim7.ker_betaR3c_eq_KApp]

/-! ### Model `R3d` -/
lemma prod_R3d_00 : (R3d (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_01 : (R3d (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_02 : (R3d (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_10 : (R3d (K := K)).mul (bvec 1) (bvec 0) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_11 : (R3d (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_12 : (R3d (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_20 : (R3d (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_21 : (R3d (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R3d_22 : (R3d (K := K)).mul (bvec 3) (bvec 2) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R3d_eq (M : ZpdDim7.M3 K) :
    beta6 (R3d (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 2) M =
      assemble outId (ZpdDim7.betaR3d (K := K) M) := by
  change ((M 0 0 • (R3d (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R3d (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R3d (K := K)).mul (bvec 0) (bvec 2)) +
    (M 1 0 • (R3d (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (R3d (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (R3d (K := K)).mul (bvec 1) (bvec 2)) +
    (M 2 0 • (R3d (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (R3d (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (R3d (K := K)).mul (bvec 3) (bvec 2))) = _
  rw [prod_R3d_00, prod_R3d_01, prod_R3d_02, prod_R3d_10, prod_R3d_11, prod_R3d_12, prod_R3d_20, prod_R3d_21, prod_R3d_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outId, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR3d, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R3d :
    LinearMap.ker (beta6 (R3d (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaR3d (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R3d_eq]
  exact assemble_zero_iff outId_inj _

theorem kernel_R3d_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC
      (LinearMap.ker (beta6 (R3d (K := K)) (bvec 0) (bvec 1) (bvec 3)
        (bvec 0) (bvec 1) (bvec 2))) := by
  rw [ker_beta6_R3d]
  exact ZpdDim7.ker_betaR3d_lr_KC

/-! ### Model `R4i` -/
lemma prod_R4i_00 : (R4i (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_01 : (R4i (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_02 : (R4i (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_10 : (R4i (K := K)).mul (bvec 2) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_11 : (R4i (K := K)).mul (bvec 2) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_12 : (R4i (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_20 : (R4i (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_21 : (R4i (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4i_22 : (R4i (K := K)).mul (bvec 3) (bvec 4) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R4i_eq (M : ZpdDim7.M3 K) :
    beta6 (R4i (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 4) M =
      assemble outR4 (ZpdDim7.betaR4 (K := K) M) := by
  change ((M 0 0 • (R4i (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R4i (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R4i (K := K)).mul (bvec 0) (bvec 4)) +
    (M 1 0 • (R4i (K := K)).mul (bvec 2) (bvec 0)) +
    (M 1 1 • (R4i (K := K)).mul (bvec 2) (bvec 1)) +
    (M 1 2 • (R4i (K := K)).mul (bvec 2) (bvec 4)) +
    (M 2 0 • (R4i (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (R4i (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (R4i (K := K)).mul (bvec 3) (bvec 4))) = _
  rw [prod_R4i_00, prod_R4i_01, prod_R4i_02, prod_R4i_10, prod_R4i_11, prod_R4i_12, prod_R4i_20, prod_R4i_21, prod_R4i_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outR4, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR4, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R4i :
    LinearMap.ker (beta6 (R4i (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 4)) =
      LinearMap.ker (ZpdDim7.betaR4 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R4i_eq]
  exact assemble_zero_iff outR4_inj _

theorem kernel_R4i_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KB
      (LinearMap.ker (beta6 (R4i (K := K)) (bvec 0) (bvec 2) (bvec 3)
        (bvec 0) (bvec 1) (bvec 4))) := by
  rw [ker_beta6_R4i]
  exact ZpdDim7.ker_betaR4_lr_KB

/-! ### Model `R4p` -/
lemma prod_R4p_00 : (R4p (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_01 : (R4p (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_02 : (R4p (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_10 : (R4p (K := K)).mul (bvec 2) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_11 : (R4p (K := K)).mul (bvec 2) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_12 : (R4p (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_20 : (R4p (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_21 : (R4p (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R4p_22 : (R4p (K := K)).mul (bvec 3) (bvec 3) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R4p_eq (M : ZpdDim7.M3 K) :
    beta6 (R4p (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 3) M =
      assemble outR4 (ZpdDim7.betaR4 (K := K) M) := by
  change ((M 0 0 • (R4p (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R4p (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R4p (K := K)).mul (bvec 0) (bvec 3)) +
    (M 1 0 • (R4p (K := K)).mul (bvec 2) (bvec 0)) +
    (M 1 1 • (R4p (K := K)).mul (bvec 2) (bvec 1)) +
    (M 1 2 • (R4p (K := K)).mul (bvec 2) (bvec 3)) +
    (M 2 0 • (R4p (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (R4p (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (R4p (K := K)).mul (bvec 3) (bvec 3))) = _
  rw [prod_R4p_00, prod_R4p_01, prod_R4p_02, prod_R4p_10, prod_R4p_11, prod_R4p_12, prod_R4p_20, prod_R4p_21, prod_R4p_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outR4, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR4, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R4p :
    LinearMap.ker (beta6 (R4p (K := K)) (bvec 0) (bvec 2) (bvec 3)
      (bvec 0) (bvec 1) (bvec 3)) =
      LinearMap.ker (ZpdDim7.betaR4 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R4p_eq]
  exact assemble_zero_iff outR4_inj _

theorem kernel_R4p_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KB
      (LinearMap.ker (beta6 (R4p (K := K)) (bvec 0) (bvec 2) (bvec 3)
        (bvec 0) (bvec 1) (bvec 3))) := by
  rw [ker_beta6_R4p]
  exact ZpdDim7.ker_betaR4_lr_KB

/-! ### Model `R6` -/
lemma prod_R6_00 : (R6 (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_01 : (R6 (K := K)).mul (bvec 0) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_02 : (R6 (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_10 : (R6 (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_11 : (R6 (K := K)).mul (bvec 1) (bvec 1) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_12 : (R6 (K := K)).mul (bvec 1) (bvec 2) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_20 : (R6 (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_21 : (R6 (K := K)).mul (bvec 2) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_R6_22 : (R6 (K := K)).mul (bvec 2) (bvec 2) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_R6_eq (M : ZpdDim7.M3 K) :
    beta6 (R6 (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 2) M =
      assemble outR6 (ZpdDim7.betaR6 (K := K) M) := by
  change ((M 0 0 • (R6 (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (R6 (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (R6 (K := K)).mul (bvec 0) (bvec 2)) +
    (M 1 0 • (R6 (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (R6 (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (R6 (K := K)).mul (bvec 1) (bvec 2)) +
    (M 2 0 • (R6 (K := K)).mul (bvec 2) (bvec 0)) +
    (M 2 1 • (R6 (K := K)).mul (bvec 2) (bvec 1)) +
    (M 2 2 • (R6 (K := K)).mul (bvec 2) (bvec 2))) = _
  rw [prod_R6_00, prod_R6_01, prod_R6_02, prod_R6_10, prod_R6_11, prod_R6_12, prod_R6_20, prod_R6_21, prod_R6_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outR6, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaR6, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_R6 :
    LinearMap.ker (beta6 (R6 (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaR6 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_R6_eq]
  exact assemble_zero_iff outR6_inj _

theorem kernel_R6_from_alg7 :
    LinearMap.ker (beta6 (R6 (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 2)) = ZpdDim7.KB := by
  rw [ker_beta6_R6, ZpdDim7.ker_betaR6_eq_KB]

/-! ### Model `Nall` -/
lemma prod_Nall_00 : (Nall (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_01 : (Nall (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_02 : (Nall (K := K)).mul (bvec 0) (bvec 2) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_10 : (Nall (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_11 : (Nall (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_12 : (Nall (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_20 : (Nall (K := K)).mul (bvec 2) (bvec 0) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_21 : (Nall (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nall_22 : (Nall (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_Nall_eq (M : ZpdDim7.M3 K) :
    beta6 (Nall (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 2) M =
      assemble outN (ZpdDim7.betaN1 (K := K) M) := by
  change ((M 0 0 • (Nall (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (Nall (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (Nall (K := K)).mul (bvec 0) (bvec 2)) +
    (M 1 0 • (Nall (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (Nall (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (Nall (K := K)).mul (bvec 1) (bvec 2)) +
    (M 2 0 • (Nall (K := K)).mul (bvec 2) (bvec 0)) +
    (M 2 1 • (Nall (K := K)).mul (bvec 2) (bvec 1)) +
    (M 2 2 • (Nall (K := K)).mul (bvec 2) (bvec 2))) = _
  rw [prod_Nall_00, prod_Nall_01, prod_Nall_02, prod_Nall_10, prod_Nall_11, prod_Nall_12, prod_Nall_20, prod_Nall_21, prod_Nall_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outN, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaN1, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_Nall :
    LinearMap.ker (beta6 (Nall (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaN1 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_Nall_eq]
  exact assemble_zero_iff outN_inj _

theorem kernel_Nall_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC
      (LinearMap.ker (beta6 (Nall (K := K)) (bvec 0) (bvec 1) (bvec 2)
        (bvec 0) (bvec 1) (bvec 2))) := by
  rw [ker_beta6_Nall]
  exact ZpdDim7.ker_betaN1_lr_KC

/-! ### Model `Nmn` -/
lemma prod_Nmn_00 : (Nmn (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_01 : (Nmn (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_02 : (Nmn (K := K)).mul (bvec 0) (bvec 3) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_10 : (Nmn (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_11 : (Nmn (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_12 : (Nmn (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_20 : (Nmn (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_21 : (Nmn (K := K)).mul (bvec 2) (bvec 1) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nmn_22 : (Nmn (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_Nmn_eq (M : ZpdDim7.M3 K) :
    beta6 (Nmn (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 3) M =
      assemble outN (ZpdDim7.betaN2 (K := K) M) := by
  change ((M 0 0 • (Nmn (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (Nmn (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (Nmn (K := K)).mul (bvec 0) (bvec 3)) +
    (M 1 0 • (Nmn (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (Nmn (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (Nmn (K := K)).mul (bvec 1) (bvec 3)) +
    (M 2 0 • (Nmn (K := K)).mul (bvec 2) (bvec 0)) +
    (M 2 1 • (Nmn (K := K)).mul (bvec 2) (bvec 1)) +
    (M 2 2 • (Nmn (K := K)).mul (bvec 2) (bvec 3))) = _
  rw [prod_Nmn_00, prod_Nmn_01, prod_Nmn_02, prod_Nmn_10, prod_Nmn_11, prod_Nmn_12, prod_Nmn_20, prod_Nmn_21, prod_Nmn_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outN, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaN2, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_Nmn :
    LinearMap.ker (beta6 (Nmn (K := K)) (bvec 0) (bvec 1) (bvec 2)
      (bvec 0) (bvec 1) (bvec 3)) =
      LinearMap.ker (ZpdDim7.betaN2 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_Nmn_eq]
  exact assemble_zero_iff outN_inj _

theorem kernel_Nmn_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC
      (LinearMap.ker (beta6 (Nmn (K := K)) (bvec 0) (bvec 1) (bvec 2)
        (bvec 0) (bvec 1) (bvec 3))) := by
  rw [ker_beta6_Nmn]
  exact ZpdDim7.ker_betaN2_lr_KC

/-! ### Model `Nml` -/
lemma prod_Nml_00 : (Nml (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_01 : (Nml (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_02 : (Nml (K := K)).mul (bvec 0) (bvec 4) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_10 : (Nml (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_11 : (Nml (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_12 : (Nml (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_20 : (Nml (K := K)).mul (bvec 3) (bvec 0) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_21 : (Nml (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nml_22 : (Nml (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_Nml_eq (M : ZpdDim7.M3 K) :
    beta6 (Nml (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 4) M =
      assemble outN (ZpdDim7.betaN1 (K := K) M) := by
  change ((M 0 0 • (Nml (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (Nml (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (Nml (K := K)).mul (bvec 0) (bvec 4)) +
    (M 1 0 • (Nml (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (Nml (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (Nml (K := K)).mul (bvec 1) (bvec 4)) +
    (M 2 0 • (Nml (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (Nml (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (Nml (K := K)).mul (bvec 3) (bvec 4))) = _
  rw [prod_Nml_00, prod_Nml_01, prod_Nml_02, prod_Nml_10, prod_Nml_11, prod_Nml_12, prod_Nml_20, prod_Nml_21, prod_Nml_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outN, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaN1, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_Nml :
    LinearMap.ker (beta6 (Nml (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 4)) =
      LinearMap.ker (ZpdDim7.betaN1 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_Nml_eq]
  exact assemble_zero_iff outN_inj _

theorem kernel_Nml_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC
      (LinearMap.ker (beta6 (Nml (K := K)) (bvec 0) (bvec 1) (bvec 3)
        (bvec 0) (bvec 1) (bvec 4))) := by
  rw [ker_beta6_Nml]
  exact ZpdDim7.ker_betaN1_lr_KC

/-! ### Model `Nnl` -/
lemma prod_Nnl_00 : (Nnl (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_01 : (Nnl (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_02 : (Nnl (K := K)).mul (bvec 1) (bvec 2) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_10 : (Nnl (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_11 : (Nnl (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_12 : (Nnl (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_20 : (Nnl (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_21 : (Nnl (K := K)).mul (bvec 4) (bvec 0) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Nnl_22 : (Nnl (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_Nnl_eq (M : ZpdDim7.M3 K) :
    beta6 (Nnl (K := K)) (bvec 1) (bvec 0) (bvec 4)
      (bvec 1) (bvec 0) (bvec 2) M =
      assemble outNnl (ZpdDim7.betaN2 (K := K) M) := by
  change ((M 0 0 • (Nnl (K := K)).mul (bvec 1) (bvec 1)) +
    (M 0 1 • (Nnl (K := K)).mul (bvec 1) (bvec 0)) +
    (M 0 2 • (Nnl (K := K)).mul (bvec 1) (bvec 2)) +
    (M 1 0 • (Nnl (K := K)).mul (bvec 0) (bvec 1)) +
    (M 1 1 • (Nnl (K := K)).mul (bvec 0) (bvec 0)) +
    (M 1 2 • (Nnl (K := K)).mul (bvec 0) (bvec 2)) +
    (M 2 0 • (Nnl (K := K)).mul (bvec 4) (bvec 1)) +
    (M 2 1 • (Nnl (K := K)).mul (bvec 4) (bvec 0)) +
    (M 2 2 • (Nnl (K := K)).mul (bvec 4) (bvec 2))) = _
  rw [prod_Nnl_00, prod_Nnl_01, prod_Nnl_02, prod_Nnl_10, prod_Nnl_11, prod_Nnl_12, prod_Nnl_20, prod_Nnl_21, prod_Nnl_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outNnl, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaN2, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_Nnl :
    LinearMap.ker (beta6 (Nnl (K := K)) (bvec 1) (bvec 0) (bvec 4)
      (bvec 1) (bvec 0) (bvec 2)) =
      LinearMap.ker (ZpdDim7.betaN2 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_Nnl_eq]
  exact assemble_zero_iff outNnl_inj _

theorem kernel_Nnl_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC
      (LinearMap.ker (beta6 (Nnl (K := K)) (bvec 1) (bvec 0) (bvec 4)
        (bvec 1) (bvec 0) (bvec 2))) := by
  rw [ker_beta6_Nnl]
  exact ZpdDim7.ker_betaN2_lr_KC

/-! ### Model `Ndist` -/
lemma prod_Ndist_00 : (Ndist (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_01 : (Ndist (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_02 : (Ndist (K := K)).mul (bvec 0) (bvec 5) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_10 : (Ndist (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_11 : (Ndist (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_12 : (Ndist (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_20 : (Ndist (K := K)).mul (bvec 3) (bvec 0) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_21 : (Ndist (K := K)).mul (bvec 3) (bvec 1) = bvec 6 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num
lemma prod_Ndist_22 : (Ndist (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l; rw [mul_bvec_apply]; fin_cases l <;>
    dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;> (try rw [bvec, Pi.single_apply]) <;> norm_num

lemma beta_Ndist_eq (M : ZpdDim7.M3 K) :
    beta6 (Ndist (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 5) M =
      assemble outN (ZpdDim7.betaN3 (K := K) M) := by
  change ((M 0 0 • (Ndist (K := K)).mul (bvec 0) (bvec 0)) +
    (M 0 1 • (Ndist (K := K)).mul (bvec 0) (bvec 1)) +
    (M 0 2 • (Ndist (K := K)).mul (bvec 0) (bvec 5)) +
    (M 1 0 • (Ndist (K := K)).mul (bvec 1) (bvec 0)) +
    (M 1 1 • (Ndist (K := K)).mul (bvec 1) (bvec 1)) +
    (M 1 2 • (Ndist (K := K)).mul (bvec 1) (bvec 5)) +
    (M 2 0 • (Ndist (K := K)).mul (bvec 3) (bvec 0)) +
    (M 2 1 • (Ndist (K := K)).mul (bvec 3) (bvec 1)) +
    (M 2 2 • (Ndist (K := K)).mul (bvec 3) (bvec 5))) = _
  rw [prod_Ndist_00, prod_Ndist_01, prod_Ndist_02, prod_Ndist_10, prod_Ndist_11, prod_Ndist_12, prod_Ndist_20, prod_Ndist_21, prod_Ndist_22]
  simp only [smul_zero, add_zero]
  ext l
  simp only [assemble, outN, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [ZpdDim7.betaN3, ZpdDim7.mkBeta, ZpdDim7.eLM]
  fin_cases l
  all_goals simp only [bvec, Pi.single_apply]
  all_goals norm_num
  all_goals rfl

lemma ker_beta6_Ndist :
    LinearMap.ker (beta6 (Ndist (K := K)) (bvec 0) (bvec 1) (bvec 3)
      (bvec 0) (bvec 1) (bvec 5)) =
      LinearMap.ker (ZpdDim7.betaN3 (K := K)) := by
  ext M
  simp only [LinearMap.mem_ker]
  rw [beta_Ndist_eq]
  exact assemble_zero_iff outN_inj _

theorem kernel_Ndist_from_alg7 :
    ZpdDim7.LeftRightEquiv (K := K) ZpdDim7.KC
      (LinearMap.ker (beta6 (Ndist (K := K)) (bvec 0) (bvec 1) (bvec 3)
        (bvec 0) (bvec 1) (bvec 5))) := by
  rw [ker_beta6_Ndist]
  exact ZpdDim7.ker_betaN3_lr_KC

end ZpdDim7Cert
