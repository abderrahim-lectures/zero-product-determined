import Research.Zpd.Dim7Alg
import Research.Zpd.Dim7Table

/-!
# Model layer and separation for the thirteen 7-dimensional algebras

Decide-free product computations and isomorphism invariants for the thirteen
explicit model algebras `R2, R3a, R3b, R3c, R3d, R4i, R4p, R6, Nall, Nmn, Nml,
Nnl, Ndist` of `Zpd.Dim7`.
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7
open scoped BigOperators

namespace ZpdDim7ModelSep

variable {K : Type*} [Field K]


lemma mul_R2_00 : (R2 (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_01 : (R2 (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_02 : (R2 (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_03 : (R2 (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_04 : (R2 (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_05 : (R2 (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_06 : (R2 (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_10 : (R2 (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_11 : (R2 (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_12 : (R2 (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_13 : (R2 (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_14 : (R2 (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_15 : (R2 (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_16 : (R2 (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_20 : (R2 (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_21 : (R2 (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_22 : (R2 (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_23 : (R2 (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_24 : (R2 (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_25 : (R2 (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_26 : (R2 (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_30 : (R2 (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_31 : (R2 (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_32 : (R2 (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_33 : (R2 (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_34 : (R2 (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_35 : (R2 (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_36 : (R2 (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_40 : (R2 (K := K)).mul (bvec 4) (bvec 0) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_41 : (R2 (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_42 : (R2 (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_43 : (R2 (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_44 : (R2 (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_45 : (R2 (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_46 : (R2 (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_50 : (R2 (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_51 : (R2 (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_52 : (R2 (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_53 : (R2 (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_54 : (R2 (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_55 : (R2 (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_56 : (R2 (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_60 : (R2 (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_61 : (R2 (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_62 : (R2 (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_63 : (R2 (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_64 : (R2 (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_65 : (R2 (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R2_66 : (R2 (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R2, Alg7.ofTable, nR2] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_00 : (R3a (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_01 : (R3a (K := K)).mul (bvec 0) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_02 : (R3a (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_03 : (R3a (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_04 : (R3a (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_05 : (R3a (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_06 : (R3a (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_10 : (R3a (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_11 : (R3a (K := K)).mul (bvec 1) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_12 : (R3a (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_13 : (R3a (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_14 : (R3a (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_15 : (R3a (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_16 : (R3a (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_20 : (R3a (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_21 : (R3a (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_22 : (R3a (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_23 : (R3a (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_24 : (R3a (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_25 : (R3a (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_26 : (R3a (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_30 : (R3a (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_31 : (R3a (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_32 : (R3a (K := K)).mul (bvec 3) (bvec 2) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_33 : (R3a (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_34 : (R3a (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_35 : (R3a (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_36 : (R3a (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_40 : (R3a (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_41 : (R3a (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_42 : (R3a (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_43 : (R3a (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_44 : (R3a (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_45 : (R3a (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_46 : (R3a (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_50 : (R3a (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_51 : (R3a (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_52 : (R3a (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_53 : (R3a (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_54 : (R3a (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_55 : (R3a (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_56 : (R3a (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_60 : (R3a (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_61 : (R3a (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_62 : (R3a (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_63 : (R3a (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_64 : (R3a (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_65 : (R3a (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3a_66 : (R3a (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3a, Alg7.ofTable, nR3a] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_00 : (R3b (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_01 : (R3b (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_02 : (R3b (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_03 : (R3b (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_04 : (R3b (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_05 : (R3b (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_06 : (R3b (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_10 : (R3b (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_11 : (R3b (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_12 : (R3b (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_13 : (R3b (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_14 : (R3b (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_15 : (R3b (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_16 : (R3b (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_20 : (R3b (K := K)).mul (bvec 2) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_21 : (R3b (K := K)).mul (bvec 2) (bvec 1) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_22 : (R3b (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_23 : (R3b (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_24 : (R3b (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_25 : (R3b (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_26 : (R3b (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_30 : (R3b (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_31 : (R3b (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_32 : (R3b (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_33 : (R3b (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_34 : (R3b (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_35 : (R3b (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_36 : (R3b (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_40 : (R3b (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_41 : (R3b (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_42 : (R3b (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_43 : (R3b (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_44 : (R3b (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_45 : (R3b (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_46 : (R3b (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_50 : (R3b (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_51 : (R3b (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_52 : (R3b (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_53 : (R3b (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_54 : (R3b (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_55 : (R3b (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_56 : (R3b (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_60 : (R3b (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_61 : (R3b (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_62 : (R3b (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_63 : (R3b (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_64 : (R3b (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_65 : (R3b (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3b_66 : (R3b (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3b, Alg7.ofTable, nR3b] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_00 : (R3c (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_01 : (R3c (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_02 : (R3c (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_03 : (R3c (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_04 : (R3c (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_05 : (R3c (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_06 : (R3c (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_10 : (R3c (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_11 : (R3c (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_12 : (R3c (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_13 : (R3c (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_14 : (R3c (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_15 : (R3c (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_16 : (R3c (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_20 : (R3c (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_21 : (R3c (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_22 : (R3c (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_23 : (R3c (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_24 : (R3c (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_25 : (R3c (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_26 : (R3c (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_30 : (R3c (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_31 : (R3c (K := K)).mul (bvec 3) (bvec 1) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_32 : (R3c (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_33 : (R3c (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_34 : (R3c (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_35 : (R3c (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_36 : (R3c (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_40 : (R3c (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_41 : (R3c (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_42 : (R3c (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_43 : (R3c (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_44 : (R3c (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_45 : (R3c (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_46 : (R3c (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_50 : (R3c (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_51 : (R3c (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_52 : (R3c (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_53 : (R3c (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_54 : (R3c (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_55 : (R3c (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_56 : (R3c (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_60 : (R3c (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_61 : (R3c (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_62 : (R3c (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_63 : (R3c (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_64 : (R3c (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_65 : (R3c (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3c_66 : (R3c (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3c, Alg7.ofTable, nR3c] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_00 : (R3d (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_01 : (R3d (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_02 : (R3d (K := K)).mul (bvec 0) (bvec 2) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_03 : (R3d (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_04 : (R3d (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_05 : (R3d (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_06 : (R3d (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_10 : (R3d (K := K)).mul (bvec 1) (bvec 0) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_11 : (R3d (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_12 : (R3d (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_13 : (R3d (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_14 : (R3d (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_15 : (R3d (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_16 : (R3d (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_20 : (R3d (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_21 : (R3d (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_22 : (R3d (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_23 : (R3d (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_24 : (R3d (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_25 : (R3d (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_26 : (R3d (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_30 : (R3d (K := K)).mul (bvec 3) (bvec 0) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_31 : (R3d (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_32 : (R3d (K := K)).mul (bvec 3) (bvec 2) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_33 : (R3d (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_34 : (R3d (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_35 : (R3d (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_36 : (R3d (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_40 : (R3d (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_41 : (R3d (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_42 : (R3d (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_43 : (R3d (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_44 : (R3d (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_45 : (R3d (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_46 : (R3d (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_50 : (R3d (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_51 : (R3d (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_52 : (R3d (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_53 : (R3d (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_54 : (R3d (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_55 : (R3d (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_56 : (R3d (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_60 : (R3d (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_61 : (R3d (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_62 : (R3d (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_63 : (R3d (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_64 : (R3d (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_65 : (R3d (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R3d_66 : (R3d (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R3d, Alg7.ofTable, nR3d] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_00 : (R4i (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_01 : (R4i (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_02 : (R4i (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_03 : (R4i (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_04 : (R4i (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_05 : (R4i (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_06 : (R4i (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_10 : (R4i (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_11 : (R4i (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_12 : (R4i (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_13 : (R4i (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_14 : (R4i (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_15 : (R4i (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_16 : (R4i (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_20 : (R4i (K := K)).mul (bvec 2) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_21 : (R4i (K := K)).mul (bvec 2) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_22 : (R4i (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_23 : (R4i (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_24 : (R4i (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_25 : (R4i (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_26 : (R4i (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_30 : (R4i (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_31 : (R4i (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_32 : (R4i (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_33 : (R4i (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_34 : (R4i (K := K)).mul (bvec 3) (bvec 4) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_35 : (R4i (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_36 : (R4i (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_40 : (R4i (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_41 : (R4i (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_42 : (R4i (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_43 : (R4i (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_44 : (R4i (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_45 : (R4i (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_46 : (R4i (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_50 : (R4i (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_51 : (R4i (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_52 : (R4i (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_53 : (R4i (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_54 : (R4i (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_55 : (R4i (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_56 : (R4i (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_60 : (R4i (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_61 : (R4i (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_62 : (R4i (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_63 : (R4i (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_64 : (R4i (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_65 : (R4i (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4i_66 : (R4i (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4i, Alg7.ofTable, nR4i] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_00 : (R4p (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_01 : (R4p (K := K)).mul (bvec 0) (bvec 1) = bvec 1 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_02 : (R4p (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_03 : (R4p (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_04 : (R4p (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_05 : (R4p (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_06 : (R4p (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_10 : (R4p (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_11 : (R4p (K := K)).mul (bvec 1) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_12 : (R4p (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_13 : (R4p (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_14 : (R4p (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_15 : (R4p (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_16 : (R4p (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_20 : (R4p (K := K)).mul (bvec 2) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_21 : (R4p (K := K)).mul (bvec 2) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_22 : (R4p (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_23 : (R4p (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_24 : (R4p (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_25 : (R4p (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_26 : (R4p (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_30 : (R4p (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_31 : (R4p (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_32 : (R4p (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_33 : (R4p (K := K)).mul (bvec 3) (bvec 3) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_34 : (R4p (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_35 : (R4p (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_36 : (R4p (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_40 : (R4p (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_41 : (R4p (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_42 : (R4p (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_43 : (R4p (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_44 : (R4p (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_45 : (R4p (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_46 : (R4p (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_50 : (R4p (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_51 : (R4p (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_52 : (R4p (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_53 : (R4p (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_54 : (R4p (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_55 : (R4p (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_56 : (R4p (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_60 : (R4p (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_61 : (R4p (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_62 : (R4p (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_63 : (R4p (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_64 : (R4p (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_65 : (R4p (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R4p_66 : (R4p (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R4p, Alg7.ofTable, nR4p] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_00 : (R6 (K := K)).mul (bvec 0) (bvec 0) = bvec 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_01 : (R6 (K := K)).mul (bvec 0) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_02 : (R6 (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_03 : (R6 (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_04 : (R6 (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_05 : (R6 (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_06 : (R6 (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_10 : (R6 (K := K)).mul (bvec 1) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_11 : (R6 (K := K)).mul (bvec 1) (bvec 1) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_12 : (R6 (K := K)).mul (bvec 1) (bvec 2) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_13 : (R6 (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_14 : (R6 (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_15 : (R6 (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_16 : (R6 (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_20 : (R6 (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_21 : (R6 (K := K)).mul (bvec 2) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_22 : (R6 (K := K)).mul (bvec 2) (bvec 2) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_23 : (R6 (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_24 : (R6 (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_25 : (R6 (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_26 : (R6 (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_30 : (R6 (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_31 : (R6 (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_32 : (R6 (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_33 : (R6 (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_34 : (R6 (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_35 : (R6 (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_36 : (R6 (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_40 : (R6 (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_41 : (R6 (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_42 : (R6 (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_43 : (R6 (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_44 : (R6 (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_45 : (R6 (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_46 : (R6 (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_50 : (R6 (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_51 : (R6 (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_52 : (R6 (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_53 : (R6 (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_54 : (R6 (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_55 : (R6 (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_56 : (R6 (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_60 : (R6 (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_61 : (R6 (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_62 : (R6 (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_63 : (R6 (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_64 : (R6 (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_65 : (R6 (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_R6_66 : (R6 (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, R6, Alg7.ofTable, nR6] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_00 : (Nall (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_01 : (Nall (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_02 : (Nall (K := K)).mul (bvec 0) (bvec 2) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_03 : (Nall (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_04 : (Nall (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_05 : (Nall (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_06 : (Nall (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_10 : (Nall (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_11 : (Nall (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_12 : (Nall (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_13 : (Nall (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_14 : (Nall (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_15 : (Nall (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_16 : (Nall (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_20 : (Nall (K := K)).mul (bvec 2) (bvec 0) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_21 : (Nall (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_22 : (Nall (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_23 : (Nall (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_24 : (Nall (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_25 : (Nall (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_26 : (Nall (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_30 : (Nall (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_31 : (Nall (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_32 : (Nall (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_33 : (Nall (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_34 : (Nall (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_35 : (Nall (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_36 : (Nall (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_40 : (Nall (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_41 : (Nall (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_42 : (Nall (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_43 : (Nall (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_44 : (Nall (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_45 : (Nall (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_46 : (Nall (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_50 : (Nall (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_51 : (Nall (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_52 : (Nall (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_53 : (Nall (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_54 : (Nall (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_55 : (Nall (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_56 : (Nall (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_60 : (Nall (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_61 : (Nall (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_62 : (Nall (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_63 : (Nall (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_64 : (Nall (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_65 : (Nall (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nall_66 : (Nall (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nall, Alg7.ofTable, nNall] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_00 : (Nmn (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_01 : (Nmn (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_02 : (Nmn (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_03 : (Nmn (K := K)).mul (bvec 0) (bvec 3) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_04 : (Nmn (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_05 : (Nmn (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_06 : (Nmn (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_10 : (Nmn (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_11 : (Nmn (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_12 : (Nmn (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_13 : (Nmn (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_14 : (Nmn (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_15 : (Nmn (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_16 : (Nmn (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_20 : (Nmn (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_21 : (Nmn (K := K)).mul (bvec 2) (bvec 1) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_22 : (Nmn (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_23 : (Nmn (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_24 : (Nmn (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_25 : (Nmn (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_26 : (Nmn (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_30 : (Nmn (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_31 : (Nmn (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_32 : (Nmn (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_33 : (Nmn (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_34 : (Nmn (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_35 : (Nmn (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_36 : (Nmn (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_40 : (Nmn (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_41 : (Nmn (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_42 : (Nmn (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_43 : (Nmn (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_44 : (Nmn (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_45 : (Nmn (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_46 : (Nmn (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_50 : (Nmn (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_51 : (Nmn (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_52 : (Nmn (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_53 : (Nmn (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_54 : (Nmn (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_55 : (Nmn (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_56 : (Nmn (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_60 : (Nmn (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_61 : (Nmn (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_62 : (Nmn (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_63 : (Nmn (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_64 : (Nmn (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_65 : (Nmn (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nmn_66 : (Nmn (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nmn, Alg7.ofTable, nNmn] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_00 : (Nml (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_01 : (Nml (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_02 : (Nml (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_03 : (Nml (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_04 : (Nml (K := K)).mul (bvec 0) (bvec 4) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_05 : (Nml (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_06 : (Nml (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_10 : (Nml (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_11 : (Nml (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_12 : (Nml (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_13 : (Nml (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_14 : (Nml (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_15 : (Nml (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_16 : (Nml (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_20 : (Nml (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_21 : (Nml (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_22 : (Nml (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_23 : (Nml (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_24 : (Nml (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_25 : (Nml (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_26 : (Nml (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_30 : (Nml (K := K)).mul (bvec 3) (bvec 0) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_31 : (Nml (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_32 : (Nml (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_33 : (Nml (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_34 : (Nml (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_35 : (Nml (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_36 : (Nml (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_40 : (Nml (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_41 : (Nml (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_42 : (Nml (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_43 : (Nml (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_44 : (Nml (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_45 : (Nml (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_46 : (Nml (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_50 : (Nml (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_51 : (Nml (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_52 : (Nml (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_53 : (Nml (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_54 : (Nml (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_55 : (Nml (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_56 : (Nml (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_60 : (Nml (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_61 : (Nml (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_62 : (Nml (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_63 : (Nml (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_64 : (Nml (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_65 : (Nml (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nml_66 : (Nml (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nml, Alg7.ofTable, nNml] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_00 : (Nnl (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_01 : (Nnl (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_02 : (Nnl (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_03 : (Nnl (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_04 : (Nnl (K := K)).mul (bvec 0) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_05 : (Nnl (K := K)).mul (bvec 0) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_06 : (Nnl (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_10 : (Nnl (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_11 : (Nnl (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_12 : (Nnl (K := K)).mul (bvec 1) (bvec 2) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_13 : (Nnl (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_14 : (Nnl (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_15 : (Nnl (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_16 : (Nnl (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_20 : (Nnl (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_21 : (Nnl (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_22 : (Nnl (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_23 : (Nnl (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_24 : (Nnl (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_25 : (Nnl (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_26 : (Nnl (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_30 : (Nnl (K := K)).mul (bvec 3) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_31 : (Nnl (K := K)).mul (bvec 3) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_32 : (Nnl (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_33 : (Nnl (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_34 : (Nnl (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_35 : (Nnl (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_36 : (Nnl (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_40 : (Nnl (K := K)).mul (bvec 4) (bvec 0) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_41 : (Nnl (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_42 : (Nnl (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_43 : (Nnl (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_44 : (Nnl (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_45 : (Nnl (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_46 : (Nnl (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_50 : (Nnl (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_51 : (Nnl (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_52 : (Nnl (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_53 : (Nnl (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_54 : (Nnl (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_55 : (Nnl (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_56 : (Nnl (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_60 : (Nnl (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_61 : (Nnl (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_62 : (Nnl (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_63 : (Nnl (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_64 : (Nnl (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_65 : (Nnl (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Nnl_66 : (Nnl (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Nnl, Alg7.ofTable, nNnl] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_00 : (Ndist (K := K)).mul (bvec 0) (bvec 0) = bvec 2 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_01 : (Ndist (K := K)).mul (bvec 0) (bvec 1) = bvec 3 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_02 : (Ndist (K := K)).mul (bvec 0) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_03 : (Ndist (K := K)).mul (bvec 0) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_04 : (Ndist (K := K)).mul (bvec 0) (bvec 4) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_05 : (Ndist (K := K)).mul (bvec 0) (bvec 5) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_06 : (Ndist (K := K)).mul (bvec 0) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_10 : (Ndist (K := K)).mul (bvec 1) (bvec 0) = bvec 4 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_11 : (Ndist (K := K)).mul (bvec 1) (bvec 1) = bvec 5 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_12 : (Ndist (K := K)).mul (bvec 1) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_13 : (Ndist (K := K)).mul (bvec 1) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_14 : (Ndist (K := K)).mul (bvec 1) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_15 : (Ndist (K := K)).mul (bvec 1) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_16 : (Ndist (K := K)).mul (bvec 1) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_20 : (Ndist (K := K)).mul (bvec 2) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_21 : (Ndist (K := K)).mul (bvec 2) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_22 : (Ndist (K := K)).mul (bvec 2) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_23 : (Ndist (K := K)).mul (bvec 2) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_24 : (Ndist (K := K)).mul (bvec 2) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_25 : (Ndist (K := K)).mul (bvec 2) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_26 : (Ndist (K := K)).mul (bvec 2) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_30 : (Ndist (K := K)).mul (bvec 3) (bvec 0) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_31 : (Ndist (K := K)).mul (bvec 3) (bvec 1) = bvec 6 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_32 : (Ndist (K := K)).mul (bvec 3) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_33 : (Ndist (K := K)).mul (bvec 3) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_34 : (Ndist (K := K)).mul (bvec 3) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_35 : (Ndist (K := K)).mul (bvec 3) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_36 : (Ndist (K := K)).mul (bvec 3) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_40 : (Ndist (K := K)).mul (bvec 4) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_41 : (Ndist (K := K)).mul (bvec 4) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_42 : (Ndist (K := K)).mul (bvec 4) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_43 : (Ndist (K := K)).mul (bvec 4) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_44 : (Ndist (K := K)).mul (bvec 4) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_45 : (Ndist (K := K)).mul (bvec 4) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_46 : (Ndist (K := K)).mul (bvec 4) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_50 : (Ndist (K := K)).mul (bvec 5) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_51 : (Ndist (K := K)).mul (bvec 5) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_52 : (Ndist (K := K)).mul (bvec 5) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_53 : (Ndist (K := K)).mul (bvec 5) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_54 : (Ndist (K := K)).mul (bvec 5) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_55 : (Ndist (K := K)).mul (bvec 5) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_56 : (Ndist (K := K)).mul (bvec 5) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_60 : (Ndist (K := K)).mul (bvec 6) (bvec 0) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_61 : (Ndist (K := K)).mul (bvec 6) (bvec 1) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_62 : (Ndist (K := K)).mul (bvec 6) (bvec 2) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_63 : (Ndist (K := K)).mul (bvec 6) (bvec 3) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_64 : (Ndist (K := K)).mul (bvec 6) (bvec 4) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_65 : (Ndist (K := K)).mul (bvec 6) (bvec 5) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

lemma mul_Ndist_66 : (Ndist (K := K)).mul (bvec 6) (bvec 6) = 0 := by
  ext l
  rw [mul_bvec_bvec_apply]
  fin_cases l <;> dsimp only [Alg7.c, Ndist, Alg7.ofTable, nNdist] <;>
    simp only [bvec, Pi.single_apply] <;> norm_num

end ZpdDim7ModelSep