import Research.Zpd.Dim7ModelBase

/-!
# Model layer R part 2
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7
open ZpdDim7ModelSep
open scoped BigOperators

namespace ZpdDim7ModelSep

variable {K : Type*} [Field K]

lemma A2_R3d_le : A2 (R3d (K := K)) ≤ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R3d (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3d (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_01]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3d (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_02]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3d (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_03]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_04]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_05]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_06]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_10]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3d (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_11]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_12]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_13]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_14]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_15]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_16]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_20]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_21]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_22]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_23]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_24]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_25]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_26]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_30]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3d (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_31]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_32]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3d (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_33]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_34]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_35]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_36]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_40]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_41]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_42]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_43]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_44]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_45]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_46]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_50]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_51]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_52]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_53]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_54]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_55]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_56]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_60]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_61]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_62]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_63]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_64]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_65]
    exact zero_mem _
  · change (R3d (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3d_66]
    exact zero_mem _

lemma A2_R3d_ge : coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) ≤ A2 (R3d (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R3d (K := K))
    rw [← mul_R3d_00]
    exact mul_mem_A2 (R3d (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R3d (K := K))
    rw [← mul_R3d_01]
    exact mul_mem_A2 (R3d (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R3d (K := K))
    rw [← mul_R3d_02]
    exact mul_mem_A2 (R3d (K := K)) _ _
  ·
    change bvec 3 ∈ A2 (R3d (K := K))
    rw [← mul_R3d_30]
    exact mul_mem_A2 (R3d (K := K)) _ _
  ·
    change bvec 4 ∈ A2 (R3d (K := K))
    rw [← mul_R3d_32]
    exact mul_mem_A2 (R3d (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma A2_R3d_eq : A2 (R3d (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) :=
  le_antisymm A2_R3d_le A2_R3d_ge

lemma A3_R3d_eq : A3 (R3d (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R3d_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3d (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3d (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_01]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3d (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_02]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3d (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_03]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_04]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_05]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3d (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_10]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3d (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_11]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_12]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_13]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_14]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_15]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3d (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_20]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_21]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_22]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_23]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_24]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_25]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_26]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3d (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_30]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3d (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_31]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_32]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3d (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_33]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_34]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_35]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_36]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3d (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_40]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_41]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_42]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_43]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_44]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_45]
        exact zero_mem _
      · change (R3d (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3d_46]
        exact zero_mem _
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · intro k hk
    fin_cases k <;> dsimp only at hk ⊢
    ·
      refine ⟨0, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3d (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R3d_00
    ·
      refine ⟨0, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3d (K := K)).mul (bvec 0) (bvec 1) = bvec 1
        exact mul_R3d_01
    ·
      refine ⟨0, ?_, 2, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3d (K := K)).mul (bvec 0) (bvec 2) = bvec 2
        exact mul_R3d_02
    ·
      refine ⟨3, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3d (K := K)).mul (bvec 3) (bvec 0) = bvec 3
        exact mul_R3d_30
    ·
      refine ⟨3, ?_, 2, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3d (K := K)).mul (bvec 3) (bvec 2) = bvec 4
        exact mul_R3d_32
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3d_le : AnnL (R3d (K := K)) ≤ coordSub ({2, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R3d (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R3d (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R3d (K := K)) x).mp hx 0
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3d_ge : coordSub ({2, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R3d (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 2) (bvec 0) = 0
      rw [mul_R3d_20]
    · change (R3d (K := K)).mul (bvec 2) (bvec 1) = 0
      rw [mul_R3d_21]
    · change (R3d (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R3d_22]
    · change (R3d (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3d_23]
    · change (R3d (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3d_24]
    · change (R3d (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3d_25]
    · change (R3d (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3d_26]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R3d_40]
    · change (R3d (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R3d_41]
    · change (R3d (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R3d_42]
    · change (R3d (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3d_43]
    · change (R3d (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3d_44]
    · change (R3d (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3d_45]
    · change (R3d (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3d_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R3d_50]
    · change (R3d (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R3d_51]
    · change (R3d (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R3d_52]
    · change (R3d (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3d_53]
    · change (R3d (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3d_54]
    · change (R3d (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3d_55]
    · change (R3d (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3d_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R3d_60]
    · change (R3d (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R3d_61]
    · change (R3d (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R3d_62]
    · change (R3d (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3d_63]
    · change (R3d (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3d_64]
    · change (R3d (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3d_65]
    · change (R3d (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3d_66]

lemma AnnL_R3d_eq : AnnL (R3d (K := K)) = coordSub ({2, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R3d_le AnnL_R3d_ge

lemma AnnR_R3d_le : AnnR (R3d (K := K)) ≤ coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R3d (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3d (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3d (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnR_R3d_ge : coordSub ({3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R3d (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R3d_03]
    · change (R3d (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R3d_13]
    · change (R3d (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3d_23]
    · change (R3d (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R3d_33]
    · change (R3d (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3d_43]
    · change (R3d (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3d_53]
    · change (R3d (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3d_63]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R3d_04]
    · change (R3d (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R3d_14]
    · change (R3d (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3d_24]
    · change (R3d (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R3d_34]
    · change (R3d (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3d_44]
    · change (R3d (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3d_54]
    · change (R3d (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3d_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R3d_05]
    · change (R3d (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R3d_15]
    · change (R3d (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3d_25]
    · change (R3d (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R3d_35]
    · change (R3d (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3d_45]
    · change (R3d (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3d_55]
    · change (R3d (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3d_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3d (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R3d_06]
    · change (R3d (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R3d_16]
    · change (R3d (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3d_26]
    · change (R3d (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R3d_36]
    · change (R3d (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3d_46]
    · change (R3d (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3d_56]
    · change (R3d (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3d_66]

lemma AnnR_R3d_eq : AnnR (R3d (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R3d_le AnnR_R3d_ge

lemma AnnA_R3d_eq : AnnA (R3d (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7)) := by
  change AnnL (R3d (K := K)) ⊓ AnnR (R3d (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7))
  rw [AnnL_R3d_eq, AnnR_R3d_eq, ← coordSub_inter]
  rw [show (({2, 4, 5, 6} : Finset (Fin 7)) ∩ ({3, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({4, 5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R3d : Module.finrank K (A2 (R3d (K := K))) = 5 := by
  rw [A2_R3d_eq, finrank_coordSub]; rfl

lemma finrank_A3_R3d : Module.finrank K (A3 (R3d (K := K))) = 5 := by
  rw [A3_R3d_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R3d : Module.finrank K (AnnL (R3d (K := K))) = 4 := by
  rw [AnnL_R3d_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R3d : Module.finrank K (AnnR (R3d (K := K))) = 4 := by
  rw [AnnR_R3d_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R3d : Module.finrank K (AnnA (R3d (K := K))) = 3 := by
  rw [AnnA_R3d_eq, finrank_coordSub]; rfl

lemma InDecompClass_R3d : InDecompClass (R3d (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R3d]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({2, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({2, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({3, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({3, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R3d_eq]; exact hX0le
    · rw [AnnR_R3d_eq]; exact hY0le

lemma isNonNilpotent_R3d : IsNonNilpotentAlg (R3d (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R3d_00 (K := K)) (bvec_ne_zero 0)

lemma A2_R4i_le : A2 (R4i (K := K)) ≤ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R4i (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4i (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_01]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4i (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_02]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_03]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_04]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_05]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_06]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_10]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_11]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_12]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_13]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_14]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_15]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_16]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_20]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4i (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_21]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4i (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_22]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_23]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_24]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_25]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_26]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_30]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_31]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_32]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_33]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_34]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4i (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_35]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_36]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_40]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_41]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_42]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_43]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_44]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_45]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_46]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_50]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_51]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_52]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_53]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_54]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_55]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_56]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_60]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_61]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_62]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_63]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_64]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_65]
    exact zero_mem _
  · change (R4i (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4i_66]
    exact zero_mem _

lemma A2_R4i_ge : coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7)) ≤ A2 (R4i (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R4i (K := K))
    rw [← mul_R4i_00]
    exact mul_mem_A2 (R4i (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R4i (K := K))
    rw [← mul_R4i_01]
    exact mul_mem_A2 (R4i (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R4i (K := K))
    rw [← mul_R4i_20]
    exact mul_mem_A2 (R4i (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    change bvec 5 ∈ A2 (R4i (K := K))
    rw [← mul_R4i_21]
    exact mul_mem_A2 (R4i (K := K)) _ _
  ·
    change bvec 6 ∈ A2 (R4i (K := K))
    rw [← mul_R4i_34]
    exact mul_mem_A2 (R4i (K := K)) _ _

lemma A2_R4i_eq : A2 (R4i (K := K)) = coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7)) :=
  le_antisymm A2_R4i_le A2_R4i_ge

lemma A3_R4i_eq : A3 (R4i (K := K)) = coordSub ({0, 1, 2, 5} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R4i_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4i (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4i (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_01]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4i (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_02]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_03]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_04]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_05]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4i (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_10]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_11]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_12]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_13]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_14]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_15]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4i (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_20]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4i (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_21]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4i (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_22]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_23]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_24]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_25]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_26]
        exact zero_mem _
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4i (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_50]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_51]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_52]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_53]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_54]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_55]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_56]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4i (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_60]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_61]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_62]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_63]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_64]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_65]
        exact zero_mem _
      · change (R4i (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4i_66]
        exact zero_mem _
  · intro k hk
    fin_cases k <;> dsimp only at hk ⊢
    ·
      refine ⟨0, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4i (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R4i_00
    ·
      refine ⟨0, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4i (K := K)).mul (bvec 0) (bvec 1) = bvec 1
        exact mul_R4i_01
    ·
      refine ⟨2, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4i (K := K)).mul (bvec 2) (bvec 0) = bvec 2
        exact mul_R4i_20
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      refine ⟨2, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4i (K := K)).mul (bvec 2) (bvec 1) = bvec 5
        exact mul_R4i_21
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R4i_le : AnnL (R4i (K := K)) ≤ coordSub ({1, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R4i (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4i, Alg7.ofTable, Alg7.c, nR4i] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R4i (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4i, Alg7.ofTable, Alg7.c, nR4i] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R4i (K := K)) x).mp hx 4
    have hk := congrFun h0 6
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4i, Alg7.ofTable, Alg7.c, nR4i] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R4i_ge : coordSub ({1, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R4i (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 1) (bvec 0) = 0
      rw [mul_R4i_10]
    · change (R4i (K := K)).mul (bvec 1) (bvec 1) = 0
      rw [mul_R4i_11]
    · change (R4i (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R4i_12]
    · change (R4i (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R4i_13]
    · change (R4i (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R4i_14]
    · change (R4i (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R4i_15]
    · change (R4i (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R4i_16]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R4i_40]
    · change (R4i (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R4i_41]
    · change (R4i (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R4i_42]
    · change (R4i (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R4i_43]
    · change (R4i (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R4i_44]
    · change (R4i (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R4i_45]
    · change (R4i (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R4i_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R4i_50]
    · change (R4i (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R4i_51]
    · change (R4i (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R4i_52]
    · change (R4i (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R4i_53]
    · change (R4i (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R4i_54]
    · change (R4i (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R4i_55]
    · change (R4i (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R4i_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R4i_60]
    · change (R4i (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R4i_61]
    · change (R4i (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R4i_62]
    · change (R4i (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R4i_63]
    · change (R4i (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R4i_64]
    · change (R4i (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R4i_65]
    · change (R4i (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R4i_66]

lemma AnnL_R4i_eq : AnnL (R4i (K := K)) = coordSub ({1, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R4i_le AnnL_R4i_ge

lemma AnnR_R4i_le : AnnR (R4i (K := K)) ≤ coordSub ({2, 3, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R4i (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4i, Alg7.ofTable, Alg7.c, nR4i] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R4i (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4i, Alg7.ofTable, Alg7.c, nR4i] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnR_iff_bvec (R4i (K := K)) x).mp hx 3
    have hk := congrFun h0 6
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4i, Alg7.ofTable, Alg7.c, nR4i] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnR_R4i_ge : coordSub ({2, 3, 5, 6} : Finset (Fin 7)) ≤ AnnR (R4i (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 0) (bvec 2) = 0
      rw [mul_R4i_02]
    · change (R4i (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R4i_12]
    · change (R4i (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R4i_22]
    · change (R4i (K := K)).mul (bvec 3) (bvec 2) = 0
      rw [mul_R4i_32]
    · change (R4i (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R4i_42]
    · change (R4i (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R4i_52]
    · change (R4i (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R4i_62]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R4i_03]
    · change (R4i (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R4i_13]
    · change (R4i (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R4i_23]
    · change (R4i (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R4i_33]
    · change (R4i (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R4i_43]
    · change (R4i (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R4i_53]
    · change (R4i (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R4i_63]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R4i_05]
    · change (R4i (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R4i_15]
    · change (R4i (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R4i_25]
    · change (R4i (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R4i_35]
    · change (R4i (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R4i_45]
    · change (R4i (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R4i_55]
    · change (R4i (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R4i_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4i (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R4i_06]
    · change (R4i (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R4i_16]
    · change (R4i (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R4i_26]
    · change (R4i (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R4i_36]
    · change (R4i (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R4i_46]
    · change (R4i (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R4i_56]
    · change (R4i (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R4i_66]

lemma AnnR_R4i_eq : AnnR (R4i (K := K)) = coordSub ({2, 3, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R4i_le AnnR_R4i_ge

lemma AnnA_R4i_eq : AnnA (R4i (K := K)) = coordSub ({5, 6} : Finset (Fin 7)) := by
  change AnnL (R4i (K := K)) ⊓ AnnR (R4i (K := K)) = coordSub ({5, 6} : Finset (Fin 7))
  rw [AnnL_R4i_eq, AnnR_R4i_eq, ← coordSub_inter]
  rw [show (({1, 4, 5, 6} : Finset (Fin 7)) ∩ ({2, 3, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R4i : Module.finrank K (A2 (R4i (K := K))) = 5 := by
  rw [A2_R4i_eq, finrank_coordSub]; rfl

lemma finrank_A3_R4i : Module.finrank K (A3 (R4i (K := K))) = 4 := by
  rw [A3_R4i_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R4i : Module.finrank K (AnnL (R4i (K := K))) = 4 := by
  rw [AnnL_R4i_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R4i : Module.finrank K (AnnR (R4i (K := K))) = 4 := by
  rw [AnnR_R4i_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R4i : Module.finrank K (AnnA (R4i (K := K))) = 2 := by
  rw [AnnA_R4i_eq, finrank_coordSub]; rfl

lemma InDecompClass_R4i : InDecompClass (R4i (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R4i]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({1, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({1, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({2, 3, 5, 6} : Finset (Fin 7)))
      (by have hc : (({2, 3, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R4i_eq]; exact hX0le
    · rw [AnnR_R4i_eq]; exact hY0le

lemma isNonNilpotent_R4i : IsNonNilpotentAlg (R4i (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R4i_00 (K := K)) (bvec_ne_zero 0)

lemma A2_R4p_le : A2 (R4p (K := K)) ≤ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R4p (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4p (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_01]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4p (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_02]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_03]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_04]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_05]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_06]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_10]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_11]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_12]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_13]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_14]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_15]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_16]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_20]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4p (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_21]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4p (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_22]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_23]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_24]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_25]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_26]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_30]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_31]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_32]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_33]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R4p (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_34]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_35]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_36]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_40]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_41]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_42]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_43]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_44]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_45]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_46]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_50]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_51]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_52]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_53]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_54]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_55]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_56]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_60]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_61]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_62]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_63]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_64]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_65]
    exact zero_mem _
  · change (R4p (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7))
    rw [mul_R4p_66]
    exact zero_mem _

lemma A2_R4p_ge : coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7)) ≤ A2 (R4p (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R4p (K := K))
    rw [← mul_R4p_00]
    exact mul_mem_A2 (R4p (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R4p (K := K))
    rw [← mul_R4p_01]
    exact mul_mem_A2 (R4p (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R4p (K := K))
    rw [← mul_R4p_20]
    exact mul_mem_A2 (R4p (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    change bvec 5 ∈ A2 (R4p (K := K))
    rw [← mul_R4p_21]
    exact mul_mem_A2 (R4p (K := K)) _ _
  ·
    change bvec 6 ∈ A2 (R4p (K := K))
    rw [← mul_R4p_33]
    exact mul_mem_A2 (R4p (K := K)) _ _

lemma A2_R4p_eq : A2 (R4p (K := K)) = coordSub ({0, 1, 2, 5, 6} : Finset (Fin 7)) :=
  le_antisymm A2_R4p_le A2_R4p_ge

lemma A3_R4p_eq : A3 (R4p (K := K)) = coordSub ({0, 1, 2, 5} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R4p_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4p (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4p (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_01]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4p (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_02]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_03]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_04]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_05]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4p (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_10]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_11]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_12]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_13]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_14]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_15]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4p (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_20]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4p (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_21]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R4p (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_22]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_23]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_24]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_25]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_26]
        exact zero_mem _
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4p (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_50]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_51]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_52]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_53]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_54]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_55]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_56]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R4p (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_60]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_61]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_62]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_63]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_64]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_65]
        exact zero_mem _
      · change (R4p (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 5} : Finset (Fin 7))
        rw [mul_R4p_66]
        exact zero_mem _
  · intro k hk
    fin_cases k <;> dsimp only at hk ⊢
    ·
      refine ⟨0, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4p (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R4p_00
    ·
      refine ⟨0, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4p (K := K)).mul (bvec 0) (bvec 1) = bvec 1
        exact mul_R4p_01
    ·
      refine ⟨2, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4p (K := K)).mul (bvec 2) (bvec 0) = bvec 2
        exact mul_R4p_20
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      refine ⟨2, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R4p (K := K)).mul (bvec 2) (bvec 1) = bvec 5
        exact mul_R4p_21
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R4p_le : AnnL (R4p (K := K)) ≤ coordSub ({1, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R4p (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4p, Alg7.ofTable, Alg7.c, nR4p] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R4p (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4p, Alg7.ofTable, Alg7.c, nR4p] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R4p (K := K)) x).mp hx 3
    have hk := congrFun h0 6
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4p, Alg7.ofTable, Alg7.c, nR4p] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R4p_ge : coordSub ({1, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R4p (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 1) (bvec 0) = 0
      rw [mul_R4p_10]
    · change (R4p (K := K)).mul (bvec 1) (bvec 1) = 0
      rw [mul_R4p_11]
    · change (R4p (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R4p_12]
    · change (R4p (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R4p_13]
    · change (R4p (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R4p_14]
    · change (R4p (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R4p_15]
    · change (R4p (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R4p_16]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R4p_40]
    · change (R4p (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R4p_41]
    · change (R4p (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R4p_42]
    · change (R4p (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R4p_43]
    · change (R4p (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R4p_44]
    · change (R4p (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R4p_45]
    · change (R4p (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R4p_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R4p_50]
    · change (R4p (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R4p_51]
    · change (R4p (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R4p_52]
    · change (R4p (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R4p_53]
    · change (R4p (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R4p_54]
    · change (R4p (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R4p_55]
    · change (R4p (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R4p_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R4p_60]
    · change (R4p (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R4p_61]
    · change (R4p (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R4p_62]
    · change (R4p (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R4p_63]
    · change (R4p (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R4p_64]
    · change (R4p (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R4p_65]
    · change (R4p (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R4p_66]

lemma AnnL_R4p_eq : AnnL (R4p (K := K)) = coordSub ({1, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R4p_le AnnL_R4p_ge

lemma AnnR_R4p_le : AnnR (R4p (K := K)) ≤ coordSub ({2, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R4p (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4p, Alg7.ofTable, Alg7.c, nR4p] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R4p (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4p, Alg7.ofTable, Alg7.c, nR4p] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnR_iff_bvec (R4p (K := K)) x).mp hx 3
    have hk := congrFun h0 6
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R4p, Alg7.ofTable, Alg7.c, nR4p] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnR_R4p_ge : coordSub ({2, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R4p (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 0) (bvec 2) = 0
      rw [mul_R4p_02]
    · change (R4p (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R4p_12]
    · change (R4p (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R4p_22]
    · change (R4p (K := K)).mul (bvec 3) (bvec 2) = 0
      rw [mul_R4p_32]
    · change (R4p (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R4p_42]
    · change (R4p (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R4p_52]
    · change (R4p (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R4p_62]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R4p_04]
    · change (R4p (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R4p_14]
    · change (R4p (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R4p_24]
    · change (R4p (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R4p_34]
    · change (R4p (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R4p_44]
    · change (R4p (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R4p_54]
    · change (R4p (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R4p_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R4p_05]
    · change (R4p (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R4p_15]
    · change (R4p (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R4p_25]
    · change (R4p (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R4p_35]
    · change (R4p (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R4p_45]
    · change (R4p (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R4p_55]
    · change (R4p (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R4p_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R4p (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R4p_06]
    · change (R4p (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R4p_16]
    · change (R4p (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R4p_26]
    · change (R4p (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R4p_36]
    · change (R4p (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R4p_46]
    · change (R4p (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R4p_56]
    · change (R4p (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R4p_66]

lemma AnnR_R4p_eq : AnnR (R4p (K := K)) = coordSub ({2, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R4p_le AnnR_R4p_ge

lemma AnnA_R4p_eq : AnnA (R4p (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7)) := by
  change AnnL (R4p (K := K)) ⊓ AnnR (R4p (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7))
  rw [AnnL_R4p_eq, AnnR_R4p_eq, ← coordSub_inter]
  rw [show (({1, 4, 5, 6} : Finset (Fin 7)) ∩ ({2, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({4, 5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R4p : Module.finrank K (A2 (R4p (K := K))) = 5 := by
  rw [A2_R4p_eq, finrank_coordSub]; rfl

lemma finrank_A3_R4p : Module.finrank K (A3 (R4p (K := K))) = 4 := by
  rw [A3_R4p_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R4p : Module.finrank K (AnnL (R4p (K := K))) = 4 := by
  rw [AnnL_R4p_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R4p : Module.finrank K (AnnR (R4p (K := K))) = 4 := by
  rw [AnnR_R4p_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R4p : Module.finrank K (AnnA (R4p (K := K))) = 3 := by
  rw [AnnA_R4p_eq, finrank_coordSub]; rfl

lemma InDecompClass_R4p : InDecompClass (R4p (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R4p]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({1, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({1, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({2, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({2, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R4p_eq]; exact hX0le
    · rw [AnnR_R4p_eq]; exact hY0le

lemma isNonNilpotent_R4p : IsNonNilpotentAlg (R4p (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R4p_00 (K := K)) (bvec_ne_zero 0)

lemma A2_R6_le : A2 (R6 (K := K)) ≤ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R6 (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R6 (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_01]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_02]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_03]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_04]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_05]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_06]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_10]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_11]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R6 (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_12]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R6 (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_13]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_14]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_15]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_16]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_20]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_21]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R6 (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_22]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R6 (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_23]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_24]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_25]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_26]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_30]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_31]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_32]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_33]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_34]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_35]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_36]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_40]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_41]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_42]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_43]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_44]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_45]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_46]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_50]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_51]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_52]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_53]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_54]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_55]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_56]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_60]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_61]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_62]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_63]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_64]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_65]
    exact zero_mem _
  · change (R6 (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7))
    rw [mul_R6_66]
    exact zero_mem _

lemma A2_R6_ge : coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7)) ≤ A2 (R6 (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R6 (K := K))
    rw [← mul_R6_00]
    exact mul_mem_A2 (R6 (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    change bvec 3 ∈ A2 (R6 (K := K))
    rw [← mul_R6_11]
    exact mul_mem_A2 (R6 (K := K)) _ _
  ·
    change bvec 4 ∈ A2 (R6 (K := K))
    rw [← mul_R6_12]
    exact mul_mem_A2 (R6 (K := K)) _ _
  ·
    change bvec 5 ∈ A2 (R6 (K := K))
    rw [← mul_R6_21]
    exact mul_mem_A2 (R6 (K := K)) _ _
  ·
    change bvec 6 ∈ A2 (R6 (K := K))
    rw [← mul_R6_22]
    exact mul_mem_A2 (R6 (K := K)) _ _

lemma A2_R6_eq : A2 (R6 (K := K)) = coordSub ({0, 3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm A2_R6_le A2_R6_ge

lemma A3_R6_eq : A3 (R6 (K := K)) = coordSub ({0} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R6_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R6 (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton])
      · change (R6 (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_01]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_02]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_03]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_04]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_05]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_06]
        exact zero_mem _
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R6 (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_30]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_31]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_32]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_33]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_34]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_35]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_36]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R6 (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_40]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_41]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_42]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_43]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_44]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_45]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_46]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R6 (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_50]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_51]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_52]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_53]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_54]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_55]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_56]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R6 (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_60]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_61]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_62]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_63]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_64]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_65]
        exact zero_mem _
      · change (R6 (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0} : Finset (Fin 7))
        rw [mul_R6_66]
        exact zero_mem _
  · intro k hk
    fin_cases k <;> dsimp only at hk ⊢
    ·
      refine ⟨0, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R6 (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R6_00
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R6_le : AnnL (R6 (K := K)) ≤ coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R6 (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R6, Alg7.ofTable, Alg7.c, nR6] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R6 (K := K)) x).mp hx 1
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R6, Alg7.ofTable, Alg7.c, nR6] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R6 (K := K)) x).mp hx 1
    have hk := congrFun h0 5
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R6, Alg7.ofTable, Alg7.c, nR6] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R6_ge : coordSub ({3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R6 (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 3) (bvec 0) = 0
      rw [mul_R6_30]
    · change (R6 (K := K)).mul (bvec 3) (bvec 1) = 0
      rw [mul_R6_31]
    · change (R6 (K := K)).mul (bvec 3) (bvec 2) = 0
      rw [mul_R6_32]
    · change (R6 (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R6_33]
    · change (R6 (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R6_34]
    · change (R6 (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R6_35]
    · change (R6 (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R6_36]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R6_40]
    · change (R6 (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R6_41]
    · change (R6 (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R6_42]
    · change (R6 (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R6_43]
    · change (R6 (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R6_44]
    · change (R6 (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R6_45]
    · change (R6 (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R6_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R6_50]
    · change (R6 (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R6_51]
    · change (R6 (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R6_52]
    · change (R6 (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R6_53]
    · change (R6 (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R6_54]
    · change (R6 (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R6_55]
    · change (R6 (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R6_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R6_60]
    · change (R6 (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R6_61]
    · change (R6 (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R6_62]
    · change (R6 (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R6_63]
    · change (R6 (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R6_64]
    · change (R6 (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R6_65]
    · change (R6 (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R6_66]

lemma AnnL_R6_eq : AnnL (R6 (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R6_le AnnL_R6_ge

lemma AnnR_R6_le : AnnR (R6 (K := K)) ≤ coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R6 (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R6, Alg7.ofTable, Alg7.c, nR6] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R6 (K := K)) x).mp hx 1
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R6, Alg7.ofTable, Alg7.c, nR6] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R6 (K := K)) x).mp hx 1
    have hk := congrFun h0 4
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R6, Alg7.ofTable, Alg7.c, nR6] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnR_R6_ge : coordSub ({3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R6 (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R6_03]
    · change (R6 (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R6_13]
    · change (R6 (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R6_23]
    · change (R6 (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R6_33]
    · change (R6 (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R6_43]
    · change (R6 (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R6_53]
    · change (R6 (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R6_63]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R6_04]
    · change (R6 (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R6_14]
    · change (R6 (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R6_24]
    · change (R6 (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R6_34]
    · change (R6 (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R6_44]
    · change (R6 (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R6_54]
    · change (R6 (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R6_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R6_05]
    · change (R6 (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R6_15]
    · change (R6 (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R6_25]
    · change (R6 (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R6_35]
    · change (R6 (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R6_45]
    · change (R6 (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R6_55]
    · change (R6 (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R6_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R6 (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R6_06]
    · change (R6 (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R6_16]
    · change (R6 (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R6_26]
    · change (R6 (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R6_36]
    · change (R6 (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R6_46]
    · change (R6 (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R6_56]
    · change (R6 (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R6_66]

lemma AnnR_R6_eq : AnnR (R6 (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R6_le AnnR_R6_ge

lemma AnnA_R6_eq : AnnA (R6 (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  change AnnL (R6 (K := K)) ⊓ AnnR (R6 (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7))
  rw [AnnL_R6_eq, AnnR_R6_eq, ← coordSub_inter]
  rw [show (({3, 4, 5, 6} : Finset (Fin 7)) ∩ ({3, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({3, 4, 5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R6 : Module.finrank K (A2 (R6 (K := K))) = 5 := by
  rw [A2_R6_eq, finrank_coordSub]; rfl

lemma finrank_A3_R6 : Module.finrank K (A3 (R6 (K := K))) = 1 := by
  rw [A3_R6_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R6 : Module.finrank K (AnnL (R6 (K := K))) = 4 := by
  rw [AnnL_R6_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R6 : Module.finrank K (AnnR (R6 (K := K))) = 4 := by
  rw [AnnR_R6_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R6 : Module.finrank K (AnnA (R6 (K := K))) = 4 := by
  rw [AnnA_R6_eq, finrank_coordSub]; rfl

lemma InDecompClass_R6 : InDecompClass (R6 (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R6]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({3, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({3, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({3, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({3, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R6_eq]; exact hX0le
    · rw [AnnR_R6_eq]; exact hY0le

lemma isNonNilpotent_R6 : IsNonNilpotentAlg (R6 (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R6_00 (K := K)) (bvec_ne_zero 0)

end ZpdDim7ModelSep
