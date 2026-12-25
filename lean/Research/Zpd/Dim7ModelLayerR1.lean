import Research.Zpd.Dim7ModelBase

/-!
# Model layer R part 1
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

lemma A2_R2_le : A2 (R2 (K := K)) ≤ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R2 (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R2 (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_01]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R2 (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_02]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R2 (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_03]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_04]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_05]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_06]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_10]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_11]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_12]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_13]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_14]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_15]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_16]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_20]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_21]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_22]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_23]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_24]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_25]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_26]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_30]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R2 (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_31]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_32]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_33]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_34]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_35]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_36]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_40]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R2 (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_41]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_42]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_43]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_44]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_45]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_46]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_50]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_51]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_52]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_53]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_54]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_55]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_56]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_60]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_61]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_62]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_63]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_64]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_65]
    exact zero_mem _
  · change (R2 (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R2_66]
    exact zero_mem _

lemma A2_R2_ge : coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) ≤ A2 (R2 (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R2 (K := K))
    rw [← mul_R2_00]
    exact mul_mem_A2 (R2 (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R2 (K := K))
    rw [← mul_R2_01]
    exact mul_mem_A2 (R2 (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R2 (K := K))
    rw [← mul_R2_02]
    exact mul_mem_A2 (R2 (K := K)) _ _
  ·
    change bvec 3 ∈ A2 (R2 (K := K))
    rw [← mul_R2_30]
    exact mul_mem_A2 (R2 (K := K)) _ _
  ·
    change bvec 4 ∈ A2 (R2 (K := K))
    rw [← mul_R2_40]
    exact mul_mem_A2 (R2 (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma A2_R2_eq : A2 (R2 (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) :=
  le_antisymm A2_R2_le A2_R2_ge

lemma A3_R2_eq : A3 (R2 (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R2_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R2 (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R2 (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_01]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R2 (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_02]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R2 (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_03]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_04]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_05]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R2 (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_10]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_11]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_12]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_13]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_14]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_15]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R2 (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_20]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_21]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_22]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_23]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_24]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_25]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_26]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R2 (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_30]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R2 (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_31]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_32]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_33]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_34]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_35]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_36]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R2 (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_40]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R2 (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_41]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_42]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_43]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_44]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_45]
        exact zero_mem _
      · change (R2 (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R2_46]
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
      · change (R2 (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R2_00
    ·
      refine ⟨0, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R2 (K := K)).mul (bvec 0) (bvec 1) = bvec 1
        exact mul_R2_01
    ·
      refine ⟨0, ?_, 2, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R2 (K := K)).mul (bvec 0) (bvec 2) = bvec 2
        exact mul_R2_02
    ·
      refine ⟨3, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R2 (K := K)).mul (bvec 3) (bvec 0) = bvec 3
        exact mul_R2_30
    ·
      refine ⟨4, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R2 (K := K)).mul (bvec 4) (bvec 0) = bvec 4
        exact mul_R2_40
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R2_le : AnnL (R2 (K := K)) ≤ coordSub ({1, 2, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R2 (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R2, Alg7.ofTable, Alg7.c, nR2] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R2 (K := K)) x).mp hx 0
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R2, Alg7.ofTable, Alg7.c, nR2] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R2 (K := K)) x).mp hx 0
    have hk := congrFun h0 4
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R2, Alg7.ofTable, Alg7.c, nR2] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R2_ge : coordSub ({1, 2, 5, 6} : Finset (Fin 7)) ≤ AnnL (R2 (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 1) (bvec 0) = 0
      rw [mul_R2_10]
    · change (R2 (K := K)).mul (bvec 1) (bvec 1) = 0
      rw [mul_R2_11]
    · change (R2 (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R2_12]
    · change (R2 (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R2_13]
    · change (R2 (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R2_14]
    · change (R2 (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R2_15]
    · change (R2 (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R2_16]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 2) (bvec 0) = 0
      rw [mul_R2_20]
    · change (R2 (K := K)).mul (bvec 2) (bvec 1) = 0
      rw [mul_R2_21]
    · change (R2 (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R2_22]
    · change (R2 (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R2_23]
    · change (R2 (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R2_24]
    · change (R2 (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R2_25]
    · change (R2 (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R2_26]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R2_50]
    · change (R2 (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R2_51]
    · change (R2 (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R2_52]
    · change (R2 (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R2_53]
    · change (R2 (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R2_54]
    · change (R2 (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R2_55]
    · change (R2 (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R2_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R2_60]
    · change (R2 (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R2_61]
    · change (R2 (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R2_62]
    · change (R2 (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R2_63]
    · change (R2 (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R2_64]
    · change (R2 (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R2_65]
    · change (R2 (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R2_66]

lemma AnnL_R2_eq : AnnL (R2 (K := K)) = coordSub ({1, 2, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R2_le AnnL_R2_ge

lemma AnnR_R2_le : AnnR (R2 (K := K)) ≤ coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R2 (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R2, Alg7.ofTable, Alg7.c, nR2] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R2 (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R2, Alg7.ofTable, Alg7.c, nR2] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R2 (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R2, Alg7.ofTable, Alg7.c, nR2] at hk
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

lemma AnnR_R2_ge : coordSub ({3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R2 (K := K)) := by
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
    · change (R2 (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R2_03]
    · change (R2 (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R2_13]
    · change (R2 (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R2_23]
    · change (R2 (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R2_33]
    · change (R2 (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R2_43]
    · change (R2 (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R2_53]
    · change (R2 (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R2_63]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R2_04]
    · change (R2 (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R2_14]
    · change (R2 (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R2_24]
    · change (R2 (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R2_34]
    · change (R2 (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R2_44]
    · change (R2 (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R2_54]
    · change (R2 (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R2_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R2_05]
    · change (R2 (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R2_15]
    · change (R2 (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R2_25]
    · change (R2 (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R2_35]
    · change (R2 (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R2_45]
    · change (R2 (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R2_55]
    · change (R2 (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R2_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R2 (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R2_06]
    · change (R2 (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R2_16]
    · change (R2 (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R2_26]
    · change (R2 (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R2_36]
    · change (R2 (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R2_46]
    · change (R2 (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R2_56]
    · change (R2 (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R2_66]

lemma AnnR_R2_eq : AnnR (R2 (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R2_le AnnR_R2_ge

lemma AnnA_R2_eq : AnnA (R2 (K := K)) = coordSub ({5, 6} : Finset (Fin 7)) := by
  change AnnL (R2 (K := K)) ⊓ AnnR (R2 (K := K)) = coordSub ({5, 6} : Finset (Fin 7))
  rw [AnnL_R2_eq, AnnR_R2_eq, ← coordSub_inter]
  rw [show (({1, 2, 5, 6} : Finset (Fin 7)) ∩ ({3, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R2 : Module.finrank K (A2 (R2 (K := K))) = 5 := by
  rw [A2_R2_eq, finrank_coordSub]; rfl

lemma finrank_A3_R2 : Module.finrank K (A3 (R2 (K := K))) = 5 := by
  rw [A3_R2_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R2 : Module.finrank K (AnnL (R2 (K := K))) = 4 := by
  rw [AnnL_R2_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R2 : Module.finrank K (AnnR (R2 (K := K))) = 4 := by
  rw [AnnR_R2_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R2 : Module.finrank K (AnnA (R2 (K := K))) = 2 := by
  rw [AnnA_R2_eq, finrank_coordSub]; rfl

lemma InDecompClass_R2 : InDecompClass (R2 (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R2]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({1, 2, 5, 6} : Finset (Fin 7)))
      (by have hc : (({1, 2, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({3, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({3, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R2_eq]; exact hX0le
    · rw [AnnR_R2_eq]; exact hY0le

lemma isNonNilpotent_R2 : IsNonNilpotentAlg (R2 (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R2_00 (K := K)) (bvec_ne_zero 0)

lemma A2_R3a_le : A2 (R3a (K := K)) ≤ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R3a (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3a (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_01]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_02]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3a (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_03]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_04]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_05]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_06]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_10]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_11]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3a (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_12]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_13]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_14]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_15]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_16]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_20]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_21]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_22]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_23]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_24]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_25]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_26]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_30]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3a (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_31]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_32]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3a (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_33]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_34]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_35]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_36]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_40]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_41]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_42]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_43]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_44]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_45]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_46]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_50]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_51]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_52]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_53]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_54]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_55]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_56]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_60]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_61]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_62]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_63]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_64]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_65]
    exact zero_mem _
  · change (R3a (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3a_66]
    exact zero_mem _

lemma A2_R3a_ge : coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) ≤ A2 (R3a (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R3a (K := K))
    rw [← mul_R3a_00]
    exact mul_mem_A2 (R3a (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R3a (K := K))
    rw [← mul_R3a_11]
    exact mul_mem_A2 (R3a (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R3a (K := K))
    rw [← mul_R3a_02]
    exact mul_mem_A2 (R3a (K := K)) _ _
  ·
    change bvec 3 ∈ A2 (R3a (K := K))
    rw [← mul_R3a_30]
    exact mul_mem_A2 (R3a (K := K)) _ _
  ·
    change bvec 4 ∈ A2 (R3a (K := K))
    rw [← mul_R3a_32]
    exact mul_mem_A2 (R3a (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma A2_R3a_eq : A2 (R3a (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) :=
  le_antisymm A2_R3a_le A2_R3a_ge

lemma A3_R3a_eq : A3 (R3a (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R3a_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3a (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3a (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_01]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_02]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3a (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_03]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_04]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_05]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3a (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_10]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_11]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3a (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_12]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_13]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_14]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_15]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3a (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_20]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_21]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_22]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_23]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_24]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_25]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_26]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3a (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_30]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3a (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_31]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_32]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3a (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_33]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_34]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_35]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_36]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3a (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_40]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_41]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_42]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_43]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_44]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_45]
        exact zero_mem _
      · change (R3a (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3a_46]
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
      · change (R3a (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R3a_00
    ·
      refine ⟨1, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3a (K := K)).mul (bvec 1) (bvec 1) = bvec 1
        exact mul_R3a_11
    ·
      refine ⟨0, ?_, 2, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3a (K := K)).mul (bvec 0) (bvec 2) = bvec 2
        exact mul_R3a_02
    ·
      refine ⟨3, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3a (K := K)).mul (bvec 3) (bvec 0) = bvec 3
        exact mul_R3a_30
    ·
      refine ⟨3, ?_, 2, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3a (K := K)).mul (bvec 3) (bvec 2) = bvec 4
        exact mul_R3a_32
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3a_le : AnnL (R3a (K := K)) ≤ coordSub ({2, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R3a (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3a, Alg7.ofTable, Alg7.c, nR3a] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R3a (K := K)) x).mp hx 1
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3a, Alg7.ofTable, Alg7.c, nR3a] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R3a (K := K)) x).mp hx 0
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3a, Alg7.ofTable, Alg7.c, nR3a] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3a_ge : coordSub ({2, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R3a (K := K)) := by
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
    · change (R3a (K := K)).mul (bvec 2) (bvec 0) = 0
      rw [mul_R3a_20]
    · change (R3a (K := K)).mul (bvec 2) (bvec 1) = 0
      rw [mul_R3a_21]
    · change (R3a (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R3a_22]
    · change (R3a (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3a_23]
    · change (R3a (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3a_24]
    · change (R3a (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3a_25]
    · change (R3a (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3a_26]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3a (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R3a_40]
    · change (R3a (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R3a_41]
    · change (R3a (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R3a_42]
    · change (R3a (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3a_43]
    · change (R3a (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3a_44]
    · change (R3a (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3a_45]
    · change (R3a (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3a_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3a (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R3a_50]
    · change (R3a (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R3a_51]
    · change (R3a (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R3a_52]
    · change (R3a (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3a_53]
    · change (R3a (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3a_54]
    · change (R3a (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3a_55]
    · change (R3a (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3a_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3a (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R3a_60]
    · change (R3a (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R3a_61]
    · change (R3a (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R3a_62]
    · change (R3a (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3a_63]
    · change (R3a (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3a_64]
    · change (R3a (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3a_65]
    · change (R3a (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3a_66]

lemma AnnL_R3a_eq : AnnL (R3a (K := K)) = coordSub ({2, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R3a_le AnnL_R3a_ge

lemma AnnR_R3a_le : AnnR (R3a (K := K)) ≤ coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R3a (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3a, Alg7.ofTable, Alg7.c, nR3a] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3a (K := K)) x).mp hx 1
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3a, Alg7.ofTable, Alg7.c, nR3a] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3a (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3a, Alg7.ofTable, Alg7.c, nR3a] at hk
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

lemma AnnR_R3a_ge : coordSub ({3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R3a (K := K)) := by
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
    · change (R3a (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R3a_03]
    · change (R3a (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R3a_13]
    · change (R3a (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3a_23]
    · change (R3a (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R3a_33]
    · change (R3a (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3a_43]
    · change (R3a (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3a_53]
    · change (R3a (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3a_63]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3a (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R3a_04]
    · change (R3a (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R3a_14]
    · change (R3a (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3a_24]
    · change (R3a (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R3a_34]
    · change (R3a (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3a_44]
    · change (R3a (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3a_54]
    · change (R3a (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3a_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3a (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R3a_05]
    · change (R3a (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R3a_15]
    · change (R3a (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3a_25]
    · change (R3a (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R3a_35]
    · change (R3a (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3a_45]
    · change (R3a (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3a_55]
    · change (R3a (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3a_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3a (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R3a_06]
    · change (R3a (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R3a_16]
    · change (R3a (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3a_26]
    · change (R3a (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R3a_36]
    · change (R3a (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3a_46]
    · change (R3a (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3a_56]
    · change (R3a (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3a_66]

lemma AnnR_R3a_eq : AnnR (R3a (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R3a_le AnnR_R3a_ge

lemma AnnA_R3a_eq : AnnA (R3a (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7)) := by
  change AnnL (R3a (K := K)) ⊓ AnnR (R3a (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7))
  rw [AnnL_R3a_eq, AnnR_R3a_eq, ← coordSub_inter]
  rw [show (({2, 4, 5, 6} : Finset (Fin 7)) ∩ ({3, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({4, 5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R3a : Module.finrank K (A2 (R3a (K := K))) = 5 := by
  rw [A2_R3a_eq, finrank_coordSub]; rfl

lemma finrank_A3_R3a : Module.finrank K (A3 (R3a (K := K))) = 5 := by
  rw [A3_R3a_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R3a : Module.finrank K (AnnL (R3a (K := K))) = 4 := by
  rw [AnnL_R3a_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R3a : Module.finrank K (AnnR (R3a (K := K))) = 4 := by
  rw [AnnR_R3a_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R3a : Module.finrank K (AnnA (R3a (K := K))) = 3 := by
  rw [AnnA_R3a_eq, finrank_coordSub]; rfl

lemma InDecompClass_R3a : InDecompClass (R3a (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R3a]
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
    · rw [AnnL_R3a_eq]; exact hX0le
    · rw [AnnR_R3a_eq]; exact hY0le

lemma isNonNilpotent_R3a : IsNonNilpotentAlg (R3a (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R3a_00 (K := K)) (bvec_ne_zero 0)

lemma A2_R3b_le : A2 (R3b (K := K)) ≤ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R3b (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3b (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_01]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3b (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_02]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_03]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_04]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_05]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_06]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_10]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_11]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_12]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_13]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_14]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_15]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_16]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_20]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3b (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_21]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3b (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_22]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_23]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_24]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_25]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_26]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_30]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3b (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_31]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_32]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_33]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_34]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_35]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_36]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_40]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_41]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_42]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_43]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_44]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_45]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_46]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_50]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_51]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_52]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_53]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_54]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_55]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_56]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_60]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_61]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_62]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_63]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_64]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_65]
    exact zero_mem _
  · change (R3b (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3b_66]
    exact zero_mem _

lemma A2_R3b_ge : coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) ≤ A2 (R3b (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R3b (K := K))
    rw [← mul_R3b_00]
    exact mul_mem_A2 (R3b (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R3b (K := K))
    rw [← mul_R3b_01]
    exact mul_mem_A2 (R3b (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R3b (K := K))
    rw [← mul_R3b_20]
    exact mul_mem_A2 (R3b (K := K)) _ _
  ·
    change bvec 3 ∈ A2 (R3b (K := K))
    rw [← mul_R3b_30]
    exact mul_mem_A2 (R3b (K := K)) _ _
  ·
    change bvec 4 ∈ A2 (R3b (K := K))
    rw [← mul_R3b_21]
    exact mul_mem_A2 (R3b (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma A2_R3b_eq : A2 (R3b (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) :=
  le_antisymm A2_R3b_le A2_R3b_ge

lemma A3_R3b_eq : A3 (R3b (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R3b_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3b (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3b (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_01]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3b (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_02]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_03]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_04]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_05]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3b (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_10]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_11]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_12]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_13]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_14]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_15]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3b (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_20]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3b (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_21]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3b (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_22]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_23]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_24]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_25]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_26]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3b (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_30]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3b (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_31]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_32]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_33]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_34]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_35]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_36]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3b (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_40]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_41]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_42]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_43]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_44]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_45]
        exact zero_mem _
      · change (R3b (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3b_46]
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
      · change (R3b (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R3b_00
    ·
      refine ⟨0, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3b (K := K)).mul (bvec 0) (bvec 1) = bvec 1
        exact mul_R3b_01
    ·
      refine ⟨2, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3b (K := K)).mul (bvec 2) (bvec 0) = bvec 2
        exact mul_R3b_20
    ·
      refine ⟨3, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3b (K := K)).mul (bvec 3) (bvec 0) = bvec 3
        exact mul_R3b_30
    ·
      refine ⟨2, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3b (K := K)).mul (bvec 2) (bvec 1) = bvec 4
        exact mul_R3b_21
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3b_le : AnnL (R3b (K := K)) ≤ coordSub ({1, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R3b (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3b, Alg7.ofTable, Alg7.c, nR3b] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R3b (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3b, Alg7.ofTable, Alg7.c, nR3b] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnL_iff_bvec (R3b (K := K)) x).mp hx 0
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3b, Alg7.ofTable, Alg7.c, nR3b] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3b_ge : coordSub ({1, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R3b (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 1) (bvec 0) = 0
      rw [mul_R3b_10]
    · change (R3b (K := K)).mul (bvec 1) (bvec 1) = 0
      rw [mul_R3b_11]
    · change (R3b (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R3b_12]
    · change (R3b (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R3b_13]
    · change (R3b (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R3b_14]
    · change (R3b (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R3b_15]
    · change (R3b (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R3b_16]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R3b_40]
    · change (R3b (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R3b_41]
    · change (R3b (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R3b_42]
    · change (R3b (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3b_43]
    · change (R3b (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3b_44]
    · change (R3b (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3b_45]
    · change (R3b (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3b_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R3b_50]
    · change (R3b (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R3b_51]
    · change (R3b (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R3b_52]
    · change (R3b (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3b_53]
    · change (R3b (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3b_54]
    · change (R3b (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3b_55]
    · change (R3b (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3b_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R3b_60]
    · change (R3b (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R3b_61]
    · change (R3b (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R3b_62]
    · change (R3b (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3b_63]
    · change (R3b (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3b_64]
    · change (R3b (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3b_65]
    · change (R3b (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3b_66]

lemma AnnL_R3b_eq : AnnL (R3b (K := K)) = coordSub ({1, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R3b_le AnnL_R3b_ge

lemma AnnR_R3b_le : AnnR (R3b (K := K)) ≤ coordSub ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R3b (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3b, Alg7.ofTable, Alg7.c, nR3b] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3b (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3b, Alg7.ofTable, Alg7.c, nR3b] at hk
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
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnR_R3b_ge : coordSub ({2, 3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R3b (K := K)) := by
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
    · change (R3b (K := K)).mul (bvec 0) (bvec 2) = 0
      rw [mul_R3b_02]
    · change (R3b (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R3b_12]
    · change (R3b (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R3b_22]
    · change (R3b (K := K)).mul (bvec 3) (bvec 2) = 0
      rw [mul_R3b_32]
    · change (R3b (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R3b_42]
    · change (R3b (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R3b_52]
    · change (R3b (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R3b_62]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R3b_03]
    · change (R3b (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R3b_13]
    · change (R3b (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3b_23]
    · change (R3b (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R3b_33]
    · change (R3b (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3b_43]
    · change (R3b (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3b_53]
    · change (R3b (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3b_63]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R3b_04]
    · change (R3b (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R3b_14]
    · change (R3b (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3b_24]
    · change (R3b (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R3b_34]
    · change (R3b (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3b_44]
    · change (R3b (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3b_54]
    · change (R3b (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3b_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R3b_05]
    · change (R3b (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R3b_15]
    · change (R3b (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3b_25]
    · change (R3b (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R3b_35]
    · change (R3b (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3b_45]
    · change (R3b (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3b_55]
    · change (R3b (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3b_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3b (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R3b_06]
    · change (R3b (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R3b_16]
    · change (R3b (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3b_26]
    · change (R3b (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R3b_36]
    · change (R3b (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3b_46]
    · change (R3b (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3b_56]
    · change (R3b (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3b_66]

lemma AnnR_R3b_eq : AnnR (R3b (K := K)) = coordSub ({2, 3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R3b_le AnnR_R3b_ge

lemma AnnA_R3b_eq : AnnA (R3b (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7)) := by
  change AnnL (R3b (K := K)) ⊓ AnnR (R3b (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7))
  rw [AnnL_R3b_eq, AnnR_R3b_eq, ← coordSub_inter]
  rw [show (({1, 4, 5, 6} : Finset (Fin 7)) ∩ ({2, 3, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({4, 5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R3b : Module.finrank K (A2 (R3b (K := K))) = 5 := by
  rw [A2_R3b_eq, finrank_coordSub]; rfl

lemma finrank_A3_R3b : Module.finrank K (A3 (R3b (K := K))) = 5 := by
  rw [A3_R3b_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R3b : Module.finrank K (AnnL (R3b (K := K))) = 4 := by
  rw [AnnL_R3b_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R3b : Module.finrank K (AnnR (R3b (K := K))) = 5 := by
  rw [AnnR_R3b_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R3b : Module.finrank K (AnnA (R3b (K := K))) = 3 := by
  rw [AnnA_R3b_eq, finrank_coordSub]; rfl

lemma InDecompClass_R3b : InDecompClass (R3b (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R3b]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({1, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({1, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({2, 3, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({2, 3, 4, 5, 6} : Finset (Fin 7))).card = 5 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 5))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R3b_eq]; exact hX0le
    · rw [AnnR_R3b_eq]; exact hY0le

lemma isNonNilpotent_R3b : IsNonNilpotentAlg (R3b (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R3b_00 (K := K)) (bvec_ne_zero 0)

lemma A2_R3c_le : A2 (R3c (K := K)) ≤ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A2_eq]
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, rfl⟩
  refine mul_mem_coordSub_of_bvec ?_ x y
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only
  · change (R3c (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_00]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3c (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_01]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3c (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_02]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3c (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_03]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_04]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_05]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_06]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_10]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_11]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_12]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_13]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_14]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_15]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_16]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_20]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_21]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_22]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_23]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_24]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_25]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_26]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_30]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3c (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_31]
    exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  · change (R3c (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_32]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_33]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_34]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_35]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_36]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_40]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_41]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_42]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_43]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_44]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_45]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_46]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_50]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_51]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_52]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_53]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_54]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_55]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 5) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_56]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_60]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_61]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_62]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_63]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_64]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_65]
    exact zero_mem _
  · change (R3c (K := K)).mul (bvec 6) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [mul_R3c_66]
    exact zero_mem _

lemma A2_R3c_ge : coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) ≤ A2 (R3c (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro k hk
  fin_cases k <;> dsimp only at hk ⊢
  ·
    change bvec 0 ∈ A2 (R3c (K := K))
    rw [← mul_R3c_00]
    exact mul_mem_A2 (R3c (K := K)) _ _
  ·
    change bvec 1 ∈ A2 (R3c (K := K))
    rw [← mul_R3c_01]
    exact mul_mem_A2 (R3c (K := K)) _ _
  ·
    change bvec 2 ∈ A2 (R3c (K := K))
    rw [← mul_R3c_02]
    exact mul_mem_A2 (R3c (K := K)) _ _
  ·
    change bvec 3 ∈ A2 (R3c (K := K))
    rw [← mul_R3c_30]
    exact mul_mem_A2 (R3c (K := K)) _ _
  ·
    change bvec 4 ∈ A2 (R3c (K := K))
    rw [← mul_R3c_31]
    exact mul_mem_A2 (R3c (K := K)) _ _
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma A2_R3c_eq : A2 (R3c (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) :=
  le_antisymm A2_R3c_le A2_R3c_ge

lemma A3_R3c_eq : A3 (R3c (K := K)) = coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  rw [A3_eq, A2_R3c_eq]
  refine powStep_coordSub_eq ?_ ?_
  · intro i hi
    fin_cases i <;> dsimp only at hi
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3c (K := K)).mul (bvec 0) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_00]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3c (K := K)).mul (bvec 0) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_01]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3c (K := K)).mul (bvec 0) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_02]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3c (K := K)).mul (bvec 0) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_03]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 0) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_04]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 0) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_05]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 0) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_06]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3c (K := K)).mul (bvec 1) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_10]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 1) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_11]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 1) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_12]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 1) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_13]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 1) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_14]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 1) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_15]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 1) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_16]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3c (K := K)).mul (bvec 2) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_20]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 2) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_21]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 2) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_22]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 2) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_23]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 2) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_24]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 2) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_25]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 2) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_26]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3c (K := K)).mul (bvec 3) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_30]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3c (K := K)).mul (bvec 3) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_31]
        exact bvec_mem_coordSub (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
      · change (R3c (K := K)).mul (bvec 3) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_32]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 3) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_33]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 3) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_34]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 3) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_35]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 3) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_36]
        exact zero_mem _
    ·
      intro j
      fin_cases j <;> dsimp only
      · change (R3c (K := K)).mul (bvec 4) (bvec 0) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_40]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 4) (bvec 1) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_41]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 4) (bvec 2) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_42]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 4) (bvec 3) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_43]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 4) (bvec 4) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_44]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 4) (bvec 5) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_45]
        exact zero_mem _
      · change (R3c (K := K)).mul (bvec 4) (bvec 6) ∈ coordSub ({0, 1, 2, 3, 4} : Finset (Fin 7))
        rw [mul_R3c_46]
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
      · change (R3c (K := K)).mul (bvec 0) (bvec 0) = bvec 0
        exact mul_R3c_00
    ·
      refine ⟨0, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3c (K := K)).mul (bvec 0) (bvec 1) = bvec 1
        exact mul_R3c_01
    ·
      refine ⟨0, ?_, 2, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3c (K := K)).mul (bvec 0) (bvec 2) = bvec 2
        exact mul_R3c_02
    ·
      refine ⟨3, ?_, 0, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3c (K := K)).mul (bvec 3) (bvec 0) = bvec 3
        exact mul_R3c_30
    ·
      refine ⟨3, ?_, 1, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
      · change (R3c (K := K)).mul (bvec 3) (bvec 1) = bvec 4
        exact mul_R3c_31
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
    ·
      exact absurd hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3c_le : AnnL (R3c (K := K)) ≤ coordSub ({1, 2, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnL_iff_bvec (R3c (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3c, Alg7.ofTable, Alg7.c, nR3c] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    have h0 := (mem_AnnL_iff_bvec (R3c (K := K)) x).mp hx 0
    have hk := congrFun h0 3
    simp only [Pi.zero_apply] at hk
    rw [mul_right_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3c, Alg7.ofTable, Alg7.c, nR3c] at hk
    norm_num at hk
    exact hk
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

lemma AnnL_R3c_ge : coordSub ({1, 2, 4, 5, 6} : Finset (Fin 7)) ≤ AnnL (R3c (K := K)) := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 1) (bvec 0) = 0
      rw [mul_R3c_10]
    · change (R3c (K := K)).mul (bvec 1) (bvec 1) = 0
      rw [mul_R3c_11]
    · change (R3c (K := K)).mul (bvec 1) (bvec 2) = 0
      rw [mul_R3c_12]
    · change (R3c (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R3c_13]
    · change (R3c (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R3c_14]
    · change (R3c (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R3c_15]
    · change (R3c (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R3c_16]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 2) (bvec 0) = 0
      rw [mul_R3c_20]
    · change (R3c (K := K)).mul (bvec 2) (bvec 1) = 0
      rw [mul_R3c_21]
    · change (R3c (K := K)).mul (bvec 2) (bvec 2) = 0
      rw [mul_R3c_22]
    · change (R3c (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3c_23]
    · change (R3c (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3c_24]
    · change (R3c (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3c_25]
    · change (R3c (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3c_26]
  ·
    exact absurd hi (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 4) (bvec 0) = 0
      rw [mul_R3c_40]
    · change (R3c (K := K)).mul (bvec 4) (bvec 1) = 0
      rw [mul_R3c_41]
    · change (R3c (K := K)).mul (bvec 4) (bvec 2) = 0
      rw [mul_R3c_42]
    · change (R3c (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3c_43]
    · change (R3c (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3c_44]
    · change (R3c (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3c_45]
    · change (R3c (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3c_46]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 5) (bvec 0) = 0
      rw [mul_R3c_50]
    · change (R3c (K := K)).mul (bvec 5) (bvec 1) = 0
      rw [mul_R3c_51]
    · change (R3c (K := K)).mul (bvec 5) (bvec 2) = 0
      rw [mul_R3c_52]
    · change (R3c (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3c_53]
    · change (R3c (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3c_54]
    · change (R3c (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3c_55]
    · change (R3c (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3c_56]
  ·
    rw [mem_AnnL_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 6) (bvec 0) = 0
      rw [mul_R3c_60]
    · change (R3c (K := K)).mul (bvec 6) (bvec 1) = 0
      rw [mul_R3c_61]
    · change (R3c (K := K)).mul (bvec 6) (bvec 2) = 0
      rw [mul_R3c_62]
    · change (R3c (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3c_63]
    · change (R3c (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3c_64]
    · change (R3c (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3c_65]
    · change (R3c (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3c_66]

lemma AnnL_R3c_eq : AnnL (R3c (K := K)) = coordSub ({1, 2, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnL_R3c_le AnnL_R3c_ge

lemma AnnR_R3c_le : AnnR (R3c (K := K)) ≤ coordSub ({3, 4, 5, 6} : Finset (Fin 7)) := by
  intro x hx
  rw [mem_coordSub_iff]
  intro i hi
  fin_cases i <;> dsimp only at hi ⊢
  ·
    have h0 := (mem_AnnR_iff_bvec (R3c (K := K)) x).mp hx 0
    have hk := congrFun h0 0
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3c, Alg7.ofTable, Alg7.c, nR3c] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3c (K := K)) x).mp hx 0
    have hk := congrFun h0 1
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3c, Alg7.ofTable, Alg7.c, nR3c] at hk
    norm_num at hk
    exact hk
  ·
    have h0 := (mem_AnnR_iff_bvec (R3c (K := K)) x).mp hx 0
    have hk := congrFun h0 2
    simp only [Pi.zero_apply] at hk
    rw [mul_left_bvec_apply, Fin.sum_univ_seven] at hk
    dsimp only [R3c, Alg7.ofTable, Alg7.c, nR3c] at hk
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

lemma AnnR_R3c_ge : coordSub ({3, 4, 5, 6} : Finset (Fin 7)) ≤ AnnR (R3c (K := K)) := by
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
    · change (R3c (K := K)).mul (bvec 0) (bvec 3) = 0
      rw [mul_R3c_03]
    · change (R3c (K := K)).mul (bvec 1) (bvec 3) = 0
      rw [mul_R3c_13]
    · change (R3c (K := K)).mul (bvec 2) (bvec 3) = 0
      rw [mul_R3c_23]
    · change (R3c (K := K)).mul (bvec 3) (bvec 3) = 0
      rw [mul_R3c_33]
    · change (R3c (K := K)).mul (bvec 4) (bvec 3) = 0
      rw [mul_R3c_43]
    · change (R3c (K := K)).mul (bvec 5) (bvec 3) = 0
      rw [mul_R3c_53]
    · change (R3c (K := K)).mul (bvec 6) (bvec 3) = 0
      rw [mul_R3c_63]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 0) (bvec 4) = 0
      rw [mul_R3c_04]
    · change (R3c (K := K)).mul (bvec 1) (bvec 4) = 0
      rw [mul_R3c_14]
    · change (R3c (K := K)).mul (bvec 2) (bvec 4) = 0
      rw [mul_R3c_24]
    · change (R3c (K := K)).mul (bvec 3) (bvec 4) = 0
      rw [mul_R3c_34]
    · change (R3c (K := K)).mul (bvec 4) (bvec 4) = 0
      rw [mul_R3c_44]
    · change (R3c (K := K)).mul (bvec 5) (bvec 4) = 0
      rw [mul_R3c_54]
    · change (R3c (K := K)).mul (bvec 6) (bvec 4) = 0
      rw [mul_R3c_64]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 0) (bvec 5) = 0
      rw [mul_R3c_05]
    · change (R3c (K := K)).mul (bvec 1) (bvec 5) = 0
      rw [mul_R3c_15]
    · change (R3c (K := K)).mul (bvec 2) (bvec 5) = 0
      rw [mul_R3c_25]
    · change (R3c (K := K)).mul (bvec 3) (bvec 5) = 0
      rw [mul_R3c_35]
    · change (R3c (K := K)).mul (bvec 4) (bvec 5) = 0
      rw [mul_R3c_45]
    · change (R3c (K := K)).mul (bvec 5) (bvec 5) = 0
      rw [mul_R3c_55]
    · change (R3c (K := K)).mul (bvec 6) (bvec 5) = 0
      rw [mul_R3c_65]
  ·
    rw [mem_AnnR_iff_bvec]
    intro j
    fin_cases j <;> dsimp only
    · change (R3c (K := K)).mul (bvec 0) (bvec 6) = 0
      rw [mul_R3c_06]
    · change (R3c (K := K)).mul (bvec 1) (bvec 6) = 0
      rw [mul_R3c_16]
    · change (R3c (K := K)).mul (bvec 2) (bvec 6) = 0
      rw [mul_R3c_26]
    · change (R3c (K := K)).mul (bvec 3) (bvec 6) = 0
      rw [mul_R3c_36]
    · change (R3c (K := K)).mul (bvec 4) (bvec 6) = 0
      rw [mul_R3c_46]
    · change (R3c (K := K)).mul (bvec 5) (bvec 6) = 0
      rw [mul_R3c_56]
    · change (R3c (K := K)).mul (bvec 6) (bvec 6) = 0
      rw [mul_R3c_66]

lemma AnnR_R3c_eq : AnnR (R3c (K := K)) = coordSub ({3, 4, 5, 6} : Finset (Fin 7)) :=
  le_antisymm AnnR_R3c_le AnnR_R3c_ge

lemma AnnA_R3c_eq : AnnA (R3c (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7)) := by
  change AnnL (R3c (K := K)) ⊓ AnnR (R3c (K := K)) = coordSub ({4, 5, 6} : Finset (Fin 7))
  rw [AnnL_R3c_eq, AnnR_R3c_eq, ← coordSub_inter]
  rw [show (({1, 2, 4, 5, 6} : Finset (Fin 7)) ∩ ({3, 4, 5, 6} : Finset (Fin 7)) : Finset (Fin 7)) = ({4, 5, 6} : Finset (Fin 7)) from rfl]

lemma finrank_A2_R3c : Module.finrank K (A2 (R3c (K := K))) = 5 := by
  rw [A2_R3c_eq, finrank_coordSub]; rfl

lemma finrank_A3_R3c : Module.finrank K (A3 (R3c (K := K))) = 5 := by
  rw [A3_R3c_eq, finrank_coordSub]; rfl

lemma finrank_AnnL_R3c : Module.finrank K (AnnL (R3c (K := K))) = 5 := by
  rw [AnnL_R3c_eq, finrank_coordSub]; rfl

lemma finrank_AnnR_R3c : Module.finrank K (AnnR (R3c (K := K))) = 4 := by
  rw [AnnR_R3c_eq, finrank_coordSub]; rfl

lemma finrank_AnnA_R3c : Module.finrank K (AnnA (R3c (K := K))) = 3 := by
  rw [AnnA_R3c_eq, finrank_coordSub]; rfl

lemma InDecompClass_R3c : InDecompClass (R3c (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [finrank_A2_R3c]
  · 
    obtain ⟨X0, hX0le, hX0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({1, 2, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({1, 2, 4, 5, 6} : Finset (Fin 7))).card = 5 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 5))
    obtain ⟨X1, hXcompl⟩ := Submodule.exists_isCompl X0
    have hX1dim : Module.finrank K X1 = 3 := finrank_compl_eq_three hXcompl hX0dim
    obtain ⟨Y0, hY0le, hY0dim⟩ := exists_four_sub_coordSub (K := K) (I := ({3, 4, 5, 6} : Finset (Fin 7)))
      (by have hc : (({3, 4, 5, 6} : Finset (Fin 7))).card = 4 := rfl; exact hc.symm ▸ (by norm_num : 4 ≤ 4))
    obtain ⟨Y1, hYcompl⟩ := Submodule.exists_isCompl Y0
    have hY1dim : Module.finrank K Y1 = 3 := finrank_compl_eq_three hYcompl hY0dim
    refine ⟨X1, X0, Y1, Y0, hXcompl.symm, hYcompl.symm, ?_, ?_, hX1dim, hY1dim⟩
    · rw [AnnL_R3c_eq]; exact hX0le
    · rw [AnnR_R3c_eq]; exact hY0le

lemma isNonNilpotent_R3c : IsNonNilpotentAlg (R3c (K := K)) :=
  isNonNilpotent_of_idempotent (mul_R3c_00 (K := K)) (bvec_ne_zero 0)

end ZpdDim7ModelSep
