import Research.Zpd.Dim7ModelBase
import Research.Zpd.Dim7ModelInvariantsR
import Research.Zpd.Dim7ModelLayerR1
import Research.Zpd.Dim7ModelLayerR2

/-!
# Pairwise separation of the eight non-nilpotent models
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

noncomputable def invR (A : Alg7 K) : ℕ × ℕ × ℕ × ℕ :=
  (Module.finrank K (A3 A), Module.finrank K (AnnL A),
    Module.finrank K (AnnR A), Module.finrank K (AnnA A))

lemma invR_R2 : invR (R2 (K := K)) = (5, 4, 4, 2) := by
  simp only [invR, finrank_A3_R2, finrank_AnnL_R2, finrank_AnnR_R2, finrank_AnnA_R2]

lemma invR_R3a : invR (R3a (K := K)) = (5, 4, 4, 3) := by
  simp only [invR, finrank_A3_R3a, finrank_AnnL_R3a, finrank_AnnR_R3a, finrank_AnnA_R3a]

lemma invR_R3b : invR (R3b (K := K)) = (5, 4, 5, 3) := by
  simp only [invR, finrank_A3_R3b, finrank_AnnL_R3b, finrank_AnnR_R3b, finrank_AnnA_R3b]

lemma invR_R3c : invR (R3c (K := K)) = (5, 5, 4, 3) := by
  simp only [invR, finrank_A3_R3c, finrank_AnnL_R3c, finrank_AnnR_R3c, finrank_AnnA_R3c]

lemma invR_R3d : invR (R3d (K := K)) = (5, 4, 4, 3) := by
  simp only [invR, finrank_A3_R3d, finrank_AnnL_R3d, finrank_AnnR_R3d, finrank_AnnA_R3d]

lemma invR_R4i : invR (R4i (K := K)) = (4, 4, 4, 2) := by
  simp only [invR, finrank_A3_R4i, finrank_AnnL_R4i, finrank_AnnR_R4i, finrank_AnnA_R4i]

lemma invR_R4p : invR (R4p (K := K)) = (4, 4, 4, 3) := by
  simp only [invR, finrank_A3_R4p, finrank_AnnL_R4p, finrank_AnnR_R4p, finrank_AnnA_R4p]

lemma invR_R6 : invR (R6 (K := K)) = (1, 4, 4, 4) := by
  simp only [invR, finrank_A3_R6, finrank_AnnL_R6, finrank_AnnR_R6, finrank_AnnA_R6]

lemma not_isIso_R2_R3a : ¬ IsIso (R2 (K := K)) (R3a (K := K)) := by
  intro h
  have hh := finrank_AnnA_eq_of_iso h
  rw [finrank_AnnA_R2, finrank_AnnA_R3a] at hh
  norm_num at hh

lemma not_isIso_R2_R3b : ¬ IsIso (R2 (K := K)) (R3b (K := K)) := by
  intro h
  have hh := finrank_AnnR_eq_of_iso h
  rw [finrank_AnnR_R2, finrank_AnnR_R3b] at hh
  norm_num at hh

lemma not_isIso_R2_R3c : ¬ IsIso (R2 (K := K)) (R3c (K := K)) := by
  intro h
  have hh := finrank_AnnL_eq_of_iso h
  rw [finrank_AnnL_R2, finrank_AnnL_R3c] at hh
  norm_num at hh

lemma not_isIso_R2_R3d : ¬ IsIso (R2 (K := K)) (R3d (K := K)) := by
  intro h
  have hh := finrank_AnnA_eq_of_iso h
  rw [finrank_AnnA_R2, finrank_AnnA_R3d] at hh
  norm_num at hh

lemma not_isIso_R2_R4i : ¬ IsIso (R2 (K := K)) (R4i (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R2, finrank_A3_R4i] at hh
  norm_num at hh

lemma not_isIso_R2_R4p : ¬ IsIso (R2 (K := K)) (R4p (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R2, finrank_A3_R4p] at hh
  norm_num at hh

lemma not_isIso_R2_R6 : ¬ IsIso (R2 (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R2, finrank_A3_R6] at hh
  norm_num at hh

lemma not_isIso_R3a_R3b : ¬ IsIso (R3a (K := K)) (R3b (K := K)) := by
  intro h
  have hh := finrank_AnnR_eq_of_iso h
  rw [finrank_AnnR_R3a, finrank_AnnR_R3b] at hh
  norm_num at hh

lemma not_isIso_R3a_R3c : ¬ IsIso (R3a (K := K)) (R3c (K := K)) := by
  intro h
  have hh := finrank_AnnL_eq_of_iso h
  rw [finrank_AnnL_R3a, finrank_AnnL_R3c] at hh
  norm_num at hh

lemma not_isIso_R3a_R3d : ¬ IsIso (R3a (K := K)) (R3d (K := K)) := by
  intro h
  exact not_HasTwoOrthIdempotents_R3d
    ((hasTwoOrthIdempotents_iff_of_iso h).mp HasTwoOrthIdempotents_R3a)

lemma not_isIso_R3a_R4i : ¬ IsIso (R3a (K := K)) (R4i (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3a, finrank_A3_R4i] at hh
  norm_num at hh

lemma not_isIso_R3a_R4p : ¬ IsIso (R3a (K := K)) (R4p (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3a, finrank_A3_R4p] at hh
  norm_num at hh

lemma not_isIso_R3a_R6 : ¬ IsIso (R3a (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3a, finrank_A3_R6] at hh
  norm_num at hh

lemma not_isIso_R3b_R3c : ¬ IsIso (R3b (K := K)) (R3c (K := K)) := by
  intro h
  have hh := finrank_AnnL_eq_of_iso h
  rw [finrank_AnnL_R3b, finrank_AnnL_R3c] at hh
  norm_num at hh

lemma not_isIso_R3b_R3d : ¬ IsIso (R3b (K := K)) (R3d (K := K)) := by
  intro h
  have hh := finrank_AnnR_eq_of_iso h
  rw [finrank_AnnR_R3b, finrank_AnnR_R3d] at hh
  norm_num at hh

lemma not_isIso_R3b_R4i : ¬ IsIso (R3b (K := K)) (R4i (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3b, finrank_A3_R4i] at hh
  norm_num at hh

lemma not_isIso_R3b_R4p : ¬ IsIso (R3b (K := K)) (R4p (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3b, finrank_A3_R4p] at hh
  norm_num at hh

lemma not_isIso_R3b_R6 : ¬ IsIso (R3b (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3b, finrank_A3_R6] at hh
  norm_num at hh

lemma not_isIso_R3c_R3d : ¬ IsIso (R3c (K := K)) (R3d (K := K)) := by
  intro h
  have hh := finrank_AnnL_eq_of_iso h
  rw [finrank_AnnL_R3c, finrank_AnnL_R3d] at hh
  norm_num at hh

lemma not_isIso_R3c_R4i : ¬ IsIso (R3c (K := K)) (R4i (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3c, finrank_A3_R4i] at hh
  norm_num at hh

lemma not_isIso_R3c_R4p : ¬ IsIso (R3c (K := K)) (R4p (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3c, finrank_A3_R4p] at hh
  norm_num at hh

lemma not_isIso_R3c_R6 : ¬ IsIso (R3c (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3c, finrank_A3_R6] at hh
  norm_num at hh

lemma not_isIso_R3d_R4i : ¬ IsIso (R3d (K := K)) (R4i (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3d, finrank_A3_R4i] at hh
  norm_num at hh

lemma not_isIso_R3d_R4p : ¬ IsIso (R3d (K := K)) (R4p (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3d, finrank_A3_R4p] at hh
  norm_num at hh

lemma not_isIso_R3d_R6 : ¬ IsIso (R3d (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R3d, finrank_A3_R6] at hh
  norm_num at hh

lemma not_isIso_R4i_R4p : ¬ IsIso (R4i (K := K)) (R4p (K := K)) := by
  intro h
  have hh := finrank_AnnA_eq_of_iso h
  rw [finrank_AnnA_R4i, finrank_AnnA_R4p] at hh
  norm_num at hh

lemma not_isIso_R4i_R6 : ¬ IsIso (R4i (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R4i, finrank_A3_R6] at hh
  norm_num at hh

lemma not_isIso_R4p_R6 : ¬ IsIso (R4p (K := K)) (R6 (K := K)) := by
  intro h
  have hh := finrank_A3_eq_of_iso h
  rw [finrank_A3_R4p, finrank_A3_R6] at hh
  norm_num at hh


/-- The invariant tuple is preserved by every algebra isomorphism. -/
lemma invR_eq_of_iso {A B : Alg7 K} (h : IsIso A B) : invR A = invR B := by
  simp only [invR]
  rw [finrank_A3_eq_of_iso h, finrank_AnnL_eq_of_iso h,
    finrank_AnnR_eq_of_iso h, finrank_AnnA_eq_of_iso h]

/-- The eight non-nilpotent models in the paper's order. -/
def model8 : Fin 8 → Alg7 K
  | 0 => R2
  | 1 => R3a
  | 2 => R3b
  | 3 => R3c
  | 4 => R3d
  | 5 => R4i
  | 6 => R4p
  | 7 => R6

/-- The eight non-nilpotent models are pairwise non-isomorphic over every
field.  The invariant tuple separates all pairs except `R3a` and `R3d`; that
pair is separated by the existence of two nonzero orthogonal idempotents. -/
theorem model8_pairwise_not_isIso (i j : Fin 8) (hij : i ≠ j) :
    ¬ IsIso (model8 (K := K) i) (model8 (K := K) j) := by
  intro h
  by_cases hspecial : (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)
  · rcases hspecial with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_isIso_R3a_R3d h
    · exact not_isIso_R3a_R3d (isIso_symm h)
  · have hi := invR_eq_of_iso h
    fin_cases i <;> fin_cases j <;>
      simp only [model8, invR_R2, invR_R3a, invR_R3b, invR_R3c, invR_R3d,
        invR_R4i, invR_R4p, invR_R6, Fin.reduceFinMk] at hi <;>
      norm_num at hi
    all_goals first
      | exact absurd rfl hij
      | exact hspecial (by norm_num)

/-- Once existence of a model isomorphism is known, pairwise separation gives
uniqueness of the model index. -/
theorem existsUnique_model8_iso_of_exists {A : Alg7 K}
    (h : ∃ i : Fin 8, IsIso A (model8 (K := K) i)) :
    ∃! i : Fin 8, IsIso A (model8 (K := K) i) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact model8_pairwise_not_isIso i j (fun h => hji h.symm)
    (isIso_trans (isIso_symm hi) hj)

end ZpdDim7ModelSep
