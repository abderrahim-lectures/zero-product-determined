/-!
# Upper bound 41 for the A_3 and A_4 affine rank problem

This file proves `lem:upper-41`: no affine codimension-two subspace avoids
rank at most two in `V_{K_3}` or `V_{K_4}`, giving the upper bound 41.
-/

import Research.Zpd.AffineRankA4Statements
import Research.Zpd.AffineRankA4
import Research.Zpd.AffineRankA4Reductions

open Matrix ZpdAffineRank
open scoped BigOperators Matrix
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Upper41

variable {K : Type*} [Field K]
abbrev M77 (K : Type*) := Matrix (Fin 7) (Fin 7) K
abbrev V4 (K : Type*) [Field K] := Zpd.A4Lower.VK4 (K := K)
abbrev V3 (K : Type*) [Field K] := Zpd.A4Lower.VK3 K

def E (i j : Fin 7) : M77 K := Matrix.single i j (1 : K)

def IsExcl4 (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨
  (i = 3 ∧ j = 0) ∨ (i = 4 ∧ j = 0) ∨ (i = 5 ∧ j = 1) ∨ (i = 6 ∧ j = 2)

def IsExcl3 (i j : Fin 7) : Prop :=
  (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 3) ∨
  (i = 2 ∧ j = 0) ∨ (i = 5 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨
  (i = 4 ∧ j = 2) ∨ (i = 6 ∧ j = 1)

instance decIsExcl4 (i j : Fin 7) : Decidable (IsExcl4 i j) := by
  unfold IsExcl4
  infer_instance

instance decIsExcl3 (i j : Fin 7) : Decidable (IsExcl3 i j) := by
  unfold IsExcl3
  infer_instance

lemma single_apply_zero_of_excl4 {i j a b : Fin 7} (h : ¬ IsExcl4 i j) (ha : IsExcl4 a b) :
    (E (K := K) i j) a b = 0 := by
  rw [E, Matrix.single_apply]
  have hne : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    exact h ha
  rw [ite_eq_right hne]

lemma single_apply_zero_of_excl3 {i j a b : Fin 7} (h : ¬ IsExcl3 i j) (ha : IsExcl3 a b) :
    (E (K := K) i j) a b = 0 := by
  rw [E, Matrix.single_apply]
  have hne : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    exact h ha
  rw [ite_eq_right hne]

lemma single_mem_VK4 {i j : Fin 7} (h : ¬ IsExcl4 i j) : E (K := K) i j ∈ V4 K := by
  rw [Zpd.A4Lower.mem_VK4_iff]
  have h00 : IsExcl4 (0 : Fin 7) 0 := by unfold IsExcl4; norm_num
  have h10 : IsExcl4 (1 : Fin 7) 0 := by unfold IsExcl4; norm_num
  have h20 : IsExcl4 (2 : Fin 7) 0 := by unfold IsExcl4; norm_num
  have h30 : IsExcl4 (3 : Fin 7) 0 := by unfold IsExcl4; norm_num
  have h40 : IsExcl4 (4 : Fin 7) 0 := by unfold IsExcl4; norm_num
  have h51 : IsExcl4 (5 : Fin 7) 1 := by unfold IsExcl4; norm_num
  have h62 : IsExcl4 (6 : Fin 7) 2 := by unfold IsExcl4; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact single_apply_zero_of_excl4 h h00
  · exact single_apply_zero_of_excl4 h h10
  · exact single_apply_zero_of_excl4 h h20
  · exact single_apply_zero_of_excl4 h h30
  · rw [single_apply_zero_of_excl4 h h40, single_apply_zero_of_excl4 h h51,
      single_apply_zero_of_excl4 h h62]
    norm_num

lemma single_mem_VK3 {i j : Fin 7} (h : ¬ IsExcl3 i j) : E (K := K) i j ∈ V3 K := by
  rw [Zpd.A4Lower.mem_VK3_iff]
  have h00 : IsExcl3 (0 : Fin 7) 0 := by unfold IsExcl3; norm_num
  have h10 : IsExcl3 (1 : Fin 7) 0 := by unfold IsExcl3; norm_num
  have h43 : IsExcl3 (4 : Fin 7) 3 := by unfold IsExcl3; norm_num
  have h20 : IsExcl3 (2 : Fin 7) 0 := by unfold IsExcl3; norm_num
  have h51 : IsExcl3 (5 : Fin 7) 1 := by unfold IsExcl3; norm_num
  have h30 : IsExcl3 (3 : Fin 7) 0 := by unfold IsExcl3; norm_num
  have h42 : IsExcl3 (4 : Fin 7) 2 := by unfold IsExcl3; norm_num
  have h61 : IsExcl3 (6 : Fin 7) 1 := by unfold IsExcl3; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact single_apply_zero_of_excl3 h h00
  · exact single_apply_zero_of_excl3 h h10
  · exact single_apply_zero_of_excl3 h h43
  · rw [single_apply_zero_of_excl3 h h20, single_apply_zero_of_excl3 h h51]; norm_num
  · rw [single_apply_zero_of_excl3 h h30, single_apply_zero_of_excl3 h h42,
      single_apply_zero_of_excl3 h h61]
    norm_num

noncomputable def pureVec4 (p : Fin 7 × Fin 7) : V4 K :=
  if h : IsExcl4 p.1 p.2 then 0 else ⟨E p.1 p.2, single_mem_VK4 h⟩

noncomputable def pureVec3 (p : Fin 7 × Fin 7) : V3 K :=
  if h : IsExcl3 p.1 p.2 then 0 else ⟨E p.1 p.2, single_mem_VK3 h⟩

lemma pureVec4_coe_of_mem (p : Fin 7 × Fin 7) (h : IsExcl4 p.1 p.2) :
    (pureVec4 (K := K) p : M77 K) = 0 := by
  unfold pureVec4
  rw [dite_eq_left h]
  simp only [Submodule.coe_zero]

lemma pureVec4_coe_of_not_mem (p : Fin 7 × Fin 7) (h : ¬ IsExcl4 p.1 p.2) :
    (pureVec4 (K := K) p : M77 K) = E p.1 p.2 := by
  unfold pureVec4
  rw [dite_eq_right h]

lemma pureVec3_coe_of_mem (p : Fin 7 × Fin 7) (h : IsExcl3 p.1 p.2) :
    (pureVec3 (K := K) p : M77 K) = 0 := by
  unfold pureVec3
  rw [dite_eq_left h]
  simp only [Submodule.coe_zero]

lemma pureVec3_coe_of_not_mem (p : Fin 7 × Fin 7) (h : ¬ IsExcl3 p.1 p.2) :
    (pureVec3 (K := K) p : M77 K) = E p.1 p.2 := by
  unfold pureVec3
  rw [dite_eq_right h]

noncomputable def B4 : V4 K := ⟨E 5 1 - E 4 0, by
  rw [Zpd.A4Lower.mem_VK4_iff]
  simp only [E, Matrix.sub_apply, Matrix.single_apply]
  norm_num⟩
noncomputable def C4 : V4 K := ⟨E 6 2 - E 4 0, by
  rw [Zpd.A4Lower.mem_VK4_iff]
  simp only [E, Matrix.sub_apply, Matrix.single_apply]
  norm_num⟩
noncomputable def B3 : V3 K := ⟨E 5 1 - E 2 0, by
  rw [Zpd.A4Lower.mem_VK3_iff]
  simp only [E, Matrix.sub_apply, Matrix.single_apply]
  norm_num⟩
noncomputable def C3 : V3 K := ⟨E 4 2 - E 3 0, by
  rw [Zpd.A4Lower.mem_VK3_iff]
  simp only [E, Matrix.sub_apply, Matrix.single_apply]
  norm_num⟩
noncomputable def D3 : V3 K := ⟨E 6 1 - E 3 0, by
  rw [Zpd.A4Lower.mem_VK3_iff]
  simp only [E, Matrix.sub_apply, Matrix.single_apply]
  norm_num⟩

lemma smul_E_eq_single (i j : Fin 7) (a : K) :
    a • E (K := K) i j = Matrix.single i j a := by
  rw [E, Matrix.smul_single]
  simp only [smul_eq_mul, mul_one]

lemma sum_pureVec4 (M : M77 K) :
    (∑ p : Fin 7 × Fin 7, M p.1 p.2 • (pureVec4 (K := K) p : M77 K)) =
      Matrix.of (fun i j => if IsExcl4 i j then 0 else M i j) := by
  let R : M77 K := Matrix.of (fun i j => if IsExcl4 i j then 0 else M i j)
  have hterm : ∀ p : Fin 7 × Fin 7,
      M p.1 p.2 • (pureVec4 (K := K) p : M77 K) =
        Matrix.single p.1 p.2 (R p.1 p.2) := by
    intro p
    by_cases h : IsExcl4 p.1 p.2
    · have hR : R p.1 p.2 = 0 := by
        change (if IsExcl4 p.1 p.2 then (0 : K) else M p.1 p.2) = 0
        rw [ite_eq_left h]
      rw [pureVec4_coe_of_mem (K := K) p h, smul_zero, hR]
      exact (Matrix.single_zero p.1 p.2).symm
    · have hR : R p.1 p.2 = M p.1 p.2 := by
        change (if IsExcl4 p.1 p.2 then (0 : K) else M p.1 p.2) = M p.1 p.2
        rw [ite_eq_right h]
      rw [pureVec4_coe_of_not_mem (K := K) p h, hR, smul_E_eq_single]
  calc
    (∑ p : Fin 7 × Fin 7, M p.1 p.2 • (pureVec4 (K := K) p : M77 K))
        = ∑ p : Fin 7 × Fin 7, Matrix.single p.1 p.2 (R p.1 p.2) := by
          exact Finset.sum_congr rfl (fun p _ => hterm p)
    _ = ∑ i : Fin 7, ∑ j : Fin 7, Matrix.single i j (R i j) := by
          rw [Fintype.sum_prod_type]
    _ = R := (Matrix.matrix_eq_sum_single R).symm
    _ = Matrix.of (fun i j => if IsExcl4 i j then 0 else M i j) := rfl

lemma sum_pureVec3 (M : M77 K) :
    (∑ p : Fin 7 × Fin 7, M p.1 p.2 • (pureVec3 (K := K) p : M77 K)) =
      Matrix.of (fun i j => if IsExcl3 i j then 0 else M i j) := by
  let R : M77 K := Matrix.of (fun i j => if IsExcl3 i j then 0 else M i j)
  have hterm : ∀ p : Fin 7 × Fin 7,
      M p.1 p.2 • (pureVec3 (K := K) p : M77 K) =
        Matrix.single p.1 p.2 (R p.1 p.2) := by
    intro p
    by_cases h : IsExcl3 p.1 p.2
    · have hR : R p.1 p.2 = 0 := by
        change (if IsExcl3 p.1 p.2 then (0 : K) else M p.1 p.2) = 0
        rw [ite_eq_left h]
      rw [pureVec3_coe_of_mem (K := K) p h, smul_zero, hR]
      exact (Matrix.single_zero p.1 p.2).symm
    · have hR : R p.1 p.2 = M p.1 p.2 := by
        change (if IsExcl3 p.1 p.2 then (0 : K) else M p.1 p.2) = M p.1 p.2
        rw [ite_eq_right h]
      rw [pureVec3_coe_of_not_mem (K := K) p h, hR, smul_E_eq_single]
  calc
    (∑ p : Fin 7 × Fin 7, M p.1 p.2 • (pureVec3 (K := K) p : M77 K))
        = ∑ p : Fin 7 × Fin 7, Matrix.single p.1 p.2 (R p.1 p.2) := by
          exact Finset.sum_congr rfl (fun p _ => hterm p)
    _ = ∑ i : Fin 7, ∑ j : Fin 7, Matrix.single i j (R i j) := by
          rw [Fintype.sum_prod_type]
    _ = R := (Matrix.matrix_eq_sum_single R).symm
    _ = Matrix.of (fun i j => if IsExcl3 i j then 0 else M i j) := rfl

lemma R4_eq (M : M77 K) (hM : M ∈ V4 K) :
    Matrix.of (fun i j => if IsExcl4 i j then 0 else M i j) =
      M - M 5 1 • (B4 (K := K) : M77 K) - M 6 2 • (C4 (K := K) : M77 K) := by
  have h4 := hM
  rw [Zpd.A4Lower.mem_VK4_iff] at h4
  rcases h4 with ⟨h00, h10, h20, h30, hsum⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, IsExcl4, B4, C4, E,
      Matrix.single_apply, smul_eq_mul, h00, h10, h20, h30, hsum]
  all_goals norm_num
  all_goals simp only [h00, h10, h20, h30, hsum]
  all_goals try ring

lemma R3_eq (M : M77 K) (hM : M ∈ V3 K) :
    Matrix.of (fun i j => if IsExcl3 i j then 0 else M i j) =
      M - M 5 1 • (B3 (K := K) : M77 K) - M 4 2 • (C3 (K := K) : M77 K) -
        M 6 1 • (D3 (K := K) : M77 K) := by
  have h3 := hM
  rw [Zpd.A4Lower.mem_VK3_iff] at h3
  rcases h3 with ⟨h00, h10, h43, hsum1, hsum2⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, IsExcl3, B3, C3, D3, E,
      Matrix.single_apply, smul_eq_mul, h00, h10, h43, hsum1, hsum2]
  all_goals norm_num
  all_goals simp only [h00, h10, h43, hsum1, hsum2]
  all_goals try ring

lemma decomp_V4 (M : M77 K) (hM : M ∈ V4 K) :
    M = (∑ p : Fin 7 × Fin 7, M p.1 p.2 • (pureVec4 (K := K) p : M77 K)) +
      M 5 1 • (B4 (K := K) : M77 K) + M 6 2 • (C4 (K := K) : M77 K) := by
  have hR := R4_eq (K := K) M hM
  have hs := sum_pureVec4 (K := K) M
  rw [← hs] at hR
  calc
    M = (M - M 5 1 • (B4 (K := K) : M77 K) - M 6 2 • (C4 (K := K) : M77 K)) +
          M 5 1 • (B4 (K := K) : M77 K) + M 6 2 • (C4 (K := K) : M77 K) := by abel
    _ = _ := by rw [← hR]

lemma decomp_V3 (M : M77 K) (hM : M ∈ V3 K) :
    M = (∑ p : Fin 7 × Fin 7, M p.1 p.2 • (pureVec3 (K := K) p : M77 K)) +
      M 5 1 • (B3 (K := K) : M77 K) + M 4 2 • (C3 (K := K) : M77 K) +
      M 6 1 • (D3 (K := K) : M77 K) := by
  have hR := R3_eq (K := K) M hM
  have hs := sum_pureVec3 (K := K) M
  rw [← hs] at hR
  calc
    M = (M - M 5 1 • (B3 (K := K) : M77 K) - M 4 2 • (C3 (K := K) : M77 K) -
          M 6 1 • (D3 (K := K) : M77 K)) +
          M 5 1 • (B3 (K := K) : M77 K) + M 4 2 • (C3 (K := K) : M77 K) +
          M 6 1 • (D3 (K := K) : M77 K) := by abel
    _ = _ := by rw [← hR]


def e (i : Fin 7) : Fin 7 → K := Pi.single i (1 : K)

lemma single_eq_vecMulVec (i j : Fin 7) (a : K) :
    (Matrix.single i j a : M77 K) = Matrix.vecMulVec (a • e i) (e j) := by
  have h1 : (Matrix.single i j (1 : K) : M77 K) =
      Matrix.vecMulVec (Pi.single i (1 : K) : Fin 7 → K) (Pi.single j (1 : K)) :=
    Matrix.single_eq_single_vecMulVec_single i j
  calc
    (Matrix.single i j a : M77 K) = a • (Matrix.single i j (1 : K) : M77 K) := by
      rw [Matrix.smul_single]
      simp only [smul_eq_mul, mul_one]
    _ = a • Matrix.vecMulVec (Pi.single i (1 : K) : Fin 7 → K) (Pi.single j (1 : K)) := by
      rw [h1]
    _ = Matrix.vecMulVec (a • e i) (e j) := by
      rw [Matrix.smul_vecMulVec]
      rfl

lemma smul_single_one (i j : Fin 7) (a : K) :
    a • (Matrix.single i j (1 : K) : M77 K) = Matrix.single i j a := by
  rw [Matrix.smul_single]
  simp only [smul_eq_mul, mul_one]

lemma rank_single_le_one (i j : Fin 7) (a : K) :
    (Matrix.single i j a : M77 K).rank ≤ 1 := by
  rw [single_eq_vecMulVec]
  exact Matrix.rank_vecMulVec_le _ _

lemma rank_smul_le (c : K) (M : M77 K) : (c • M).rank ≤ M.rank := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, Matrix.rank_zero]
    exact Nat.zero_le _
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero hc)]

lemma rank_add_of_le_one {A B : M77 K} (hA : A.rank ≤ 1) (hB : B.rank ≤ 1) :
    (A + B).rank ≤ 2 := by
  have h := ZpdAffineRankA4.rank_add_le A B
  linarith

lemma rank_le_two_of_rows (M : M77 K) (r s : Fin 7)
    (h : ∀ i j, M i j ≠ 0 → i = r ∨ i = s) : M.rank ≤ 2 := by
  have hsupp : Function.support M.row ⊆ ({r, s} : Finset (Fin 7)) := by
    intro i hi
    change M.row i ≠ 0 at hi
    by_contra hmem
    have hir : i ≠ r := by
      intro hri
      apply hmem
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl hri
    have his : i ≠ s := by
      intro hsi
      apply hmem
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr hsi
    apply hi
    funext j
    by_contra hj
    exact (h i j hj).elim hir his
  have hle := Matrix.rank_le_card_of_support_subset M ({r, s} : Finset (Fin 7)) hsupp
  exact le_trans hle Finset.card_le_two

lemma rank_le_two_of_cols (M : M77 K) (c d : Fin 7)
    (h : ∀ i j, M i j ≠ 0 → j = c ∨ j = d) : M.rank ≤ 2 := by
  have h' : M.transpose.rank ≤ 2 := by
    apply rank_le_two_of_rows M.transpose c d
    intro j i hji
    exact h i j hji
  rwa [Matrix.rank_transpose] at h'

lemma vec_expand (r i c j : Fin 7) (a b : K) :
    Matrix.vecMulVec (e r + e i) (a • e c + b • e j) =
      a • (Matrix.single r c (1 : K) : M77 K) +
        b • (Matrix.single r j (1 : K) : M77 K) +
        a • (Matrix.single i c (1 : K) : M77 K) +
        b • (Matrix.single i j (1 : K) : M77 K) := by
  rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
  rw [Matrix.vecMulVec_smul, Matrix.vecMulVec_smul,
      Matrix.vecMulVec_smul, Matrix.vecMulVec_smul]
  dsimp [e]
  rw [← Matrix.single_eq_single_vecMulVec_single r c,
      ← Matrix.single_eq_single_vecMulVec_single r j,
      ← Matrix.single_eq_single_vecMulVec_single i c,
      ← Matrix.single_eq_single_vecMulVec_single i j]
  abel_nf

lemma vec_expand2 (r i c j : Fin 7) (a b : K) :
    Matrix.vecMulVec (e r + e i) ((-a) • e c + b • e j) =
      (-a) • (Matrix.single r c (1 : K) : M77 K) +
        b • (Matrix.single r j (1 : K) : M77 K) +
        (-a) • (Matrix.single i c (1 : K) : M77 K) +
        b • (Matrix.single i j (1 : K) : M77 K) := by
  rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
  rw [Matrix.vecMulVec_smul, Matrix.vecMulVec_smul,
      Matrix.vecMulVec_smul, Matrix.vecMulVec_smul]
  dsimp [e]
  rw [← Matrix.single_eq_single_vecMulVec_single r c,
      ← Matrix.single_eq_single_vecMulVec_single r j,
      ← Matrix.single_eq_single_vecMulVec_single i c,
      ← Matrix.single_eq_single_vecMulVec_single i j]
  abel_nf

lemma rank_rect_left (r1 r2 c1 c2 i j : Fin 7) (a b : K) :
    (a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K) +
      a • (Matrix.single i c2 (1 : K) : M77 K) +
      b • (Matrix.single r2 j (1 : K) : M77 K)).rank ≤ 2 := by
  have heq : a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K) +
      a • (Matrix.single i c2 (1 : K) : M77 K) +
      b • (Matrix.single r2 j (1 : K) : M77 K) =
      (-a) • (Matrix.single r1 c1 (1 : K) : M77 K) +
        Matrix.vecMulVec (e r2 + e i) (a • e c2 + b • e j) := by
    rw [vec_expand, smul_sub]
    simp only [neg_smul, one_smul, smul_smul]
    abel_nf
  rw [heq]
  apply rank_add_of_le_one
  · exact le_trans (rank_smul_le (-a) _) (rank_single_le_one r1 c1 1)
  · exact Matrix.rank_vecMulVec_le _ _

lemma rank_rect_right (r1 r2 c1 c2 i j : Fin 7) (a b : K) :
    (a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K) +
      (-a) • (Matrix.single i c1 (1 : K) : M77 K) +
      b • (Matrix.single r1 j (1 : K) : M77 K)).rank ≤ 2 := by
  have heq : a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K) +
      (-a) • (Matrix.single i c1 (1 : K) : M77 K) +
      b • (Matrix.single r1 j (1 : K) : M77 K) =
      a • (Matrix.single r2 c2 (1 : K) : M77 K) +
        Matrix.vecMulVec (e r1 + e i) ((-a) • e c1 + b • e j) := by
    rw [vec_expand2, smul_sub]
    simp only [neg_smul, one_smul, smul_smul]
    abel_nf
  rw [heq]
  apply rank_add_of_le_one
  · exact le_trans (rank_smul_le a _) (rank_single_le_one r2 c2 1)
  · exact Matrix.rank_vecMulVec_le _ _

lemma vec_expand_c3 (a : K) (i : Fin 7) (b : K) :
    Matrix.vecMulVec (a • e 4 + e 3) ((-a) • e 0 + e 2) + b • (Matrix.single i 3 (1 : K) : M77 K) =
      a • (Matrix.single 4 2 (1 : K) - Matrix.single 3 0 (1 : K) : M77 K) +
        b • (Matrix.single i 3 (1 : K) : M77 K) +
        (Matrix.single 3 2 (1 : K) : M77 K) +
        (-(a * a)) • (Matrix.single 4 0 (1 : K) : M77 K) := by
  have houter : Matrix.vecMulVec (a • e 4 + e 3) ((-a) • e 0 + e 2) =
      (-(a * a)) • (Matrix.single 4 0 (1 : K) : M77 K) +
        a • (Matrix.single 4 2 (1 : K) : M77 K) +
        (-a) • (Matrix.single 3 0 (1 : K) : M77 K) +
        (Matrix.single 3 2 (1 : K) : M77 K) := by
    rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]
    dsimp [e]
    rw [← Matrix.single_eq_single_vecMulVec_single 4 0,
        ← Matrix.single_eq_single_vecMulVec_single 4 2,
        ← Matrix.single_eq_single_vecMulVec_single 3 0,
        ← Matrix.single_eq_single_vecMulVec_single 3 2]
    rw [smul_smul]
    have hcoef : a * (-a) = -(a * a) := by ring
    rw [hcoef]
    simp only [neg_smul, one_smul, smul_smul]
    abel_nf
  rw [houter, smul_sub]
  simp only [neg_smul, one_smul, smul_smul]
  abel_nf

lemma rank_c3_special (a : K) (i : Fin 7) (b : K) :
    (a • (Matrix.single 4 2 (1 : K) - Matrix.single 3 0 (1 : K) : M77 K) +
      b • (Matrix.single i 3 (1 : K) : M77 K) +
      (Matrix.single 3 2 (1 : K) : M77 K) +
      (-(a * a)) • (Matrix.single 4 0 (1 : K) : M77 K)).rank ≤ 2 := by
  rw [← vec_expand_c3 (K := K) a i b]
  apply rank_add_of_le_one
  · exact Matrix.rank_vecMulVec_le _ _
  · exact le_trans (rank_smul_le b _) (rank_single_le_one i 3 1)


lemma rank_special_le_two (r1 r2 c1 c2 : Fin 7) (a : K) :
    (a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K)).rank ≤ 2 := by
  have heq : a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) =
      a • (Matrix.single r2 c2 (1 : K) : M77 K) +
        (-a) • (Matrix.single r1 c1 (1 : K) : M77 K) := by
    rw [smul_sub]
    module
  rw [heq]
  apply rank_add_of_le_one
  · exact le_trans (rank_smul_le a _) (rank_single_le_one r2 c2 1)
  · exact le_trans (rank_smul_le (-a) _) (rank_single_le_one r1 c1 1)

lemma rank_special_adj (r1 r2 c1 c2 i j : Fin 7) (a b : K)
    (h : i = r1 ∨ i = r2 ∨ j = c1 ∨ j = c2) :
    (a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K)).rank ≤ 2 := by
  by_cases hir : i = r1 ∨ i = r2
  · refine rank_le_two_of_rows (M := a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K)) r1 r2 ?_
    intro r c hne
    by_contra hr
    have hr1 : r ≠ r1 := fun h1 => hr (Or.inl h1)
    have hr2 : r ≠ r2 := fun h2 => hr (Or.inr h2)
    apply hne
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    have h2' : ¬ (r2 = r ∧ c2 = c) := by rintro ⟨h1, _⟩; exact hr2 h1.symm
    have h1' : ¬ (r1 = r ∧ c1 = c) := by rintro ⟨h1, _⟩; exact hr1 h1.symm
    have hi' : ¬ (i = r ∧ j = c) := by
      rintro ⟨h1, _⟩
      exact hr (by rw [← h1]; exact hir)
    rw [if_neg h2', if_neg h1', if_neg hi']
    simp only [sub_zero, mul_zero, zero_add, add_zero]
  · have hjc : j = c1 ∨ j = c2 := by
      rcases h with h1 | h2 | h3 | h4
      · exact (hir (Or.inl h1)).elim
      · exact (hir (Or.inr h2)).elim
      · exact Or.inl h3
      · exact Or.inr h4
    refine rank_le_two_of_cols (M := a • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K) : M77 K) +
      b • (Matrix.single i j (1 : K) : M77 K)) c1 c2 ?_
    intro r c hne
    by_contra hc
    have hc1 : c ≠ c1 := fun h1 => hc (Or.inl h1)
    have hc2 : c ≠ c2 := fun h2 => hc (Or.inr h2)
    apply hne
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    have h2' : ¬ (r2 = r ∧ c2 = c) := by rintro ⟨_, h1⟩; exact hc2 h1.symm
    have h1' : ¬ (r1 = r ∧ c1 = c) := by rintro ⟨_, h1⟩; exact hc1 h1.symm
    have hj' : ¬ (i = r ∧ j = c) := by
      rintro ⟨_, h1⟩
      exact hc (by rw [← h1]; exact hjc)
    rw [if_neg h2', if_neg h1', if_neg hj']
    simp only [sub_zero, mul_zero, zero_add, add_zero]

lemma rank_l0_K4 (α β : K) :
    (α • ((Matrix.single 5 1 (1 : K) - Matrix.single 4 0 (1 : K)) : M77 K) +
      β • ((Matrix.single 6 2 (1 : K) - Matrix.single 4 0 (1 : K)) : M77 K) +
      (Matrix.single 4 1 (1 : K) : M77 K) +
      (-((α + β) * α)) • (Matrix.single 5 0 (1 : K) : M77 K)).rank ≤ 2 := by
  have houter : Matrix.vecMulVec (e 4 + α • e 5) ((-(α + β)) • e 0 + e 1) =
      (-(α + β)) • (Matrix.single 4 0 (1 : K) : M77 K) +
        (Matrix.single 4 1 (1 : K) : M77 K) +
        (α * (-(α + β))) • (Matrix.single 5 0 (1 : K) : M77 K) +
        α • (Matrix.single 5 1 (1 : K) : M77 K) := by
    simp only [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.smul_vecMulVec,
      Matrix.vecMulVec_smul, smul_smul]
    dsimp [e]
    rw [← Matrix.single_eq_single_vecMulVec_single 4 0,
        ← Matrix.single_eq_single_vecMulVec_single 4 1,
        ← Matrix.single_eq_single_vecMulVec_single 5 0,
        ← Matrix.single_eq_single_vecMulVec_single 5 1]
    module
  have heq : α • ((Matrix.single 5 1 (1 : K) - Matrix.single 4 0 (1 : K)) : M77 K) +
      β • ((Matrix.single 6 2 (1 : K) - Matrix.single 4 0 (1 : K)) : M77 K) +
      (Matrix.single 4 1 (1 : K) : M77 K) +
      (-((α + β) * α)) • (Matrix.single 5 0 (1 : K) : M77 K) =
      Matrix.vecMulVec (e 4 + α • e 5) ((-(α + β)) • e 0 + e 1) +
        β • (Matrix.single 6 2 (1 : K) : M77 K) := by
    rw [houter, smul_sub, smul_sub]
    module
  rw [heq]
  apply rank_add_of_le_one
  · exact Matrix.rank_vecMulVec_le _ _
  · exact le_trans (rank_smul_le β _) (rank_single_le_one 6 2 1)

lemma rank_l0_K3 (α β γ : K) :
    (α • ((Matrix.single 5 1 (1 : K) - Matrix.single 2 0 (1 : K)) : M77 K) +
      β • ((Matrix.single 4 2 (1 : K) - Matrix.single 3 0 (1 : K)) : M77 K) +
      γ • ((Matrix.single 6 1 (1 : K) - Matrix.single 3 0 (1 : K)) : M77 K) +
      β • (Matrix.single 4 0 (1 : K) : M77 K) +
      (-α) • (Matrix.single 2 2 (1 : K) : M77 K) +
      (-(β + γ)) • (Matrix.single 3 2 (1 : K) : M77 K)).rank ≤ 2 := by
  have houter :
      Matrix.vecMulVec (β • e 4 + (-α) • e 2 + (-(β + γ)) • e 3) (e 0 + e 2) +
        Matrix.vecMulVec (α • e 5 + γ • e 6) (e 1) =
      β • (Matrix.single 4 0 (1 : K) : M77 K) +
        β • (Matrix.single 4 2 (1 : K) : M77 K) +
        (-α) • (Matrix.single 2 0 (1 : K) : M77 K) +
        (-α) • (Matrix.single 2 2 (1 : K) : M77 K) +
        (-(β + γ)) • (Matrix.single 3 0 (1 : K) : M77 K) +
        (-(β + γ)) • (Matrix.single 3 2 (1 : K) : M77 K) +
        α • (Matrix.single 5 1 (1 : K) : M77 K) +
        γ • (Matrix.single 6 1 (1 : K) : M77 K) := by
    simp only [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.smul_vecMulVec,
      Matrix.vecMulVec_smul, smul_smul]
    dsimp [e]
    rw [← Matrix.single_eq_single_vecMulVec_single 4 0,
        ← Matrix.single_eq_single_vecMulVec_single 4 2,
        ← Matrix.single_eq_single_vecMulVec_single 2 0,
        ← Matrix.single_eq_single_vecMulVec_single 2 2,
        ← Matrix.single_eq_single_vecMulVec_single 3 0,
        ← Matrix.single_eq_single_vecMulVec_single 3 2,
        ← Matrix.single_eq_single_vecMulVec_single 5 1,
        ← Matrix.single_eq_single_vecMulVec_single 6 1]
    module
  have heq :
      α • ((Matrix.single 5 1 (1 : K) - Matrix.single 2 0 (1 : K)) : M77 K) +
      β • ((Matrix.single 4 2 (1 : K) - Matrix.single 3 0 (1 : K)) : M77 K) +
      γ • ((Matrix.single 6 1 (1 : K) - Matrix.single 3 0 (1 : K)) : M77 K) +
      β • (Matrix.single 4 0 (1 : K) : M77 K) +
      (-α) • (Matrix.single 2 2 (1 : K) : M77 K) +
      (-(β + γ)) • (Matrix.single 3 2 (1 : K) : M77 K) =
      Matrix.vecMulVec (β • e 4 + (-α) • e 2 + (-(β + γ)) • e 3) (e 0 + e 2) +
        Matrix.vecMulVec (α • e 5 + γ • e 6) (e 1) := by
    rw [houter, smul_sub, smul_sub, smul_sub]
    module
  rw [heq]
  apply rank_add_of_le_one
  · exact Matrix.rank_vecMulVec_le _ _
  · exact Matrix.rank_vecMulVec_le _ _



lemma span_pair_eq_sup_span_singletons (v w : Fin 2 → K) :
    Submodule.span K ({v, w} : Set (Fin 2 → K)) = (K ∙ v) ⊔ (K ∙ w) := by
  ext z
  constructor
  · intro hz
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨a, c, h⟩ := hz
    rw [Submodule.mem_sup]
    refine ⟨a • v, ?_, c • w, ?_, h⟩
    · exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
    · exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · intro hz
    rw [Submodule.mem_sup] at hz
    obtain ⟨y, hy, z, hz, h⟩ := hz
    rw [Submodule.mem_span_singleton] at hy hz
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := hz
    rw [Submodule.mem_span_pair]
    exact ⟨a, c, h⟩

lemma span_pair_eq_top_of_notMem {v w : Fin 2 → K}
    (hv : v ≠ 0) (hw : w ∉ K ∙ v) :
    Submodule.span K ({v, w} : Set (Fin 2 → K)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [span_pair_eq_sup_span_singletons, Submodule.finrank_sup_span_singleton hw,
    finrank_span_singleton hv, Module.finrank_fin_fun]

lemma exists_coeffs_of_notMem_span_singleton {v w b : Fin 2 → K}
    (hv : v ≠ 0) (hw : w ∉ K ∙ v) :
    ∃ s t : K, b = s • v + t • w := by
  have htop := span_pair_eq_top_of_notMem hv hw
  have hb : b ∈ Submodule.span K ({v, w} : Set (Fin 2 → K)) := by
    rw [htop]
    exact Submodule.mem_top
  rw [Submodule.mem_span_pair] at hb
  obtain ⟨s, t, h⟩ := hb
  exact ⟨s, t, h.symm⟩

section LineCore

lemma rank_comb_two_le_two {V : Submodule K (M77 K)}
    (P : Fin 7 × Fin 7 → V)
    (hP_rank : ∀ p : Fin 7 × Fin 7, (P p : M77 K).rank ≤ 1)
    (p q : Fin 7 × Fin 7) (a c : K) :
    ((a • P p + c • P q : V) : M77 K).rank ≤ 2 := by
  have hcoe : ((a • P p + c • P q : V) : M77 K) =
      a • (P p : M77 K) + c • (P q : M77 K) := by
    simp only [Submodule.coe_add, Submodule.coe_smul]
  rw [hcoe]
  have hp : (a • (P p : M77 K)).rank ≤ 1 :=
    le_trans (rank_smul_le a (P p : M77 K)) (hP_rank p)
  have hq : (c • (P q : M77 K)).rank ≤ 1 :=
    le_trans (rank_smul_le c (P q : M77 K)) (hP_rank q)
  exact rank_add_of_le_one hp hq

lemma pure_comb_ne_b {V : Submodule K (M77 K)}
    (P : Fin 7 × Fin 7 → V)
    (π : V →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hP_rank : ∀ p : Fin 7 × Fin 7, (P p : M77 K).rank ≤ 1)
    (hfib : ∀ x : V, π x = b → 3 ≤ (x : M77 K).rank)
    {p q : Fin 7 × Fin 7} {a c : K}
    (h : a • π (P p) + c • π (P q) = b) : False := by
  let x : V := a • P p + c • P q
  have hxπ : π x = b := by
    change π (a • P p + c • P q) = b
    rw [map_add, map_smul, map_smul, h]
  have hr : (x : M77 K).rank ≤ 2 := rank_comb_two_le_two P hP_rank p q a c
  have h3 : 3 ≤ (x : M77 K).rank := hfib x hxπ
  have h32 : 3 ≤ 2 := le_trans h3 hr
  norm_num at h32

lemma pure_image_mem_line {V : Submodule K (M77 K)}
    (P : Fin 7 × Fin 7 → V)
    (π : V →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hP_rank : ∀ p : Fin 7 × Fin 7, (P p : M77 K).rank ≤ 1)
    (hfib : ∀ x : V, π x = b → 3 ≤ (x : M77 K).rank)
    {p0 p : Fin 7 × Fin 7}
    (hv0 : π (P p0) ≠ 0) : π (P p) ∈ K ∙ π (P p0) := by
  by_contra hnot
  obtain ⟨s, t, hst⟩ :=
    exists_coeffs_of_notMem_span_singleton (v := π (P p0)) (w := π (P p)) (b := b) hv0 hnot
  exact pure_comb_ne_b P π b hP_rank hfib (p := p0) (q := p) (a := s) (c := t) hst.symm

lemma b_not_mem_line {V : Submodule K (M77 K)}
    (P : Fin 7 × Fin 7 → V)
    (π : V →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hP_rank : ∀ p : Fin 7 × Fin 7, (P p : M77 K).rank ≤ 1)
    (hfib : ∀ x : V, π x = b → 3 ≤ (x : M77 K).rank)
    {p0 : Fin 7 × Fin 7}
    (hv0 : π (P p0) ≠ 0) : b ∉ K ∙ π (P p0) := by
  intro hb
  rw [Submodule.mem_span_singleton] at hb
  obtain ⟨a, ha⟩ := hb
  have h : a • π (P p0) + (0 : K) • π (P p0) = b := by
    simpa only [zero_smul, add_zero] using ha
  exact pure_comb_ne_b P π b hP_rank hfib (p := p0) (q := p0) (a := a) (c := 0) h

end LineCore


lemma pureVec4_rank_le_one (p : Fin 7 × Fin 7) :
    ((pureVec4 (K := K) p : V4 K) : M77 K).rank ≤ 1 := by
  by_cases h : IsExcl4 p.1 p.2
  · rw [pureVec4_coe_of_mem (K := K) p h, Matrix.rank_zero]
    exact Nat.zero_le _
  · rw [pureVec4_coe_of_not_mem (K := K) p h]
    exact rank_single_le_one p.1 p.2 1

lemma pureVec3_rank_le_one (p : Fin 7 × Fin 7) :
    ((pureVec3 (K := K) p : V3 K) : M77 K).rank ≤ 1 := by
  by_cases h : IsExcl3 p.1 p.2
  · rw [pureVec3_coe_of_mem (K := K) p h, Matrix.rank_zero]
    exact Nat.zero_le _
  · rw [pureVec3_coe_of_not_mem (K := K) p h]
    exact rank_single_le_one p.1 p.2 1

lemma affine_nonempty_of_codim_two (V : Submodule K (M77 K))
    (hVdim : Module.finrank K V = 44)
    (S : AffineSubspace K (M77 K)) (hcodim : ZpdPaperAudit.AffCodim V S = 2) :
    (↑S : Set (M77 K)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hSbot : S = ⊥ := (AffineSubspace.coe_eq_bot_iff S).mp h
  have hdir : S.direction = ⊥ := by
    rw [hSbot]
    exact AffineSubspace.direction_bot (k := K) (V := M77 K) (P := M77 K)
  unfold ZpdPaperAudit.AffCodim at hcodim
  rw [hdir, finrank_bot, Nat.sub_zero, hVdim] at hcodim
  norm_num at hcodim

lemma exists_affine_subspace_fibre_codim2
    (V : Submodule K (M77 K)) (hVdim : Module.finrank K V = 44)
    (S : AffineSubspace K (M77 K))
    (hSV : ZpdPaperAudit.AffContained S V)
    (hcodim : ZpdPaperAudit.AffCodim V S = 2)
    (hne : (↑S : Set (M77 K)).Nonempty) :
    ∃ (π : V →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K),
      Function.Surjective π ∧
      ∀ A : M77 K, (∃ hA : A ∈ V, π ⟨A, hA⟩ = b) ↔ A ∈ S := by
  classical
  obtain ⟨p, hpS⟩ := hne
  have hpV : p ∈ V := hSV p hpS
  let Dv : Submodule K V := Submodule.comap V.subtype S.direction
  have hDleV : S.direction ≤ V := by
    intro d hd
    have hmem : d +ᵥ p ∈ S := AffineSubspace.vadd_mem_of_mem_direction hd hpS
    have hsumV : d + p ∈ V := hSV _ hmem
    have hsub : d + p - p = d := by abel
    rw [← hsub]
    exact Submodule.sub_mem V hsumV hpV
  have hDv_eq : Module.finrank K Dv = Module.finrank K S.direction := by
    let e : Dv ≃ₗ[K] S.direction := {
      toFun := fun x => ⟨((x : V) : M77 K), x.2⟩
      invFun := fun y => ⟨⟨((y : S.direction) : M77 K), hDleV y.2⟩, y.2⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro c x; apply Subtype.ext; rfl
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
    exact e.finrank_eq
  have hquot_dim : Module.finrank K (V ⧸ Dv) = 2 := by
    have hrn := Submodule.finrank_quotient_add_finrank (R := K)
      (M := V) (N := Dv)
    rw [hDv_eq, hVdim] at hrn
    have hcod : Module.finrank K S.direction ≤ 44 := by
      rw [← hVdim]
      exact Submodule.finrank_mono hDleV
    have hVeq : (44 : ℕ) = 2 + Module.finrank K S.direction := by
      have hc : (44 : ℕ) - Module.finrank K S.direction = 2 := by
        unfold ZpdPaperAudit.AffCodim at hcodim
        rw [hVdim] at hcodim
        exact hcodim
      exact Nat.eq_add_of_sub_eq hcod hc
    have hsum : Module.finrank K (V ⧸ Dv) + Module.finrank K S.direction =
        2 + Module.finrank K S.direction := by
      rw [hrn, hVeq]
    exact Nat.add_right_cancel hsum
  let eQ : (V ⧸ Dv) ≃ₗ[K] (Fin 2 → K) :=
    LinearEquiv.ofFinrankEq (R := K) (M := V ⧸ Dv) (M' := Fin 2 → K) (by
      rw [hquot_dim, Module.finrank_fin_fun])
  let π : V →ₗ[K] (Fin 2 → K) := eQ.toLinearMap.comp Dv.mkQ
  let b : Fin 2 → K := π ⟨p, hpV⟩
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨q, hq⟩ := eQ.surjective y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective Dv q
    refine ⟨x, ?_⟩
    change eQ (Dv.mkQ x) = y
    rw [hx, hq]
  refine ⟨π, b, hπsurj, ?_⟩
  intro A
  constructor
  · rintro ⟨hAV, hπA⟩
    have hmk_eq : Dv.mkQ ⟨A, hAV⟩ = Dv.mkQ ⟨p, hpV⟩ := by
      apply eQ.injective
      exact hπA
    have hker0 : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) = 0 := by
      rw [map_sub, hmk_eq, sub_self]
    have hdiffDv : (⟨A, hAV⟩ - ⟨p, hpV⟩ : V) ∈ Dv := by
      have hmemker : (⟨A, hAV⟩ - ⟨p, hpV⟩ : V) ∈ LinearMap.ker Dv.mkQ :=
        LinearMap.mem_ker.mpr hker0
      rwa [Submodule.ker_mkQ] at hmemker
    have hdiffS : A - p ∈ S.direction := hdiffDv
    have hmem : (A - p) +ᵥ p ∈ S :=
      AffineSubspace.vadd_mem_of_mem_direction hdiffS hpS
    have hAeq : (A - p) + p = A := by abel
    rw [vadd_eq_add, hAeq] at hmem
    exact hmem
  · intro hAS
    have hAV : A ∈ V := hSV A hAS
    refine ⟨hAV, ?_⟩
    have hdiffS : A -ᵥ p ∈ S.direction := AffineSubspace.vsub_mem_direction hAS hpS
    have hdiffDv : (⟨A, hAV⟩ - ⟨p, hpV⟩ : V) ∈ Dv := by
      change A - p ∈ S.direction
      rwa [vsub_eq_sub] at hdiffS
    have hker0 : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hdiffDv
    have hmk_eq : Dv.mkQ ⟨A, hAV⟩ = Dv.mkQ ⟨p, hpV⟩ := by
      have hsub : Dv.mkQ (⟨A, hAV⟩ - ⟨p, hpV⟩) =
          Dv.mkQ ⟨A, hAV⟩ - Dv.mkQ ⟨p, hpV⟩ := by rw [map_sub]
      rw [hsub] at hker0
      exact sub_eq_zero.mp hker0
    change eQ (Dv.mkQ ⟨A, hAV⟩) = b
    rw [hmk_eq]
    rfl


abbrev Adj (r1 r2 c1 c2 i j : Fin 7) : Prop :=
  i = r1 ∨ i = r2 ∨ j = c1 ∨ j = c2

lemma special_left_case
    {V : Submodule K (M77 K)}
    (P : Fin 7 × Fin 7 → V)
    (π : V →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hP_rank : ∀ p : Fin 7 × Fin 7, (P p : M77 K).rank ≤ 1)
    (hfib : ∀ x : V, π x = b → 3 ≤ (x : M77 K).rank)
    (p0 : Fin 7 × Fin 7)
    (T : V) (r1 r2 c1 c2 : Fin 7)
    (hTcoe : (T : M77 K) = E r2 c2 - E r1 c1)
    (hv0 : π (P p0) ≠ 0)
    (hTout : π T ∉ K ∙ π (P p0))
    (hp0pure : (P p0 : M77 K) = E p0.1 p0.2)
    (hq1pure : ¬ Adj r1 r2 c1 c2 p0.1 p0.2 →
      (P (p0.1, c2) : M77 K) = E p0.1 c2)
    (hq2pure : ¬ Adj r1 r2 c1 c2 p0.1 p0.2 →
      (P (r2, p0.2) : M77 K) = E r2 p0.2) : False := by
  classical
  obtain ⟨s, t, hbt⟩ :=
    exists_coeffs_of_notMem_span_singleton (v := π (P p0)) (w := π T) (b := b) hv0 hTout
  have hbase_pi : t • π T + s • π (P p0) = b := by
    rw [hbt]
    exact add_comm _ _
  have kill : ∀ (N : V), π N = b → (N : M77 K).rank ≤ 2 → False := by
    intro N hNpi hr
    have h3 : 3 ≤ (N : M77 K).rank := hfib N hNpi
    have h32 : 3 ≤ 2 := le_trans h3 hr
    norm_num at h32
  by_cases hadj : Adj r1 r2 c1 c2 p0.1 p0.2
  · let N : V := t • T + s • P p0
    have hNpi : π N = b := by
      change π (t • T + s • P p0) = b
      rw [map_add, map_smul, map_smul]
      exact hbase_pi
    have hNcoe : (N : M77 K) =
        t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
          s • Matrix.single p0.1 p0.2 (1 : K) := by
      change ((t • T + s • P p0 : V) : M77 K) = _
      simp only [Submodule.coe_add, Submodule.coe_smul, hTcoe, hp0pure, E]
    have hr : (N : M77 K).rank ≤ 2 := by
      rw [hNcoe]
      exact rank_special_adj r1 r2 c1 c2 p0.1 p0.2 t s hadj
    exact kill N hNpi hr
  · have hi1 : p0.1 ≠ r1 := fun h => hadj (Or.inl h)
    have hi2 : p0.1 ≠ r2 := fun h => hadj (Or.inr (Or.inl h))
    have hj1 : p0.2 ≠ c1 := fun h => hadj (Or.inr (Or.inr (Or.inl h)))
    have hj2 : p0.2 ≠ c2 := fun h => hadj (Or.inr (Or.inr (Or.inr h)))
    by_cases hex : ∃ iq jq : Fin 7,
        (P (iq, jq) : M77 K) = E iq jq ∧ Adj r1 r2 c1 c2 iq jq ∧ π (P (iq, jq)) ≠ 0
    · obtain ⟨iq, jq, hpureq, hadjq, hneq⟩ := hex
      have hmem := pure_image_mem_line P π b hP_rank hfib (p0 := p0) (p := (iq, jq)) hv0
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hcne : c ≠ 0 := by
        intro hc0
        apply hneq
        rw [← hc, hc0, zero_smul]
      let c' : K := s / c
      let N : V := t • T + c' • P (iq, jq)
      have hc' : c' • π (P (iq, jq)) = s • π (P p0) := by
        rw [← hc, smul_smul]
        have hmul : c' * c = s := by
          change (s / c) * c = s
          exact div_mul_cancel₀ s hcne
        rw [hmul]
      have hNpi : π N = b := by
        change π (t • T + c' • P (iq, jq)) = b
        rw [map_add, map_smul, map_smul, hc']
        exact hbase_pi
      have hNcoe : (N : M77 K) =
          t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
            c' • Matrix.single iq jq (1 : K) := by
        change ((t • T + c' • P (iq, jq) : V) : M77 K) = _
        simp only [Submodule.coe_add, Submodule.coe_smul, hTcoe, hpureq, E]
      have hr : (N : M77 K).rank ≤ 2 := by
        rw [hNcoe]
        exact rank_special_adj r1 r2 c1 c2 iq jq t c' hadjq
      exact kill N hNpi hr
    · have hzeroAdj : ∀ iq jq : Fin 7,
          (P (iq, jq) : M77 K) = E iq jq → Adj r1 r2 c1 c2 iq jq → π (P (iq, jq)) = 0 := by
        intro iq jq hp hq
        by_contra hne
        exact hex ⟨iq, jq, hp, hq, hne⟩
      have hq1zero : π (P (p0.1, c2)) = 0 :=
        hzeroAdj p0.1 c2 (hq1pure hadj) (Or.inr (Or.inr (Or.inr rfl)))
      have hq2zero : π (P (r2, p0.2)) = 0 :=
        hzeroAdj r2 p0.2 (hq2pure hadj) (Or.inr (Or.inl rfl))
      let N : V := t • T + s • P p0 + t • P (p0.1, c2) + s • P (r2, p0.2)
      have hNpi : π N = b := by
        change π (t • T + s • P p0 + t • P (p0.1, c2) + s • P (r2, p0.2)) = b
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          hq1zero, hq2zero]
        simp only [smul_zero, add_zero]
        exact hbase_pi
      have hNcoe : (N : M77 K) =
          t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
            s • Matrix.single p0.1 p0.2 (1 : K) +
            t • Matrix.single p0.1 c2 (1 : K) +
            s • Matrix.single r2 p0.2 (1 : K) := by
        change ((t • T + s • P p0 + t • P (p0.1, c2) + s • P (r2, p0.2) : V) : M77 K) = _
        simp only [Submodule.coe_add, Submodule.coe_smul, hTcoe, hp0pure, hq1pure hadj, hq2pure hadj, E]
      have hr : (N : M77 K).rank ≤ 2 := by
        rw [hNcoe]
        exact rank_rect_left r1 r2 c1 c2 p0.1 p0.2 t s
      exact kill N hNpi hr


lemma pi_decomp4 (π : V4 K →ₗ[K] (Fin 2 → K)) (M : M77 K) (hM : M ∈ V4 K) :
    π ⟨M, hM⟩ =
      (∑ p : Fin 7 × Fin 7, M p.1 p.2 • π (pureVec4 (K := K) p)) +
        M 5 1 • π (B4 (K := K)) + M 6 2 • π (C4 (K := K)) := by
  have hV : (⟨M, hM⟩ : V4 K) =
      (∑ p : Fin 7 × Fin 7, M p.1 p.2 • pureVec4 (K := K) p) +
        M 5 1 • B4 (K := K) + M 6 2 • C4 (K := K) := by
    apply Subtype.ext
    simpa only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum] using
      decomp_V4 (K := K) M hM
  rw [hV]
  simp only [map_add, map_smul, map_sum]

lemma pi_decomp3 (π : V3 K →ₗ[K] (Fin 2 → K)) (M : M77 K) (hM : M ∈ V3 K) :
    π ⟨M, hM⟩ =
      (∑ p : Fin 7 × Fin 7, M p.1 p.2 • π (pureVec3 (K := K) p)) +
        M 5 1 • π (B3 (K := K)) + M 4 2 • π (C3 (K := K)) +
        M 6 1 • π (D3 (K := K)) := by
  have hV : (⟨M, hM⟩ : V3 K) =
      (∑ p : Fin 7 × Fin 7, M p.1 p.2 • pureVec3 (K := K) p) +
        M 5 1 • B3 (K := K) + M 4 2 • C3 (K := K) + M 6 1 • D3 (K := K) := by
    apply Subtype.ext
    simpa only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum] using
      decomp_V3 (K := K) M hM
  rw [hV]
  simp only [map_add, map_smul, map_sum]


lemma V4_case_L0
    (π : V4 K →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hsurj : Function.Surjective π)
    (hfib : ∀ x : V4 K, π x = b → 3 ≤ (x : M77 K).rank)
    (hzero : ∀ p : Fin 7 × Fin 7, π (pureVec4 (K := K) p) = 0) : False := by
  obtain ⟨x, hx⟩ := hsurj b
  have hdec : π x =
      (∑ p : Fin 7 × Fin 7, (x : M77 K) p.1 p.2 • π (pureVec4 (K := K) p)) +
        (x : M77 K) 5 1 • π (B4 (K := K)) +
        (x : M77 K) 6 2 • π (C4 (K := K)) :=
    pi_decomp4 (K := K) π (x : M77 K) x.2
  have hsum0 : (∑ p : Fin 7 × Fin 7,
      (x : M77 K) p.1 p.2 • π (pureVec4 (K := K) p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hzero p, smul_zero]
  rw [hx, hsum0, zero_add] at hdec
  let α : K := (x : M77 K) 5 1
  let β : K := (x : M77 K) 6 2
  have hdec' : b = α • π (B4 (K := K)) + β • π (C4 (K := K)) := hdec
  let N : V4 K := α • B4 + β • C4 + pureVec4 (4, 1) - ((α + β) * α) • pureVec4 (5, 0)
  have hNpi : π N = b := by
    change π (α • B4 + β • C4 + pureVec4 (4, 1) -
      ((α + β) * α) • pureVec4 (5, 0)) = b
    rw [map_sub, map_add, map_add, map_smul, map_smul, map_smul,
      hzero (4, 1), hzero (5, 0)]
    simp only [smul_zero, add_zero, sub_zero]
    exact hdec'.symm
  have h41 : ¬ IsExcl4 (4 : Fin 7) 1 := by unfold IsExcl4; norm_num
  have h50 : ¬ IsExcl4 (5 : Fin 7) 0 := by unfold IsExcl4; norm_num
  have h41coe : (pureVec4 (K := K) ((4 : Fin 7), (1 : Fin 7)) : M77 K) =
      Matrix.single 4 1 (1 : K) := by
    rw [pureVec4_coe_of_not_mem (K := K) _ h41]
    rfl
  have h50coe : (pureVec4 (K := K) ((5 : Fin 7), (0 : Fin 7)) : M77 K) =
      Matrix.single 5 0 (1 : K) := by
    rw [pureVec4_coe_of_not_mem (K := K) _ h50]
    rfl
  have hNcoe : (N : M77 K) =
      α • (Matrix.single 5 1 (1 : K) - Matrix.single 4 0 (1 : K)) +
        β • (Matrix.single 6 2 (1 : K) - Matrix.single 4 0 (1 : K)) +
        Matrix.single 4 1 (1 : K) +
        (-((α + β) * α)) • Matrix.single 5 0 (1 : K) := by
    change ((α • B4 + β • C4 + pureVec4 (4, 1) -
      ((α + β) * α) • pureVec4 (5, 0) : V4 K) : M77 K) = _
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      B4, C4, h41coe, h50coe, E]
    module
  have hr : (N : M77 K).rank ≤ 2 := by
    rw [hNcoe]
    exact rank_l0_K4 α β
  have h3 : 3 ≤ (N : M77 K).rank := hfib N hNpi
  have h32 : 3 ≤ 2 := le_trans h3 hr
  norm_num at h32


lemma not_excl4_col1_of_ne5 {i : Fin 7} (h : i ≠ 5) : ¬ IsExcl4 i 1 := by
  unfold IsExcl4
  intro hh
  rcases hh with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h5, _⟩ | ⟨_, h2⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h h5
  · norm_num at h2

lemma not_excl4_row5_of_ne1 {j : Fin 7} (h : j ≠ 1) : ¬ IsExcl4 5 j := by
  unfold IsExcl4
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj1⟩ | ⟨h0, _⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h hj1
  · norm_num at h0

lemma not_excl4_col2_of_ne6 {i : Fin 7} (h : i ≠ 6) : ¬ IsExcl4 i 2 := by
  unfold IsExcl4
  intro hh
  rcases hh with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h6, _⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h h6

lemma not_excl4_row6_of_ne2 {j : Fin 7} (h : j ≠ 2) : ¬ IsExcl4 6 j := by
  unfold IsExcl4
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj2⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h hj2

lemma V4_case_nonzero
    (π : V4 K →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hsurj : Function.Surjective π)
    (hfib : ∀ x : V4 K, π x = b → 3 ≤ (x : M77 K).rank)
    (p0 : Fin 7 × Fin 7)
    (hv0 : π (pureVec4 (K := K) p0) ≠ 0) : False := by
  classical
  have hP_rank : ∀ p : Fin 7 × Fin 7, ((pureVec4 (K := K) p : V4 K) : M77 K).rank ≤ 1 :=
    pureVec4_rank_le_one (K := K)
  let line : Submodule K (Fin 2 → K) := K ∙ π (pureVec4 (K := K) p0)
  have hpure_line : ∀ p : Fin 7 × Fin 7,
      π (pureVec4 (K := K) p) ∈ line := by
    intro p
    exact pure_image_mem_line (P := pureVec4 (K := K)) π b hP_rank hfib (p0 := p0) (p := p) hv0
  have hb_not : b ∉ line :=
    b_not_mem_line (P := pureVec4 (K := K)) π b hP_rank hfib (p0 := p0) hv0
  have hspec_not_all : ¬ (π (B4 (K := K)) ∈ line ∧ π (C4 (K := K)) ∈ line) := by
    rintro ⟨hB, hC⟩
    obtain ⟨x, hx⟩ := hsurj b
    have hdec : π x =
        (∑ p : Fin 7 × Fin 7, (x : M77 K) p.1 p.2 • π (pureVec4 (K := K) p)) +
          (x : M77 K) 5 1 • π (B4 (K := K)) +
          (x : M77 K) 6 2 • π (C4 (K := K)) :=
      pi_decomp4 (K := K) π (x : M77 K) x.2
    have hsum_mem : (∑ p : Fin 7 × Fin 7,
        (x : M77 K) p.1 p.2 • π (pureVec4 (K := K) p)) ∈ line := by
      apply Submodule.sum_mem
      intro p hp
      exact Submodule.smul_mem line _ (hpure_line p)
    have hBmem : (x : M77 K) 5 1 • π (B4 (K := K)) ∈ line :=
      Submodule.smul_mem line _ hB
    have hCmem : (x : M77 K) 6 2 • π (C4 (K := K)) ∈ line :=
      Submodule.smul_mem line _ hC
    have hpi_mem : π x ∈ line := by
      rw [hdec]
      exact Submodule.add_mem line (Submodule.add_mem line hsum_mem hBmem) hCmem
    exact hb_not (by rw [← hx]; exact hpi_mem)
  have hp0not : ¬ IsExcl4 p0.1 p0.2 := by
    by_contra h
    have hsub : pureVec4 (K := K) p0 = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_zero] using pureVec4_coe_of_mem (K := K) p0 h
    rw [hsub, map_zero] at hv0
    exact hv0 rfl
  have hp0pure : (pureVec4 (K := K) p0 : M77 K) = E p0.1 p0.2 :=
    pureVec4_coe_of_not_mem (K := K) p0 hp0not
  have hdisj : π (B4 (K := K)) ∉ line ∨ π (C4 (K := K)) ∉ line := by
    by_cases hB : π (B4 (K := K)) ∈ line
    · exact Or.inr (fun hC => hspec_not_all ⟨hB, hC⟩)
    · exact Or.inl hB
  rcases hdisj with hBout | hCout
  · apply special_left_case (V := V4 K) (P := pureVec4 (K := K))
      (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
      (p0 := p0) (T := B4 (K := K)) (r1 := 4) (r2 := 5) (c1 := 0) (c2 := 1)
      (hTcoe := rfl) (hv0 := hv0) (hTout := hBout) (hp0pure := hp0pure)
      (hq1pure := ?_) (hq2pure := ?_)
    · intro hfar
      have hi5 : p0.1 ≠ 5 := fun h => hfar (Or.inr (Or.inl h))
      exact pureVec4_coe_of_not_mem (K := K) ((p0.1, (1 : Fin 7))) (not_excl4_col1_of_ne5 hi5)
    · intro hfar
      have hj1 : p0.2 ≠ 1 := fun h => hfar (Or.inr (Or.inr (Or.inr h)))
      exact pureVec4_coe_of_not_mem (K := K) (((5 : Fin 7), p0.2)) (not_excl4_row5_of_ne1 hj1)
  · apply special_left_case (V := V4 K) (P := pureVec4 (K := K))
      (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
      (p0 := p0) (T := C4 (K := K)) (r1 := 4) (r2 := 6) (c1 := 0) (c2 := 2)
      (hTcoe := rfl) (hv0 := hv0) (hTout := hCout) (hp0pure := hp0pure)
      (hq1pure := ?_) (hq2pure := ?_)
    · intro hfar
      have hi6 : p0.1 ≠ 6 := fun h => hfar (Or.inr (Or.inl h))
      exact pureVec4_coe_of_not_mem (K := K) ((p0.1, (2 : Fin 7))) (not_excl4_col2_of_ne6 hi6)
    · intro hfar
      have hj2 : p0.2 ≠ 2 := fun h => hfar (Or.inr (Or.inr (Or.inr h)))
      exact pureVec4_coe_of_not_mem (K := K) (((6 : Fin 7), p0.2)) (not_excl4_row6_of_ne2 hj2)

lemma noCodim2_V4 :
    ZpdPaperAudit.NoCodim2Avoiding (K := K) (ZpdPaperAudit.paperVK4 (K := K)) := by
  intro S hSV hcodim hAvoids
  have hVdim : Module.finrank K (V4 K) = 44 := ZpdPaperAudit.finrank_paperVK4
  have hne := affine_nonempty_of_codim_two (V4 K) hVdim S hcodim
  obtain ⟨π, b, hsurj, hmem⟩ :=
    exists_affine_subspace_fibre_codim2 (V4 K) hVdim S hSV hcodim hne
  have hfib : ∀ x : V4 K, π x = b → 3 ≤ (x : M77 K).rank := by
    intro x hx
    have hxS : (x : M77 K) ∈ S := (hmem (x : M77 K)).mp ⟨x.2, hx⟩
    exact hAvoids (x : M77 K) hxS
  by_cases hzero : ∃ p : Fin 7 × Fin 7, π (pureVec4 (K := K) p) ≠ 0
  · obtain ⟨p0, hp0⟩ := hzero
    exact V4_case_nonzero π b hsurj hfib p0 hp0
  · have hz : ∀ p : Fin 7 × Fin 7, π (pureVec4 (K := K) p) = 0 := by
      intro p
      by_contra hp
      exact hzero ⟨p, hp⟩
    exact V4_case_L0 π b hsurj hfib hz


lemma special_guard_case
    {V : Submodule K (M77 K)}
    (P : Fin 7 × Fin 7 → V)
    (π : V →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hP_rank : ∀ p : Fin 7 × Fin 7, (P p : M77 K).rank ≤ 1)
    (hfib : ∀ x : V, π x = b → 3 ≤ (x : M77 K).rank)
    (p0 : Fin 7 × Fin 7)
    (T : V) (r1 r2 c1 c2 : Fin 7)
    (hTcoe : (T : M77 K) = E r2 c2 - E r1 c1)
    (hv0 : π (P p0) ≠ 0)
    (hTout : π T ∉ K ∙ π (P p0))
    (hp0pure : (P p0 : M77 K) = E p0.1 p0.2)
    (q1 q2 : Fin 7 × Fin 7)
    (a1 a2 : K → K → K)
    (hq1adj : Adj r1 r2 c1 c2 q1.1 q1.2)
    (hq2adj : Adj r1 r2 c1 c2 q2.1 q2.2)
    (hq1pure : ¬ Adj r1 r2 c1 c2 p0.1 p0.2 →
      (P q1 : M77 K) = E q1.1 q1.2)
    (hq2pure : ¬ Adj r1 r2 c1 c2 p0.1 p0.2 →
      (P q2 : M77 K) = E q2.1 q2.2)
    (hrank : ∀ s t : K,
      (t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
        s • Matrix.single p0.1 p0.2 (1 : K) +
        a1 s t • Matrix.single q1.1 q1.2 (1 : K) +
        a2 s t • Matrix.single q2.1 q2.2 (1 : K)).rank ≤ 2) : False := by
  classical
  obtain ⟨s, t, hbt⟩ :=
    exists_coeffs_of_notMem_span_singleton (v := π (P p0)) (w := π T) (b := b) hv0 hTout
  have hbase_pi : t • π T + s • π (P p0) = b := by
    rw [hbt]
    exact add_comm _ _
  have kill : ∀ (N : V), π N = b → (N : M77 K).rank ≤ 2 → False := by
    intro N hNpi hr
    have h3 : 3 ≤ (N : M77 K).rank := hfib N hNpi
    have h32 : 3 ≤ 2 := le_trans h3 hr
    norm_num at h32
  by_cases hadj : Adj r1 r2 c1 c2 p0.1 p0.2
  · let N : V := t • T + s • P p0
    have hNpi : π N = b := by
      change π (t • T + s • P p0) = b
      rw [map_add, map_smul, map_smul]
      exact hbase_pi
    have hNcoe : (N : M77 K) =
        t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
          s • Matrix.single p0.1 p0.2 (1 : K) := by
      change ((t • T + s • P p0 : V) : M77 K) = _
      simp only [Submodule.coe_add, Submodule.coe_smul, hTcoe, hp0pure, E]
    have hr : (N : M77 K).rank ≤ 2 := by
      rw [hNcoe]
      exact rank_special_adj r1 r2 c1 c2 p0.1 p0.2 t s hadj
    exact kill N hNpi hr
  · have hi1 : p0.1 ≠ r1 := fun h => hadj (Or.inl h)
    have hi2 : p0.1 ≠ r2 := fun h => hadj (Or.inr (Or.inl h))
    have hj1 : p0.2 ≠ c1 := fun h => hadj (Or.inr (Or.inr (Or.inl h)))
    have hj2 : p0.2 ≠ c2 := fun h => hadj (Or.inr (Or.inr (Or.inr h)))
    by_cases hex : ∃ iq jq : Fin 7,
        (P (iq, jq) : M77 K) = E iq jq ∧ Adj r1 r2 c1 c2 iq jq ∧ π (P (iq, jq)) ≠ 0
    · obtain ⟨iq, jq, hpureq, hadjq, hneq⟩ := hex
      have hmem := pure_image_mem_line P π b hP_rank hfib (p0 := p0) (p := (iq, jq)) hv0
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hcne : c ≠ 0 := by
        intro hc0
        apply hneq
        rw [← hc, hc0, zero_smul]
      let c' : K := s / c
      let N : V := t • T + c' • P (iq, jq)
      have hc' : c' • π (P (iq, jq)) = s • π (P p0) := by
        rw [← hc, smul_smul]
        have hmul : c' * c = s := by
          change (s / c) * c = s
          exact div_mul_cancel₀ s hcne
        rw [hmul]
      have hNpi : π N = b := by
        change π (t • T + c' • P (iq, jq)) = b
        rw [map_add, map_smul, map_smul, hc']
        exact hbase_pi
      have hNcoe : (N : M77 K) =
          t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
            c' • Matrix.single iq jq (1 : K) := by
        change ((t • T + c' • P (iq, jq) : V) : M77 K) = _
        simp only [Submodule.coe_add, Submodule.coe_smul, hTcoe, hpureq, E]
      have hr : (N : M77 K).rank ≤ 2 := by
        rw [hNcoe]
        exact rank_special_adj r1 r2 c1 c2 iq jq t c' hadjq
      exact kill N hNpi hr
    · have hzeroAdj : ∀ iq jq : Fin 7,
          (P (iq, jq) : M77 K) = E iq jq → Adj r1 r2 c1 c2 iq jq → π (P (iq, jq)) = 0 := by
        intro iq jq hp hq
        by_contra hne
        exact hex ⟨iq, jq, hp, hq, hne⟩
      have hq1zero : π (P q1) = 0 := hzeroAdj q1.1 q1.2 (hq1pure hadj) hq1adj
      have hq2zero : π (P q2) = 0 := hzeroAdj q2.1 q2.2 (hq2pure hadj) hq2adj
      let N : V := t • T + s • P p0 + a1 s t • P q1 + a2 s t • P q2
      have hNpi : π N = b := by
        change π (t • T + s • P p0 + a1 s t • P q1 + a2 s t • P q2) = b
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          hq1zero, hq2zero]
        simp only [smul_zero, add_zero]
        exact hbase_pi
      have hNcoe : (N : M77 K) =
          t • (Matrix.single r2 c2 (1 : K) - Matrix.single r1 c1 (1 : K)) +
            s • Matrix.single p0.1 p0.2 (1 : K) +
            a1 s t • Matrix.single q1.1 q1.2 (1 : K) +
            a2 s t • Matrix.single q2.1 q2.2 (1 : K) := by
        change ((t • T + s • P p0 + a1 s t • P q1 + a2 s t • P q2 : V) : M77 K) = _
        simp only [Submodule.coe_add, Submodule.coe_smul, hTcoe, hp0pure,
          hq1pure hadj, hq2pure hadj, E]
      have hr : (N : M77 K).rank ≤ 2 := by
        rw [hNcoe]
        exact hrank s t
      exact kill N hNpi hr

lemma not_excl3_row2_of_ne0 {j : Fin 7} (h : j ≠ 0) : ¬ IsExcl3 (2 : Fin 7) j := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj0⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h hj0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0

lemma not_excl3_row3_of_ne0 {j : Fin 7} (h : j ≠ 0) : ¬ IsExcl3 (3 : Fin 7) j := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj0⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h hj0
  · norm_num at h0
  · norm_num at h0

lemma not_excl3_row5_of_ne1 {j : Fin 7} (h : j ≠ 1) : ¬ IsExcl3 (5 : Fin 7) j := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h hj1
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0

lemma not_excl3_row6_of_ne1 {j : Fin 7} (h : j ≠ 1) : ¬ IsExcl3 (6 : Fin 7) j := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj1⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h hj1

lemma not_excl3_col1_of_not5_not6 {i : Fin 7} (h5 : i ≠ 5) (h6 : i ≠ 6) :
    ¬ IsExcl3 i 1 := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h5', _⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h6', _⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h5 h5'
  · norm_num at h0
  · norm_num at h0
  · exact h6 h6'

lemma not_excl3_col2_of_ne4 {i : Fin 7} (h : i ≠ 4) : ¬ IsExcl3 i 2 := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨h4, _⟩ | ⟨_, h0⟩
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h h4
  · norm_num at h0

lemma not_excl3_row4_of_ne2_ne3 {j : Fin 7} (h2 : j ≠ 2) (h3 : j ≠ 3) :
    ¬ IsExcl3 (4 : Fin 7) j := by
  unfold IsExcl3
  intro hh
  rcases hh with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hj2⟩ | ⟨h0, _⟩
  · norm_num at h0
  · norm_num at h0
  · exact h3 hj3
  · norm_num at h0
  · norm_num at h0
  · norm_num at h0
  · exact h2 hj2
  · norm_num at h0

lemma V3_case_L0
    (π : V3 K →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hsurj : Function.Surjective π)
    (hfib : ∀ x : V3 K, π x = b → 3 ≤ (x : M77 K).rank)
    (hzero : ∀ p : Fin 7 × Fin 7, π (pureVec3 (K := K) p) = 0) : False := by
  obtain ⟨x, hx⟩ := hsurj b
  have hdec : π x =
      (∑ p : Fin 7 × Fin 7, (x : M77 K) p.1 p.2 • π (pureVec3 (K := K) p)) +
        (x : M77 K) 5 1 • π (B3 (K := K)) +
        (x : M77 K) 4 2 • π (C3 (K := K)) +
        (x : M77 K) 6 1 • π (D3 (K := K)) :=
    pi_decomp3 (K := K) π (x : M77 K) x.2
  have hsum0 : (∑ p : Fin 7 × Fin 7,
      (x : M77 K) p.1 p.2 • π (pureVec3 (K := K) p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hzero p, smul_zero]
  rw [hx, hsum0, zero_add] at hdec
  let α : K := (x : M77 K) 5 1
  let β : K := (x : M77 K) 4 2
  let γ : K := (x : M77 K) 6 1
  have hdec' : b = α • π (B3 (K := K)) + β • π (C3 (K := K)) +
      γ • π (D3 (K := K)) := hdec
  let N : V3 K := α • B3 + β • C3 + γ • D3 + β • pureVec3 (4, 0) -
    α • pureVec3 (2, 2) - (β + γ) • pureVec3 (3, 2)
  have hNpi : π N = b := by
    change π (α • B3 + β • C3 + γ • D3 + β • pureVec3 (4, 0) -
      α • pureVec3 (2, 2) - (β + γ) • pureVec3 (3, 2)) = b
    rw [map_sub, map_sub, map_add, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, map_smul, map_smul,
      hzero (4, 0), hzero (2, 2), hzero (3, 2)]
    simp only [smul_zero, add_zero, sub_zero]
    exact hdec'.symm
  have h40 : ¬ IsExcl3 (4 : Fin 7) 0 := by unfold IsExcl3; norm_num
  have h22 : ¬ IsExcl3 (2 : Fin 7) 2 := by unfold IsExcl3; norm_num
  have h32 : ¬ IsExcl3 (3 : Fin 7) 2 := by unfold IsExcl3; norm_num
  have h40coe : (pureVec3 (K := K) ((4 : Fin 7), (0 : Fin 7)) : M77 K) =
      Matrix.single 4 0 (1 : K) := by
    rw [pureVec3_coe_of_not_mem (K := K) _ h40]
    rfl
  have h22coe : (pureVec3 (K := K) ((2 : Fin 7), (2 : Fin 7)) : M77 K) =
      Matrix.single 2 2 (1 : K) := by
    rw [pureVec3_coe_of_not_mem (K := K) _ h22]
    rfl
  have h32coe : (pureVec3 (K := K) ((3 : Fin 7), (2 : Fin 7)) : M77 K) =
      Matrix.single 3 2 (1 : K) := by
    rw [pureVec3_coe_of_not_mem (K := K) _ h32]
    rfl
  have hNcoe : (N : M77 K) =
      α • (Matrix.single 5 1 (1 : K) - Matrix.single 2 0 (1 : K)) +
        β • (Matrix.single 4 2 (1 : K) - Matrix.single 3 0 (1 : K)) +
        γ • (Matrix.single 6 1 (1 : K) - Matrix.single 3 0 (1 : K)) +
        β • Matrix.single 4 0 (1 : K) +
        (-α) • Matrix.single 2 2 (1 : K) +
        (-(β + γ)) • Matrix.single 3 2 (1 : K) := by
    change ((α • B3 + β • C3 + γ • D3 + β • pureVec3 (4, 0) -
      α • pureVec3 (2, 2) - (β + γ) • pureVec3 (3, 2) : V3 K) : M77 K) = _
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      B3, C3, D3, h40coe, h22coe, h32coe, E]
    module
  have hr : (N : M77 K).rank ≤ 2 := by
    rw [hNcoe]
    exact rank_l0_K3 α β γ
  have h3 : 3 ≤ (N : M77 K).rank := hfib N hNpi
  have h32' : 3 ≤ 2 := le_trans h3 hr
  norm_num at h32'

end Upper41

namespace Upper41

variable {K : Type*} [Field K]

lemma V3_case_nonzero
    (π : V3 K →ₗ[K] (Fin 2 → K)) (b : Fin 2 → K)
    (hsurj : Function.Surjective π)
    (hfib : ∀ x : V3 K, π x = b → 3 ≤ (x : M77 K).rank)
    (p0 : Fin 7 × Fin 7)
    (hv0 : π (pureVec3 (K := K) p0) ≠ 0) : False := by
  classical
  rcases p0 with ⟨i0, j0⟩
  have hP_rank : ∀ p : Fin 7 × Fin 7, ((pureVec3 (K := K) p : V3 K) : M77 K).rank ≤ 1 :=
    pureVec3_rank_le_one (K := K)
  let line : Submodule K (Fin 2 → K) := K ∙ π (pureVec3 (K := K) (i0, j0))
  have hpure_line : ∀ p : Fin 7 × Fin 7,
      π (pureVec3 (K := K) p) ∈ line := by
    intro p
    exact pure_image_mem_line (P := pureVec3 (K := K)) π b hP_rank hfib
      (p0 := (i0, j0)) (p := p) hv0
  have hb_not : b ∉ line :=
    b_not_mem_line (P := pureVec3 (K := K)) π b hP_rank hfib (p0 := (i0, j0)) hv0
  have hspec_not_all : ¬ (π (B3 (K := K)) ∈ line ∧ π (C3 (K := K)) ∈ line ∧
      π (D3 (K := K)) ∈ line) := by
    rintro ⟨hB, hC, hD⟩
    obtain ⟨x, hx⟩ := hsurj b
    have hdec : π x =
        (∑ p : Fin 7 × Fin 7, (x : M77 K) p.1 p.2 • π (pureVec3 (K := K) p)) +
          (x : M77 K) 5 1 • π (B3 (K := K)) +
          (x : M77 K) 4 2 • π (C3 (K := K)) +
          (x : M77 K) 6 1 • π (D3 (K := K)) :=
      pi_decomp3 (K := K) π (x : M77 K) x.2
    have hsum_mem : (∑ p : Fin 7 × Fin 7,
        (x : M77 K) p.1 p.2 • π (pureVec3 (K := K) p)) ∈ line := by
      apply Submodule.sum_mem
      intro p hp
      exact Submodule.smul_mem line _ (hpure_line p)
    have hBmem : (x : M77 K) 5 1 • π (B3 (K := K)) ∈ line :=
      Submodule.smul_mem line _ hB
    have hCmem : (x : M77 K) 4 2 • π (C3 (K := K)) ∈ line :=
      Submodule.smul_mem line _ hC
    have hDmem : (x : M77 K) 6 1 • π (D3 (K := K)) ∈ line :=
      Submodule.smul_mem line _ hD
    have hpi_mem : π x ∈ line := by
      rw [hdec]
      exact Submodule.add_mem line
        (Submodule.add_mem line (Submodule.add_mem line hsum_mem hBmem) hCmem) hDmem
    exact hb_not (by rw [← hx]; exact hpi_mem)
  have hp0not : ¬ IsExcl3 i0 j0 := by
    by_contra h
    have hsub : pureVec3 (K := K) (i0, j0) = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_zero] using pureVec3_coe_of_mem (K := K) (i0, j0) h
    rw [hsub, map_zero] at hv0
    exact hv0 rfl
  have hp0pure : (pureVec3 (K := K) (i0, j0) : M77 K) = E i0 j0 :=
    pureVec3_coe_of_not_mem (K := K) (i0, j0) hp0not
  by_cases hBmem : π (B3 (K := K)) ∈ line
  · by_cases hCmem : π (C3 (K := K)) ∈ line
    · have hDout : π (D3 (K := K)) ∉ line :=
        fun hDmem => hspec_not_all ⟨hBmem, hCmem, hDmem⟩
      by_cases hi5 : i0 = 5
      · apply special_guard_case (V := V3 K) (P := pureVec3 (K := K))
          (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
          (p0 := (i0, j0)) (T := D3 (K := K)) (r1 := 3) (r2 := 6) (c1 := 0) (c2 := 1)
          (hTcoe := rfl) (hv0 := hv0) (hTout := hDout) (hp0pure := hp0pure)
          (q1 := (i0, 0)) (q2 := (3, j0))
          (a1 := fun _ t => -t) (a2 := fun s _ => s)
          (hq1adj := Or.inr (Or.inr (Or.inl rfl)))
          (hq2adj := Or.inl rfl)
          (hq1pure := ?_) (hq2pure := ?_) (hrank := ?_)
        · intro _
          have h50 : ¬ IsExcl3 i0 0 := by
            rw [hi5]; unfold IsExcl3; norm_num
          exact pureVec3_coe_of_not_mem (K := K) (i0, 0) h50
        · intro hfar
          have hj0 : j0 ≠ 0 := fun h => hfar (Or.inr (Or.inr (Or.inl h)))
          exact pureVec3_coe_of_not_mem (K := K) (3, j0) (not_excl3_row3_of_ne0 hj0)
        · intro s t
          exact rank_rect_right 3 6 0 1 i0 j0 t s
      · apply special_left_case (V := V3 K) (P := pureVec3 (K := K))
          (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
          (p0 := (i0, j0)) (T := D3 (K := K)) (r1 := 3) (r2 := 6) (c1 := 0) (c2 := 1)
          (hTcoe := rfl) (hv0 := hv0) (hTout := hDout) (hp0pure := hp0pure)
          (hq1pure := ?_) (hq2pure := ?_)
        · intro hfar
          have hi6 : i0 ≠ 6 := fun h => hfar (Or.inr (Or.inl h))
          exact pureVec3_coe_of_not_mem (K := K) (i0, 1)
            (not_excl3_col1_of_not5_not6 hi5 hi6)
        · intro hfar
          have hj1 : j0 ≠ 1 := fun h => hfar (Or.inr (Or.inr (Or.inr h)))
          exact pureVec3_coe_of_not_mem (K := K) (6, j0) (not_excl3_row6_of_ne1 hj1)
    · have hCout : π (C3 (K := K)) ∉ line := hCmem
      by_cases hadj : Adj 3 4 0 2 i0 j0
      · apply special_left_case (V := V3 K) (P := pureVec3 (K := K))
          (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
          (p0 := (i0, j0)) (T := C3 (K := K)) (r1 := 3) (r2 := 4) (c1 := 0) (c2 := 2)
          (hTcoe := rfl) (hv0 := hv0) (hTout := hCout) (hp0pure := hp0pure)
          (hq1pure := fun hfar => False.elim (hfar hadj))
          (hq2pure := fun hfar => False.elim (hfar hadj))
      · have hfar := hadj
        by_cases hj3 : j0 = 3
        · by_cases hi56 : i0 = 5 ∨ i0 = 6
          · apply special_guard_case (V := V3 K) (P := pureVec3 (K := K))
              (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
              (p0 := (i0, j0)) (T := C3 (K := K)) (r1 := 3) (r2 := 4) (c1 := 0) (c2 := 2)
              (hTcoe := rfl) (hv0 := hv0) (hTout := hCout) (hp0pure := hp0pure)
              (q1 := (i0, 0)) (q2 := (3, j0))
              (a1 := fun _ t => -t) (a2 := fun s _ => s)
              (hq1adj := Or.inr (Or.inr (Or.inl rfl)))
              (hq2adj := Or.inl rfl)
              (hq1pure := ?_) (hq2pure := ?_) (hrank := ?_)
            · intro _
              have hi0123 : ¬ IsExcl3 i0 0 := by
                rcases hi56 with h5 | h6
                · rw [h5]; unfold IsExcl3; norm_num
                · rw [h6]; unfold IsExcl3; norm_num
              exact pureVec3_coe_of_not_mem (K := K) (i0, 0) hi0123
            · intro hfar'
              have hj0 : j0 ≠ 0 := fun h => hfar' (Or.inr (Or.inr (Or.inl h)))
              exact pureVec3_coe_of_not_mem (K := K) (3, j0) (not_excl3_row3_of_ne0 hj0)
            · intro s t
              exact rank_rect_right 3 4 0 2 i0 j0 t s
          · apply special_guard_case (V := V3 K) (P := pureVec3 (K := K))
              (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
              (p0 := (i0, j0)) (T := C3 (K := K)) (r1 := 3) (r2 := 4) (c1 := 0) (c2 := 2)
              (hTcoe := rfl) (hv0 := hv0) (hTout := hCout) (hp0pure := hp0pure)
              (q1 := (3, 2)) (q2 := (4, 0))
              (a1 := fun _ _ => 1) (a2 := fun _ t => -(t * t))
              (hq1adj := Or.inl rfl)
              (hq2adj := Or.inr (Or.inl rfl))
              (hq1pure := ?_) (hq2pure := ?_) (hrank := ?_)
            · intro _
              have h32p : ¬ IsExcl3 (3 : Fin 7) 2 := by unfold IsExcl3; norm_num
              exact pureVec3_coe_of_not_mem (K := K) (3, 2) h32p
            · intro _
              have h40p : ¬ IsExcl3 (4 : Fin 7) 0 := by unfold IsExcl3; norm_num
              exact pureVec3_coe_of_not_mem (K := K) (4, 0) h40p
            · intro s t
              rw [hj3]
              simp only [one_smul]
              exact rank_c3_special t i0 s
        · apply special_left_case (V := V3 K) (P := pureVec3 (K := K))
            (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
            (p0 := (i0, j0)) (T := C3 (K := K)) (r1 := 3) (r2 := 4) (c1 := 0) (c2 := 2)
            (hTcoe := rfl) (hv0 := hv0) (hTout := hCout) (hp0pure := hp0pure)
            (hq1pure := ?_) (hq2pure := ?_)
          · intro hfar'
            have hi4 : i0 ≠ 4 := fun h => hfar' (Or.inr (Or.inl h))
            exact pureVec3_coe_of_not_mem (K := K) (i0, 2) (not_excl3_col2_of_ne4 hi4)
          · intro hfar'
            have hj2 : j0 ≠ 2 := fun h => hfar' (Or.inr (Or.inr (Or.inr h)))
            exact pureVec3_coe_of_not_mem (K := K) (4, j0)
              (not_excl3_row4_of_ne2_ne3 hj2 hj3)
  · have hBout : π (B3 (K := K)) ∉ line := hBmem
    by_cases hi6 : i0 = 6
    · apply special_guard_case (V := V3 K) (P := pureVec3 (K := K))
        (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
        (p0 := (i0, j0)) (T := B3 (K := K)) (r1 := 2) (r2 := 5) (c1 := 0) (c2 := 1)
        (hTcoe := rfl) (hv0 := hv0) (hTout := hBout) (hp0pure := hp0pure)
        (q1 := (i0, 0)) (q2 := (2, j0))
        (a1 := fun _ t => -t) (a2 := fun s _ => s)
        (hq1adj := Or.inr (Or.inr (Or.inl rfl)))
        (hq2adj := Or.inl rfl)
        (hq1pure := ?_) (hq2pure := ?_) (hrank := ?_)
      · intro _
        have h60 : ¬ IsExcl3 i0 0 := by
          rw [hi6]; unfold IsExcl3; norm_num
        exact pureVec3_coe_of_not_mem (K := K) (i0, 0) h60
      · intro hfar
        have hj0 : j0 ≠ 0 := fun h => hfar (Or.inr (Or.inr (Or.inl h)))
        exact pureVec3_coe_of_not_mem (K := K) (2, j0) (not_excl3_row2_of_ne0 hj0)
      · intro s t
        exact rank_rect_right 2 5 0 1 i0 j0 t s
    · apply special_left_case (V := V3 K) (P := pureVec3 (K := K))
        (π := π) (b := b) (hP_rank := hP_rank) (hfib := hfib)
        (p0 := (i0, j0)) (T := B3 (K := K)) (r1 := 2) (r2 := 5) (c1 := 0) (c2 := 1)
        (hTcoe := rfl) (hv0 := hv0) (hTout := hBout) (hp0pure := hp0pure)
        (hq1pure := ?_) (hq2pure := ?_)
      · intro hfar
        have hi5 : i0 ≠ 5 := fun h => hfar (Or.inr (Or.inl h))
        exact pureVec3_coe_of_not_mem (K := K) (i0, 1)
          (not_excl3_col1_of_not5_not6 hi5 hi6)
      · intro hfar
        have hj1 : j0 ≠ 1 := fun h => hfar (Or.inr (Or.inr (Or.inr h)))
        exact pureVec3_coe_of_not_mem (K := K) (5, j0) (not_excl3_row5_of_ne1 hj1)

lemma noCodim2_V3 :
    ZpdPaperAudit.NoCodim2Avoiding (K := K) (ZpdPaperAudit.paperVK3 (K := K)) := by
  intro S hSV hcodim hAvoids
  have hVdim : Module.finrank K (V3 K) = 44 := ZpdPaperAudit.finrank_paperVK3
  have hne := affine_nonempty_of_codim_two (V3 K) hVdim S hcodim
  obtain ⟨π, b, hsurj, hmem⟩ :=
    exists_affine_subspace_fibre_codim2 (V3 K) hVdim S hSV hcodim hne
  have hfib : ∀ x : V3 K, π x = b → 3 ≤ (x : M77 K).rank := by
    intro x hx
    have hxS : (x : M77 K) ∈ S := (hmem (x : M77 K)).mp ⟨x.2, hx⟩
    exact hAvoids (x : M77 K) hxS
  by_cases hzero : ∃ p : Fin 7 × Fin 7, π (pureVec3 (K := K) p) ≠ 0
  · obtain ⟨p0, hp0⟩ := hzero
    exact V3_case_nonzero π b hsurj hfib p0 hp0
  · have hz : ∀ p : Fin 7 × Fin 7, π (pureVec3 (K := K) p) = 0 := by
      intro p
      by_contra hp
      exact hzero ⟨p, hp⟩
    exact V3_case_L0 π b hsurj hfib hz

end Upper41

namespace Upper41

variable {K : Type*} [Field K]

theorem Statement_lem_upper_41_proved :
    ZpdPaperAudit.Statement_lem_upper_41 (K := K) :=
  ⟨noCodim2_V3 (K := K), noCodim2_V4 (K := K)⟩

end Upper41
