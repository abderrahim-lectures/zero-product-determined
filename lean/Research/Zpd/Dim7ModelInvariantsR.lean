import Research.Zpd.Dim7ModelBase

/-!
# Invariants of the non-nilpotent seven-dimensional models

This module records the linear-algebra invariants used to separate the eight
non-nilpotent decomposition-class models of `zpd-affine-rank-dim7`: invariance
of `AnnA`, `A^3`, and the predicate `HasTwoOrthIdempotents` under `IsIso`, plus
the coordinate multiplications of `R3d` that distinguish the models.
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

lemma map_inf_linearEquiv {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (S T : Submodule K V) :
    (S.map e.toLinearMap) ⊓ (T.map e.toLinearMap) =
      (S ⊓ T).map e.toLinearMap := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    have hba' : b = a := e.injective hba
    rw [hba'] at hb
    exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩

lemma AnnA_map {A B : Alg7 K} (e : V7 K ≃ₗ[K] V7 K)
    (he : ∀ x y : V7 K, e (A.mul x y) = B.mul (e x) (e y)) :
    AnnA B = (AnnA A).map e.toLinearMap := by
  change AnnL B ⊓ AnnR B = (AnnL A ⊓ AnnR A).map e.toLinearMap
  rw [AnnL_map e he, AnnR_map e he, map_inf_linearEquiv e (AnnL A) (AnnR A)]

lemma finrank_AnnA_eq_of_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (AnnA A) = Module.finrank K (AnnA B) := by
  rcases h with ⟨e, he⟩
  rw [AnnA_map e he, LinearEquiv.finrank_map_eq e (AnnA A)]

lemma finrank_A3_eq_of_iso {A B : Alg7 K} (h : IsIso A B) :
    Module.finrank K (A3 A) = Module.finrank K (A3 B) := by
  rcases h with ⟨e, he⟩
  have hmap : A3 B = (A3 A).map e.toLinearMap := by
    change apow B 2 = (apow A 2).map e.toLinearMap
    exact apow_map e he 2
  rw [hmap, LinearEquiv.finrank_map_eq e (A3 A)]

/-! ## Commutator symmetry -/

/-- Every commutator lies in the left annihilator. -/

def HasTwoOrthIdempotents (A : Alg7 K) : Prop :=
  ∃ p q : V7 K, p ≠ 0 ∧ q ≠ 0 ∧
    A.mul p p = p ∧ A.mul q q = q ∧ A.mul p q = 0 ∧ A.mul q p = 0

lemma hasTwoOrthIdempotents_of_iso_le {A B : Alg7 K} (h : IsIso A B)
    (hA : HasTwoOrthIdempotents A) : HasTwoOrthIdempotents B := by
  rcases h with ⟨e, he⟩
  rcases hA with ⟨p, q, hp, hq, hpp, hqq, hpq, hqp⟩
  refine ⟨e p, e q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hp
    apply e.injective
    have hz : e p = e 0 := by simpa using h0
    exact hz
  · intro h0
    apply hq
    apply e.injective
    have hz : e q = e 0 := by simpa using h0
    exact hz
  · rw [← he p p, hpp]
  · rw [← he q q, hqq]
  · rw [← he p q, hpq, map_zero]
  · rw [← he q p, hqp, map_zero]

lemma hasTwoOrthIdempotents_iff_of_iso {A B : Alg7 K} (h : IsIso A B) :
    HasTwoOrthIdempotents A ↔ HasTwoOrthIdempotents B :=
  ⟨hasTwoOrthIdempotents_of_iso_le h,
    fun hB => hasTwoOrthIdempotents_of_iso_le (isIso_symm h) hB⟩

/-! ## Helpers for span bases and coordinate differences -/


lemma R3d_mul_pp_coord0 (p : V7 K) :
    (R3d (K := K)).mul p p 0 = p 0 * p 0 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_pp_coord1 (p : V7 K) :
    (R3d (K := K)).mul p p 1 = p 0 * p 1 + p 1 * p 0 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_pp_coord2 (p : V7 K) :
    (R3d (K := K)).mul p p 2 = p 0 * p 2 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_pp_coord3 (p : V7 K) :
    (R3d (K := K)).mul p p 3 = p 3 * p 0 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_pp_coord4 (p : V7 K) :
    (R3d (K := K)).mul p p 4 = p 3 * p 2 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_pp_coord5 (p : V7 K) :
    (R3d (K := K)).mul p p 5 = 0 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_pp_coord6 (p : V7 K) :
    (R3d (K := K)).mul p p 6 = 0 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_mul_xy_coord0 (x y : V7 K) :
    (R3d (K := K)).mul x y 0 = x 0 * y 0 := by
  rw [Alg7.mul_apply]
  simp only [Fin.sum_univ_seven]
  dsimp only [R3d, Alg7.ofTable, Alg7.c, nR3d]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

lemma R3d_idempotent_zero_or_form (p : V7 K)
    (hp : (R3d (K := K)).mul p p = p) :
    p = 0 ∨ (p 0 = 1 ∧ p 1 = 0 ∧ p 4 = p 2 * p 3 ∧ p 5 = 0 ∧ p 6 = 0) := by
  have h0 : p 0 * p 0 = p 0 := by
    rw [← R3d_mul_pp_coord0]
    exact congrFun hp 0
  have h01 : p 0 = 0 ∨ p 0 = 1 := by
    have hmul : p 0 * (p 0 - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hmul with hz | hz
    · left; exact hz
    · right; linear_combination hz
  rcases h01 with hp0 | hp1
  · left
    have h1 : p 1 = 0 := by
      have h := congrFun hp 1
      rw [R3d_mul_pp_coord1] at h
      rw [hp0] at h
      simp only [zero_mul, mul_zero, zero_add] at h
      exact h.symm
    have h2 : p 2 = 0 := by
      have h := congrFun hp 2
      rw [R3d_mul_pp_coord2] at h
      rw [hp0] at h
      simp only [zero_mul] at h
      exact h.symm
    have h3 : p 3 = 0 := by
      have h := congrFun hp 3
      rw [R3d_mul_pp_coord3] at h
      rw [hp0] at h
      simp only [mul_zero] at h
      exact h.symm
    have h4 : p 4 = 0 := by
      have h := congrFun hp 4
      rw [R3d_mul_pp_coord4] at h
      rw [h2, h3] at h
      simp only [zero_mul] at h
      exact h.symm
    have h5 : p 5 = 0 := by
      have h := congrFun hp 5
      rw [R3d_mul_pp_coord5] at h
      exact h.symm
    have h6 : p 6 = 0 := by
      have h := congrFun hp 6
      rw [R3d_mul_pp_coord6] at h
      exact h.symm
    ext l
    fin_cases l <;>
      simp only [hp0, h1, h2, h3, h4, h5, h6, Pi.zero_apply, Fin.reduceFinMk]
  · right
    have h1 : p 1 = 0 := by
      have h := congrFun hp 1
      rw [R3d_mul_pp_coord1] at h
      rw [hp1] at h
      simp only [one_mul] at h
      linear_combination h
    have h5 : p 5 = 0 := by
      have h := congrFun hp 5
      rw [R3d_mul_pp_coord5] at h
      exact h.symm
    have h6 : p 6 = 0 := by
      have h := congrFun hp 6
      rw [R3d_mul_pp_coord6] at h
      exact h.symm
    have h4 : p 4 = p 2 * p 3 := by
      have h := congrFun hp 4
      rw [R3d_mul_pp_coord4] at h
      rw [mul_comm (p 3) (p 2)] at h
      exact h.symm
    exact ⟨hp1, h1, h4, h5, h6⟩

lemma not_HasTwoOrthIdempotents_R3d :
    ¬ HasTwoOrthIdempotents (R3d (K := K)) := by
  rintro ⟨p, q, hpne, hqne, hpp, hqq, hpq, -⟩
  rcases R3d_idempotent_zero_or_form p hpp with hp0 | hpf
  · exact hpne hp0
  rcases R3d_idempotent_zero_or_form q hqq with hq0 | hqf
  · exact hqne hq0
  rcases hpf with ⟨hp0, -, -, -, -⟩
  rcases hqf with ⟨hq0, -, -, -, -⟩
  have hcoord := congrFun hpq 0
  rw [R3d_mul_xy_coord0] at hcoord
  simp only [Pi.zero_apply] at hcoord
  rw [hp0, hq0] at hcoord
  norm_num at hcoord

lemma HasTwoOrthIdempotents_R3a :
    HasTwoOrthIdempotents (R3a (K := K)) :=
  ⟨bvec 0, bvec 1, bvec_ne_zero 0, bvec_ne_zero 1,
    mul_R3a_00, mul_R3a_11, mul_R3a_01, mul_R3a_10⟩




end ZpdDim7ModelSep
