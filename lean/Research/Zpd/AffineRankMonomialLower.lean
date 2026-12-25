import Research.Zpd.AffineRankMonomialBase

/-!
# The lower bounds `40` and `41` for the monomial algebra

This module formalizes Lemmas `lem:lower-40` and `lem:lower-41` of
`papers/zpd-affine-rank-monomial.tex`: an affine `40`-flat over every
characteristic-two field, and an affine `41`-flat whenever the field contains an
element different from `0` and `1`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K]

@[simp] lemma emb5_fin5to7 (C : Mat5 K) (i j : Fin 5) :
    emb5 K C (fin5to7 i) (fin5to7 j) = C i j := by
  change emb5 K C (fin5to7 i) (fin5to7 j) = C i j
  have h : (fin5to7 i).val < 5 ∧ (fin5to7 j).val < 5 := by
    simp only [fin5to7_val, i.isLt, j.isLt, and_self]
  simp only [emb5, dif_pos h]
  rfl

/-- The paper's value `m_K(A)`, i.e. the maximal affine dimension of an affine
subspace of `ker μ_A = V_K` on which every matrix has rank at least three. -/
noncomputable def mMonomial (K : Type*) [Field K] : ℕ :=
  ZpdAffineRank.mValue (Vmon K)

/-- The inclusion of the three indices `0,1,2` into `Fin 7`. -/
def fin3to7 (i : Fin 3) : Fin 7 :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by norm_num : 3 ≤ 7)⟩

/-- The vector `(a,b,c,d) : Fin 4 → K`. -/
def vec4 (a b c d : K) : Fin 4 → K :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d

/-- The vector `(a,b,c) : Fin 3 → K`. -/
def vec3 (a b c : K) : Fin 3 → K :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | _ => c

@[simp] lemma vec4_zero (a b c d : K) : vec4 a b c d 0 = a := rfl
@[simp] lemma vec4_one (a b c d : K) : vec4 a b c d 1 = b := rfl
@[simp] lemma vec4_two (a b c d : K) : vec4 a b c d 2 = c := rfl
@[simp] lemma vec4_three (a b c d : K) : vec4 a b c d 3 = d := rfl
@[simp] lemma vec3_zero (a b c : K) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_one (a b c : K) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_two (a b c : K) : vec3 a b c 2 = c := rfl

/-- The inclusion of the three indices `0,1,2` into `Fin 5`. -/
def fin3to5 (i : Fin 3) : Fin 5 :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by norm_num : 3 ≤ 5)⟩

@[simp] lemma fin3to5_zero : fin3to5 (0 : Fin 3) = (0 : Fin 5) := by
  apply Fin.ext; rfl
@[simp] lemma fin3to5_one : fin3to5 (1 : Fin 3) = (1 : Fin 5) := by
  apply Fin.ext; rfl
@[simp] lemma fin3to5_two : fin3to5 (2 : Fin 3) = (2 : Fin 5) := by
  apply Fin.ext; rfl

lemma submatrix_fin3to7 (M : Mat7 K) :
    M.submatrix fin3to7 fin3to7 =
      (topLeftLin K M).submatrix fin3to5 fin3to5 := by
  ext i j
  simp only [Matrix.submatrix_apply, topLeftLin, fin3to7, fin5to7, fin3to5]
  rfl

/-- A nonzero `3 × 3` minor forces matrix rank at least three. -/
lemma rank_ge_three_of_submatrix_det_ne_zero (M : Mat7 K)
    (r c : Fin 3 → Fin 7) (h : (M.submatrix r c).det ≠ 0) :
    3 ≤ M.rank := by
  have hrank : (M.submatrix r c).rank = 3 := by
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le_of_finite_height M r c
  rw [hrank] at hle
  exact hle

/-- Embedding a matrix of `K_S` into the kernel `V_K`. -/
def embV (C : Mat5 K) (hC : C ∈ KSpace K) : Vmon K :=
  ⟨emb5 K C, (emb5_mem_Vmon_iff C).mpr hC⟩

@[simp] lemma embV_val (C : Mat5 K) (hC : C ∈ KSpace K) :
    (embV C hC).1 = emb5 K C := rfl

/-! ## The characteristic-two lift of the four conditions of the 40-flat -/

/-- Free coordinates realizing arbitrary values at `(0,0),(0,1),(1,0),(2,1)`. -/
def lift40 (y : Fin 4 → K) : Fin 5 → Fin 4 → K :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => y 0
    | 0, 1 => y 1
    | 1, 0 => y 2
    | 2, 1 => y 3
    | _, _ => 0

/-- The four coordinate functionals cutting out the 40-flat. -/
noncomputable def condL40 (K : Type*) [Field K] : Vmon K →ₗ[K] (Fin 4 → K) where
  toFun M :=
    vec4 (M.1 (fin5to7 0) (fin5to7 (colOf4 0))) (M.1 (fin5to7 0) (fin5to7 (colOf4 1)))
      (M.1 (fin5to7 1) (fin5to7 (colOf4 0))) (M.1 (fin5to7 2) (fin5to7 (colOf4 1)))
  map_add' A B := by
    funext i
    fin_cases i <;> rfl
  map_smul' a A := by
    funext i
    fin_cases i <;> rfl

lemma condL40_embV_freeMat [CharP K 2] (y : Fin 4 → K) :
    condL40 K (embV (freeMat K (lift40 y)) (freeMat_mem_KSpace (lift40 y))) = y := by
  funext i
  fin_cases i
  · simp only [condL40, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec4, vec4_zero, freeMat_free_entry, lift40,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1
  · simp only [condL40, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec4, vec4_one, freeMat_free_entry, lift40,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1
  · simp only [condL40, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec4, vec4_two, freeMat_free_entry, lift40,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1
  · simp only [condL40, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec4, vec4_three, freeMat_free_entry, lift40,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1

lemma condL40_surjective [CharP K 2] : Function.Surjective (condL40 K) := by
  intro y
  exact ⟨embV (freeMat K (lift40 y)) (freeMat_mem_KSpace (lift40 y)),
    condL40_embV_freeMat y⟩

/-- The base point of the 40-flat. -/
def f40 (K : Type*) [Field K] : Fin 5 → Fin 4 → K :=
  lift40 (vec4 1 0 0 1 : Fin 4 → K)

/-- The `40`-dimensional affine subspace of Lemma `lem:lower-40`. -/
noncomputable def flat40 [CharP K 2] : AffineSubspace K (Mat7 K) :=
  affineFibre (Vmon K) (condL40 K)
    (embV (freeMat K (f40 K)) (freeMat_mem_KSpace (f40 K)))

lemma flat40_subset [CharP K 2] :
    (↑(flat40 (K := K)) : Set (Mat7 K)) ⊆ (↑(Vmon K) : Set (Mat7 K)) := by
  intro x hx
  rcases (mem_affineFibre_iff.mp hx) with ⟨hxV, _⟩
  exact hxV

lemma flat40_nonempty [CharP K 2] :
    (↑(flat40 (K := K)) : Set (Mat7 K)).Nonempty := by
  refine ⟨(embV (freeMat K (f40 K)) (freeMat_mem_KSpace (f40 K))).1, ?_⟩
  apply mem_affineFibre_iff.mpr
  exact ⟨(embV (freeMat K (f40 K)) (freeMat_mem_KSpace (f40 K))).2, rfl⟩

lemma flat40_dim [CharP K 2] :
    Module.finrank K (flat40 (K := K)).direction = 40 := by
  rw [flat40, finrank_affineFibre_direction_of_surjective _ _ _ condL40_surjective,
    finrank_Vmon]

lemma flat40_det_minor [CharP K 2] :
    ∀ M ∈ flat40 (K := K), (M.submatrix fin3to7 fin3to7).det = -1 := by
  intro M hM
  rcases (mem_affineFibre_iff.mp hM) with ⟨hMV, hcond⟩
  have hC : topLeftLin K M ∈ KSpace K := (mem_Vmon_iff M).mp hMV
  have hchar := (mem_KS_iff_char_two (topLeftLin K M)).mp hC
  rcases hchar with ⟨h00, h10, h20, h30, h40⟩
  have hval : condL40 K ⟨M, hMV⟩ = vec4 (1 : K) 0 0 1 := by
    have hp : condL40 K (embV (freeMat K (f40 K)) (freeMat_mem_KSpace (f40 K))) =
        vec4 (1 : K) 0 0 1 := condL40_embV_freeMat (vec4 (1 : K) 0 0 1)
    rw [hcond, hp]
  have hC01 : topLeftLin K M 0 1 = 1 := by
    have h0 := congrFun hval 0
    have hr : M (fin5to7 0) (fin5to7 (colOf4 0)) = 1 := by
      simpa only [condL40, LinearMap.coe_mk, AddHom.coe_mk, vec4_zero] using h0
    change M (fin5to7 0) (fin5to7 1) = 1
    simpa only [colOf4_zero] using hr
  have hC02 : topLeftLin K M 0 2 = 0 := by
    have h1 := congrFun hval 1
    have hr : M (fin5to7 0) (fin5to7 (colOf4 1)) = 0 := by
      simpa only [condL40, LinearMap.coe_mk, AddHom.coe_mk, vec4_one] using h1
    change M (fin5to7 0) (fin5to7 2) = 0
    simpa only [colOf4_one] using hr
  have hC11 : topLeftLin K M 1 1 = 0 := by
    have h2 := congrFun hval 2
    have hr : M (fin5to7 1) (fin5to7 (colOf4 0)) = 0 := by
      simpa only [condL40, LinearMap.coe_mk, AddHom.coe_mk, vec4_two] using h2
    change M (fin5to7 1) (fin5to7 1) = 0
    simpa only [colOf4_zero] using hr
  have hC22 : topLeftLin K M 2 2 = 1 := by
    have h3 := congrFun hval 3
    have hr : M (fin5to7 2) (fin5to7 (colOf4 1)) = 1 := by
      simpa only [condL40, LinearMap.coe_mk, AddHom.coe_mk, vec4_three] using h3
    change M (fin5to7 2) (fin5to7 2) = 1
    simpa only [colOf4_one] using hr
  have hC00 : topLeftLin K M 0 0 = 0 := h00
  have hC10 : topLeftLin K M 1 0 = 1 := by
    rw [h10, hC01]
  have hC20 : topLeftLin K M 2 0 = 0 := by
    rw [h20, hC02, hC11, add_zero]
  change (M.submatrix fin3to7 fin3to7).det = -1
  rw [submatrix_fin3to7 M]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, fin3to5_zero, fin3to5_one, fin3to5_two,
    hC00, hC01, hC02, hC10, hC11, hC20, hC22]
  ring

lemma flat40_avoids [CharP K 2] : AvoidsRankLe2 (flat40 (K := K)) := by
  intro M hM
  have hdet := flat40_det_minor M hM
  have hne : (M.submatrix fin3to7 fin3to7).det ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr one_ne_zero
  exact rank_ge_three_of_submatrix_det_ne_zero M fin3to7 fin3to7 hne

lemma lem_lower_40 [CharP K 2] : 40 ≤ mMonomial K := by
  unfold mMonomial
  have := le_mValue_of_avoiding (K := K) (Vmon K) (flat40 (K := K))
    flat40_subset flat40_nonempty flat40_avoids
  rwa [flat40_dim] at this

/-! ## The characteristic-two lift of the three conditions of the 41-flat -/

/-- Free coordinates realizing arbitrary values at `(0,0),(0,1),(1,0)`. -/
def lift41 (y : Fin 3 → K) : Fin 5 → Fin 4 → K :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => y 0
    | 0, 1 => y 1
    | 1, 0 => y 2
    | _, _ => 0

/-- The three coordinate functionals cutting out the 41-flat. -/
noncomputable def condL41 (K : Type*) [Field K] : Vmon K →ₗ[K] (Fin 3 → K) where
  toFun M :=
    vec3 (M.1 (fin5to7 0) (fin5to7 (colOf4 0))) (M.1 (fin5to7 0) (fin5to7 (colOf4 1)))
      (M.1 (fin5to7 1) (fin5to7 (colOf4 0)))
  map_add' A B := by
    funext i
    fin_cases i <;> rfl
  map_smul' a A := by
    funext i
    fin_cases i <;> rfl

lemma condL41_embV_freeMat [CharP K 2] (y : Fin 3 → K) :
    condL41 K (embV (freeMat K (lift41 y)) (freeMat_mem_KSpace (lift41 y))) = y := by
  funext i
  fin_cases i
  · simp only [condL41, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec3, vec3_zero, freeMat_free_entry, lift41,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1
  · simp only [condL41, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec3, vec3_one, freeMat_free_entry, lift41,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1
  · simp only [condL41, LinearMap.coe_mk, AddHom.coe_mk, embV_val,
      emb5_fin5to7, vec3, vec3_two, freeMat_free_entry, lift41,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]
    congr 1

lemma condL41_surjective [CharP K 2] : Function.Surjective (condL41 K) := by
  intro y
  exact ⟨embV (freeMat K (lift41 y)) (freeMat_mem_KSpace (lift41 y)),
    condL41_embV_freeMat y⟩

/-- The base point of the 41-flat for `e ∉ {0,1}`. -/
def f41 (K : Type*) [Field K] (e : K) : Fin 5 → Fin 4 → K :=
  lift41 (vec3 0 1 e : Fin 3 → K)

/-- The `41`-dimensional affine subspace of Lemma `lem:lower-41`. -/
noncomputable def flat41 [CharP K 2] (e : K) : AffineSubspace K (Mat7 K) :=
  affineFibre (Vmon K) (condL41 K)
    (embV (freeMat K (f41 K e)) (freeMat_mem_KSpace (f41 K e)))

lemma flat41_subset [CharP K 2] (e : K) :
    (↑(flat41 (K := K) e) : Set (Mat7 K)) ⊆ (↑(Vmon K) : Set (Mat7 K)) := by
  intro x hx
  rcases (mem_affineFibre_iff.mp hx) with ⟨hxV, _⟩
  exact hxV

lemma flat41_nonempty [CharP K 2] (e : K) :
    (↑(flat41 (K := K) e) : Set (Mat7 K)).Nonempty := by
  refine ⟨(embV (freeMat K (f41 K e)) (freeMat_mem_KSpace (f41 K e))).1, ?_⟩
  apply mem_affineFibre_iff.mpr
  exact ⟨(embV (freeMat K (f41 K e)) (freeMat_mem_KSpace (f41 K e))).2, rfl⟩

lemma flat41_dim [CharP K 2] (e : K) :
    Module.finrank K (flat41 (K := K) e).direction = 41 := by
  rw [flat41, finrank_affineFibre_direction_of_surjective _ _ _ condL41_surjective,
    finrank_Vmon]

lemma one_add_ne_zero_of_char2 [CharP K 2] {e : K} (he1 : e ≠ 1) : (1 : K) + e ≠ 0 := by
  intro h
  have htwo := add_self_eq_zero_char2 (K := K) (1 : K)
  have heq : e = 1 := by
    calc e = e + ((1 : K) + 1) := by rw [htwo, add_zero]
      _ = (e + 1) + 1 := by abel
      _ = 1 := by rw [add_comm e 1, h, zero_add]
  exact he1 heq

lemma flat41_det_minor [CharP K 2] {e : K} (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ∀ M ∈ flat41 (K := K) e, (M.submatrix fin3to7 fin3to7).det = -e * (1 + e) := by
  intro M hM
  rcases (mem_affineFibre_iff.mp hM) with ⟨hMV, hcond⟩
  have hC : topLeftLin K M ∈ KSpace K := (mem_Vmon_iff M).mp hMV
  have hchar := (mem_KS_iff_char_two (topLeftLin K M)).mp hC
  rcases hchar with ⟨h00, h10, h20, h30, h40⟩
  have hval : condL41 K ⟨M, hMV⟩ = vec3 (0 : K) 1 e := by
    have hp : condL41 K (embV (freeMat K (f41 K e)) (freeMat_mem_KSpace (f41 K e))) =
        vec3 (0 : K) 1 e := condL41_embV_freeMat (vec3 (0 : K) 1 e)
    rw [hcond, hp]
  have hC01 : topLeftLin K M 0 1 = 0 := by
    have h0 := congrFun hval 0
    have hr : M (fin5to7 0) (fin5to7 (colOf4 0)) = 0 := by
      simpa only [condL41, LinearMap.coe_mk, AddHom.coe_mk, vec3_zero] using h0
    change M (fin5to7 0) (fin5to7 1) = 0
    simpa only [colOf4_zero] using hr
  have hC02 : topLeftLin K M 0 2 = 1 := by
    have h1 := congrFun hval 1
    have hr : M (fin5to7 0) (fin5to7 (colOf4 1)) = 1 := by
      simpa only [condL41, LinearMap.coe_mk, AddHom.coe_mk, vec3_one] using h1
    change M (fin5to7 0) (fin5to7 2) = 1
    simpa only [colOf4_one] using hr
  have hC11 : topLeftLin K M 1 1 = e := by
    have h2 := congrFun hval 2
    have hr : M (fin5to7 1) (fin5to7 (colOf4 0)) = e := by
      simpa only [condL41, LinearMap.coe_mk, AddHom.coe_mk, vec3_two] using h2
    change M (fin5to7 1) (fin5to7 1) = e
    simpa only [colOf4_zero] using hr
  have hC00 : topLeftLin K M 0 0 = 0 := h00
  have hC10 : topLeftLin K M 1 0 = 0 := by
    rw [h10, hC01]
  have hC20 : topLeftLin K M 2 0 = 1 + e := by
    rw [h20, hC02, hC11]
  change (M.submatrix fin3to7 fin3to7).det = -e * (1 + e)
  rw [submatrix_fin3to7 M]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, fin3to5_zero, fin3to5_one, fin3to5_two,
    hC00, hC01, hC02, hC10, hC11, hC20]
  ring

lemma flat41_avoids [CharP K 2] {e : K} (he0 : e ≠ 0) (he1 : e ≠ 1) :
    AvoidsRankLe2 (flat41 (K := K) e) := by
  intro M hM
  have hdet := flat41_det_minor he0 he1 M hM
  have hne : (M.submatrix fin3to7 fin3to7).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (neg_ne_zero.mpr he0) (one_add_ne_zero_of_char2 he1)
  exact rank_ge_three_of_submatrix_det_ne_zero M fin3to7 fin3to7 hne

lemma lem_lower_41 [CharP K 2] {e : K} (he0 : e ≠ 0) (he1 : e ≠ 1) :
    41 ≤ mMonomial K := by
  unfold mMonomial
  have := le_mValue_of_avoiding (K := K) (Vmon K) (flat41 (K := K) e)
    (flat41_subset e) (flat41_nonempty e) (flat41_avoids he0 he1)
  rwa [flat41_dim] at this

end Monomial
end ZpdAffineRank
