import Mathlib

/-!
# Affine rank avoidance for the model algebra `A₄`

This file formalizes the self-contained part of the `A₄` paper
(`papers/zpd-affine-rank-a4.tex`) concerned with the kernel block `K₄`,
its rank-one geometry, the rank-one fibre lemma, and the obstruction chain
towards the upper bound `m(A₄) ≤ 41`.

Work is under namespace `ZpdAffineRankA4`.  No `sorry`, `admit`, new
axioms, `unsafe`, or `native_decide` are used.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSectionVars false

namespace ZpdAffineRankA4

variable {K : Type*} [Field K]

/-! ## Matrix spaces and rank predicates -/

abbrev Mat77 (K : Type*) := Matrix (Fin 7) (Fin 7) K
abbrev Mat73 (K : Type*) := Matrix (Fin 7) (Fin 3) K
abbrev Mat74 (K : Type*) := Matrix (Fin 7) (Fin 4) K

/-- Matrix rank, using Mathlib's `Matrix.rank`. -/
noncomputable abbrev matRank {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) : ℕ := Matrix.rank M

def RankLE1 {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) : Prop := Matrix.rank M ≤ 1

def RankLE2 {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) : Prop := Matrix.rank M ≤ 2

def RankGE3 {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) : Prop := 3 ≤ Matrix.rank M

/-- A submatrix determinant obstruction to rank. -/
lemma rank_ge_of_submatrix_det_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (d : ℕ) (M : Matrix m n K) (r : Fin d → m) (c : Fin d → n)
    (h : (M.submatrix r c).det ≠ 0) : d ≤ Matrix.rank M := by
  have hsub : (M.submatrix r c).rank = d := by
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le_of_finite_height M r c
  omega

/-- If a matrix has a nonzero entry, its rank is at least one. -/
lemma rank_pos_of_exists_entry_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) {i : m} {j : n} (h : M i j ≠ 0) : 1 ≤ Matrix.rank M := by
  classical
  let r : Fin 1 → m := fun _ => i
  let c : Fin 1 → n := fun _ => j
  have hdet : (M.submatrix r c).det ≠ 0 := by
    simpa [Matrix.det_fin_one, r, c] using h
  exact rank_ge_of_submatrix_det_ne_zero 1 M r c hdet

/-- Rank is subadditive under addition. -/
lemma rank_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n K) : Matrix.rank (A + B) ≤ Matrix.rank A + Matrix.rank B := by
  let rA : Submodule K (m → K) := LinearMap.range A.mulVecLin
  let rB : Submodule K (m → K) := LinearMap.range B.mulVecLin
  let rAB : Submodule K (m → K) := LinearMap.range (A + B).mulVecLin
  have hrange : rAB ≤ rA ⊔ rB := by
    rintro _ ⟨x, rfl⟩
    have hx : (A + B).mulVecLin x = A.mulVec x + B.mulVec x := by
      simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [hx]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  let rSup : Submodule K (m → K) := rA ⊔ rB
  have h1 : Module.finrank K rAB ≤ Module.finrank K rSup :=
    Submodule.finrank_mono hrange
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq rA rB
  have h2 : Module.finrank K rSup ≤
      Module.finrank K rA + Module.finrank K rB := by
    dsimp [rSup] at hsup ⊢
    omega
  have hA : Module.finrank K rA = Matrix.rank A := Matrix.finrank_range_mulVecLin A
  have hB : Module.finrank K rB = Matrix.rank B := Matrix.finrank_range_mulVecLin B
  have hAB : Module.finrank K rAB = Matrix.rank (A + B) :=
    Matrix.finrank_range_mulVecLin (A + B)
  rw [hAB] at h1
  rw [hA, hB] at h2
  exact h1.trans h2

/-- The zero matrix has rank zero. -/
lemma rank_zero_matrix {m n : Type*} [Fintype m] [Fintype n] :
    Matrix.rank (0 : Matrix m n K) = 0 := Matrix.rank_zero

/-! ## Affine flats and the invariant `m` -/

/-- An affine subspace of a matrix space, represented by a base point and a
direction submodule. -/
structure AffineFlat (m n : Type*) [Fintype m] [Fintype n] (K : Type*) [Field K] where
  base : Matrix m n K
  dir : Submodule K (Matrix m n K)

namespace AffineFlat

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Carrier set of an affine flat. -/
def carrier (S : AffineFlat m n K) : Set (Matrix m n K) :=
  {M | M - S.base ∈ S.dir}

@[simp]
lemma mem_carrier_iff (S : AffineFlat m n K) (M : Matrix m n K) :
    M ∈ S.carrier ↔ M - S.base ∈ S.dir := Iff.rfl

@[simp]
lemma base_mem_carrier (S : AffineFlat m n K) : S.base ∈ S.carrier := by
  simp [carrier]

lemma nonempty (S : AffineFlat m n K) : S.carrier.Nonempty := ⟨S.base, S.base_mem_carrier⟩

/-- Affine dimension (dimension of the direction). -/
noncomputable def affDim (S : AffineFlat m n K) : ℕ := Module.finrank K S.dir

/-- The flat is contained in a submodule `V`. -/
def ContainedIn (S : AffineFlat m n K) (V : Submodule K (Matrix m n K)) : Prop :=
  S.base ∈ V ∧ S.dir ≤ V

/-- The codimension of `S` inside a submodule `V` containing it. -/
noncomputable def codimIn (S : AffineFlat m n K) (V : Submodule K (Matrix m n K)) : ℕ :=
  Module.finrank K V - Module.finrank K S.dir

/-- `S` avoids matrices of rank at most two. -/
def AvoidsRankLE2 (S : AffineFlat m n K) : Prop :=
  ∀ M ∈ S.carrier, ¬ RankLE2 M

/-- `S` consists of matrices of rank at least three. -/
def AllRankGE3 (S : AffineFlat m n K) : Prop :=
  ∀ M ∈ S.carrier, RankGE3 M

lemma avoidsRankLE2_iff_allRankGE3 (S : AffineFlat m n K) :
    S.AvoidsRankLE2 ↔ S.AllRankGE3 := by
  simp only [AvoidsRankLE2, AllRankGE3, RankLE2, RankGE3]
  constructor <;> intro h M hM <;> have := h M hM <;> omega

end AffineFlat

/-- `n` is the affine rank-avoidance value of the kernel subspace `V`. -/
noncomputable def mValue (V : Submodule K (Mat77 K)) : ℕ :=
  sSup {d : ℕ | ∃ S : AffineFlat (Fin 7) (Fin 7) K,
    S.ContainedIn V ∧ S.AvoidsRankLE2 ∧ S.affDim = d}

/-- Predicate form of `mValue V = n`; avoids relying on `sSup` normalization. -/
def IsMValue (V : Submodule K (Mat77 K)) (n : ℕ) : Prop :=
  (∃ S : AffineFlat (Fin 7) (Fin 7) K,
      S.ContainedIn V ∧ S.AvoidsRankLE2 ∧ S.affDim = n) ∧
    ∀ S : AffineFlat (Fin 7) (Fin 7) K,
      S.ContainedIn V → S.AvoidsRankLE2 → S.affDim ≤ n

/-! ## Coordinate linear functionals on matrix spaces -/

/-- The linear functional `M ↦ M i j`. -/
def entryLM (m n : Type*) [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n K →ₗ[K] K where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma entryLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) (M : Matrix m n K) : entryLM m n i j M = M i j := rfl

/-! ## The kernel block `K₄` and the full multiplication kernel `V_K₄` -/

/-- The five defining linear constraints of `K₄` on `7 × 3` matrices. -/
def constraintK4 : Mat73 K →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi
    ![entryLM (Fin 7) (Fin 3) 0 0,
      entryLM (Fin 7) (Fin 3) 1 0,
      entryLM (Fin 7) (Fin 3) 2 0,
      entryLM (Fin 7) (Fin 3) 3 0,
      entryLM (Fin 7) (Fin 3) 4 0 + entryLM (Fin 7) (Fin 3) 5 1 +
        entryLM (Fin 7) (Fin 3) 6 2]

@[simp]
lemma constraintK4_apply (M : Mat73 K) :
    constraintK4 M =
      ![M 0 0, M 1 0, M 2 0, M 3 0, M 4 0 + M 5 1 + M 6 2] := by
  ext k
  fin_cases k <;> rfl

/-- The kernel block `K₄ ⊂ M_{7×3}(K)` cut out by (1.4). -/
def K4 : Submodule K (Mat73 K) := LinearMap.ker (constraintK4 (K := K))

lemma mem_K4_iff (M : Mat73 K) :
    M ∈ K4 (K := K) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        M 4 0 + M 5 1 + M 6 2 = 0 := by
  rw [K4, LinearMap.mem_ker, constraintK4_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp only [Pi.zero_apply] at h0 h1 h2 h3 h4
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4]

/-- The five constraints on the first three columns of a `7 × 7` matrix. -/
def constraintVK4 : Mat77 K →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi
    ![entryLM (Fin 7) (Fin 7) 0 0,
      entryLM (Fin 7) (Fin 7) 1 0,
      entryLM (Fin 7) (Fin 7) 2 0,
      entryLM (Fin 7) (Fin 7) 3 0,
      entryLM (Fin 7) (Fin 7) 4 0 + entryLM (Fin 7) (Fin 7) 5 1 +
        entryLM (Fin 7) (Fin 7) 6 2]

@[simp]
lemma constraintVK4_apply (M : Mat77 K) :
    constraintVK4 M = ![M 0 0, M 1 0, M 2 0, M 3 0, M 4 0 + M 5 1 + M 6 2] := by
  ext k
  fin_cases k <;> rfl

/-- The full adapted kernel space `V_K₄ ⊂ M_{7×7}(K)`, with the last four
columns free (the border space `U`). -/
def VK4 : Submodule K (Mat77 K) := LinearMap.ker (constraintVK4 (K := K))

lemma mem_VK4_iff (M : Mat77 K) :
    M ∈ VK4 (K := K) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        M 4 0 + M 5 1 + M 6 2 = 0 := by
  rw [VK4, LinearMap.mem_ker, constraintVK4_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp only [Pi.zero_apply] at h0 h1 h2 h3 h4
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    funext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4]

/-- The border space `U`: matrices whose first three columns vanish. -/
def UBorder : Submodule K (Mat77 K) where
  carrier := {M | ∀ i j : Fin 7, (j : ℕ) < 3 → M i j = 0}
  add_mem' := by
    intro A B hA hB i j hj
    simp [hA i j hj, hB i j hj]
  zero_mem' := by
    intro i j hj
    simp
  smul_mem' := by
    intro c A hA i j hj
    simp [hA i j hj]

/-- Underlying function of the embedding `M_{7×3} → M_{7×7}` with zero last
four columns. -/
def embed73Fun (M : Mat73 K) : Mat77 K :=
  fun i j => if h : (j : ℕ) < 3 then M i ⟨j, h⟩ else 0

/-- Embedding of `7 × 3` matrices into `7 × 7` matrices with zero last four columns. -/
def embed73 : Mat73 K →ₗ[K] Mat77 K where
  toFun := embed73Fun
  map_add' A B := by
    funext i j
    by_cases h : (j : ℕ) < 3
    · simp [embed73Fun, h]
    · simp [embed73Fun, h]
  map_smul' c A := by
    funext i j
    by_cases h : (j : ℕ) < 3
    · simp [embed73Fun, h]
    · simp [embed73Fun, h]

@[simp]
lemma embed73_apply_lt (M : Mat73 K) (i j : Fin 7) (h : (j : ℕ) < 3) :
    embed73 M i j = M i ⟨j, h⟩ := by
  change embed73Fun M i j = M i ⟨j, h⟩
  simp [embed73Fun, h]

@[simp]
lemma embed73_apply_ge (M : Mat73 K) (i j : Fin 7) (h : ¬ (j : ℕ) < 3) :
    embed73 M i j = 0 := by
  change embed73Fun M i j = 0
  simp [embed73Fun, h]

/-- `K₄` embedded in `M_{7×7}(K)` via the zero border. -/
def K4Embed : Submodule K (Mat77 K) := K4 (K := K).map (embed73 (K := K))

/-! ## Dimensions of `K₄` and `V_K₄` -/

lemma finrank_Mat73 : Module.finrank K (Mat73 K) = 21 := by
  rw [Module.finrank_matrix]
  norm_num

lemma finrank_Mat77 : Module.finrank K (Mat77 K) = 49 := by
  rw [Module.finrank_matrix]
  norm_num

lemma constraintK4_surjective : Function.Surjective (constraintK4 (K := K)) := by
  intro v
  let M : Mat73 K := fun i j =>
    if i = 0 ∧ j = 0 then v 0
    else if i = 1 ∧ j = 0 then v 1
    else if i = 2 ∧ j = 0 then v 2
    else if i = 3 ∧ j = 0 then v 3
    else if i = 4 ∧ j = 0 then v 4
    else 0
  refine ⟨M, ?_⟩
  rw [constraintK4_apply]
  ext k
  fin_cases k <;> simp [M]

lemma constraintVK4_surjective : Function.Surjective (constraintVK4 (K := K)) := by
  intro v
  let M : Mat77 K := fun i j =>
    if i = 0 ∧ j = 0 then v 0
    else if i = 1 ∧ j = 0 then v 1
    else if i = 2 ∧ j = 0 then v 2
    else if i = 3 ∧ j = 0 then v 3
    else if i = 4 ∧ j = 0 then v 4
    else 0
  refine ⟨M, ?_⟩
  rw [constraintVK4_apply]
  ext k
  fin_cases k <;> simp [M]

lemma finrank_ker_surjective {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]
    (f : Matrix m n K →ₗ[K] (N → K)) (hf : Function.Surjective f) :
    Module.finrank K (LinearMap.ker f) =
      Fintype.card m * Fintype.card n - Fintype.card N := by
  have hrange : f.range = ⊤ := LinearMap.range_eq_top_of_surjective f hf
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrangeDim : Module.finrank K f.range = Fintype.card N := by
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hdom : Module.finrank K (Matrix m n K) = Fintype.card m * Fintype.card n := by
    rw [Module.finrank_matrix]
    simp
  rw [hrangeDim, hdom] at hrn
  omega

lemma finrank_VK4 : Module.finrank K (VK4 (K := K)) = 44 := by
  have h := finrank_ker_surjective (K := K) (constraintVK4 (K := K))
    (constraintVK4_surjective (K := K))
  rw [VK4]; exact h

lemma finrank_K4 : Module.finrank K (K4 (K := K)) = 16 := by
  have h := finrank_ker_surjective (K := K) (constraintK4 (K := K))
    (constraintK4_surjective (K := K))
  rw [K4]; exact h

/-! ## Rank-one matrices and a rank-one basis of `K₄` -/

/-- A rank-one matrix `u vᵀ`. -/
def outer {m n : Type*} (u : m → K) (v : n → K) : Matrix m n K :=
  Matrix.vecMulVec u v

@[simp]
lemma outer_apply {m n : Type*} (u : m → K) (v : n → K) (i : m) (j : n) :
    outer u v i j = u i * v j := rfl

lemma outer_ne_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (u : m → K) (v : n → K) : outer u v ≠ 0 ↔ u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro h
    constructor
    · intro hu
      apply h
      funext i j
      simp [outer, hu]
    · intro hv
      apply h
      funext i j
      simp [outer, hv]
  · rintro ⟨hu, hv⟩ hzero
    apply hu
    funext i
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have h0 := congrFun (congrFun hzero i) j
    simp only [outer_apply, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right hj

/-- A nonzero rank-one outer product has matrix rank one. -/
lemma rank_outer_eq_one {m n : Type*} [Fintype m] [Fintype n]
    (u : m → K) (v : n → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.rank (outer u v) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hle : Matrix.rank (outer u v) ≤ 1 := Matrix.rank_vecMulVec_le u v
  have hpos : 1 ≤ Matrix.rank (outer u v) := by
    apply rank_pos_of_exists_entry_ne_zero (M := outer u v) (i := i) (j := j)
    change u i * v j ≠ 0
    exact mul_ne_zero hi hj
  omega

lemma rank_outer_eq_one_iff {m n : Type*} [Fintype m] [Fintype n]
    (u : m → K) (v : n → K) :
    Matrix.rank (outer u v) = 1 ↔ u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro hrank
    refine ⟨?_, ?_⟩
    · intro hu
      have : outer u v = 0 := by
        funext i j; simp [outer, hu]
      rw [this, Matrix.rank_zero] at hrank
      norm_num at hrank
    · intro hv
      have : outer u v = 0 := by
        funext i j; simp [outer, hv]
      rw [this, Matrix.rank_zero] at hrank
      norm_num at hrank
  · rintro ⟨hu, hv⟩
    exact rank_outer_eq_one u v hu hv

/-- Coordinate basis vector in `K^7`. -/
noncomputable def e7 (i : Fin 7) : Fin 7 → K := Pi.single i 1

/-- Coordinate basis vector in `K^3`. -/
noncomputable def e3 (j : Fin 3) : Fin 3 → K := Pi.single j 1

/-- The 16 rank-one matrices listed for `K₄` in Lemma `lem:rank-one-bases`:
14 pure coordinate units and two special outer products. -/
noncomputable def K4Basis : Fin 16 → Mat73 K :=
  ![Matrix.single (0 : Fin 7) (1 : Fin 3) (1 : K),
    Matrix.single 0 2 (1 : K),
    Matrix.single 1 1 (1 : K),
    Matrix.single 1 2 (1 : K),
    Matrix.single 2 1 (1 : K),
    Matrix.single 2 2 (1 : K),
    Matrix.single 3 1 (1 : K),
    Matrix.single 3 2 (1 : K),
    Matrix.single 4 1 (1 : K),
    Matrix.single 4 2 (1 : K),
    Matrix.single 5 0 (1 : K),
    Matrix.single 5 2 (1 : K),
    Matrix.single 6 0 (1 : K),
    Matrix.single 6 1 (1 : K),
    outer (e7 (4 : Fin 7) - e7 6) (e3 (0 : Fin 3) + e3 2),
    outer (e7 (5 : Fin 7) - e7 6) (e3 (1 : Fin 3) + e3 2)]

lemma single_eq_outer (i : Fin 7) (j : Fin 3) :
    Matrix.single i j (1 : K) = outer (e7 i) (e3 j) := by
  funext r c
  rw [Matrix.single_apply, outer_apply, e7, e3, Pi.single_apply, Pi.single_apply]
  by_cases h1 : i = r
  · subst r
    by_cases h2 : j = c
    · subst c
      simp
    · have h2' : ¬ c = j := fun h => h2 h.symm
      simp [h2, h2']
  · have h1' : ¬ r = i := fun h => h1 h.symm
    simp [h1, h1']

lemma rank_single_eq_one (i : Fin 7) (j : Fin 3) :
    Matrix.rank (Matrix.single i j (1 : K) : Mat73 K) = 1 := by
  rw [single_eq_outer]
  apply rank_outer_eq_one
  · intro h
    have := congrFun h i
    simp [e7] at this
  · intro h
    have := congrFun h j
    simp [e3] at this

lemma rank_outer_S1 :
    Matrix.rank (outer (e7 (4 : Fin 7) - e7 6) (e3 (0 : Fin 3) + e3 2) : Mat73 K) = 1 := by
  apply rank_outer_eq_one
  · intro h
    have := congrFun h 4
    simp [e7] at this
  · intro h
    have := congrFun h 0
    simp [e3] at this

lemma rank_outer_S2 :
    Matrix.rank (outer (e7 (5 : Fin 7) - e7 6) (e3 (1 : Fin 3) + e3 2) : Mat73 K) = 1 := by
  apply rank_outer_eq_one
  · intro h
    have := congrFun h 5
    simp [e7] at this
  · intro h
    have := congrFun h 1
    simp [e3] at this

lemma rank_K4Basis (k : Fin 16) : Matrix.rank (K4Basis (K := K) k) = 1 := by
  fin_cases k <;>
    simp [K4Basis, rank_single_eq_one, rank_outer_S1, rank_outer_S2]

lemma K4Basis_mem_K4 (k : Fin 16) : K4Basis (K := K) k ∈ K4 := by
  fin_cases k <;>
    simp [K4Basis, mem_K4_iff, Matrix.single_apply, outer, e7, e3,
      Matrix.vecMulVec_apply, Pi.single_apply]

/-- Coefficients expressing an arbitrary element of `K₄` in the 16-element
rank-one family `K4Basis`. -/
noncomputable def K4Coeff (M : Mat73 K) : Fin 16 → K :=
  ![M 0 1,
    M 0 2,
    M 1 1,
    M 1 2,
    M 2 1,
    M 2 2,
    M 3 1,
    M 3 2,
    M 4 1,
    M 4 2 - M 4 0,
    M 5 0,
    M 5 2 - M 5 1,
    M 6 0 + M 4 0,
    M 6 1 + M 5 1,
    M 4 0,
    M 5 1]

lemma sum_K4Coeff_smul_K4Basis (M : Mat73 K) (hM : M ∈ K4) :
    ∑ k : Fin 16, K4Coeff M k • K4Basis (K := K) k = M := by
  rcases (mem_K4_iff M).mp hM with ⟨h00, h10, h20, h30, hsum⟩
  have h62 : M 6 2 = - M 4 0 - M 5 1 := by
    have h' : M 6 2 + (M 4 0 + M 5 1) = 0 := by
      rw [add_comm (M 6 2) (M 4 0 + M 5 1), hsum]
    have h'' : M 6 2 = -(M 4 0 + M 5 1) := eq_neg_of_add_eq_zero_left h'
    rw [h'', neg_add]
    exact (sub_eq_add_neg (-M 4 0) (M 5 1)).symm
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, K4Coeff, K4Basis, Matrix.single_apply, outer,
      Matrix.vecMulVec_apply, e7, e3, Pi.single_apply,
      h00, h10, h20, h30, h62, sub_eq_add_neg]

/-- Lemma `lem:rank-one-bases` for `K₄`: `K₄` is spanned by the 16 listed
rank-one matrices over every field. -/
theorem rank_one_bases_K4 :
    (∀ k : Fin 16, K4Basis (K := K) k ∈ K4 ∧
      Matrix.rank (K4Basis (K := K) k) = 1) ∧
    Submodule.span K (Set.range (K4Basis (K := K))) = K4 := by
  constructor
  · intro k
    exact ⟨K4Basis_mem_K4 k, rank_K4Basis k⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact K4Basis_mem_K4 k
    · intro M hM
      have hsum := sum_K4Coeff_smul_K4Basis (K := K) M hM
      rw [← hsum]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)


/-! ## The codimension-one subspace `{M ∈ K₄ : M₅₁ = 0}` -/

/-- The six constraints defining `K₄ ∩ {M 5 1 = 0}`. -/
def constraintK4No51 : Mat73 K →ₗ[K] (Fin 6 → K) :=
  LinearMap.pi
    ![entryLM (Fin 7) (Fin 3) 0 0,
      entryLM (Fin 7) (Fin 3) 1 0,
      entryLM (Fin 7) (Fin 3) 2 0,
      entryLM (Fin 7) (Fin 3) 3 0,
      entryLM (Fin 7) (Fin 3) 4 0 + entryLM (Fin 7) (Fin 3) 5 1 +
        entryLM (Fin 7) (Fin 3) 6 2,
      entryLM (Fin 7) (Fin 3) 5 1]

@[simp]
lemma constraintK4No51_apply (M : Mat73 K) :
    constraintK4No51 M =
      ![M 0 0, M 1 0, M 2 0, M 3 0, M 4 0 + M 5 1 + M 6 2, M 5 1] := by
  ext k
  fin_cases k <;> rfl

/-- The codimension-one subspace `{M ∈ K₄ : M 5 1 = 0}`. -/
def K4No51 : Submodule K (Mat73 K) := LinearMap.ker (constraintK4No51 (K := K))

lemma mem_K4No51_iff (M : Mat73 K) :
    M ∈ K4No51 (K := K) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        M 4 0 + M 5 1 + M 6 2 = 0 ∧ M 5 1 = 0 := by
  rw [K4No51, LinearMap.mem_ker, constraintK4No51_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp only [Pi.zero_apply] at h0 h1 h2 h3 h4 h5
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2,
      by simpa using h3, by simpa using h4, by simpa using h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have h4' : M 4 0 + M 6 2 = 0 := by simpa [h5] using h4
    funext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4', h5]

lemma constraintK4No51_surjective : Function.Surjective (constraintK4No51 (K := K)) := by
  intro v
  let M : Mat73 K := fun i j =>
    if i = 0 ∧ j = 0 then v 0
    else if i = 1 ∧ j = 0 then v 1
    else if i = 2 ∧ j = 0 then v 2
    else if i = 3 ∧ j = 0 then v 3
    else if i = 4 ∧ j = 0 then v 4 - v 5
    else if i = 5 ∧ j = 1 then v 5
    else 0
  refine ⟨M, ?_⟩
  rw [constraintK4No51_apply]
  ext k
  fin_cases k <;> simp [M]

lemma finrank_K4No51 : Module.finrank K (K4No51 (K := K)) = 15 := by
  have h := finrank_ker_surjective (K := K) (constraintK4No51 (K := K))
    (constraintK4No51_surjective (K := K))
  rw [K4No51]
  convert h using 1 <;> norm_num

lemma finrank_ge_fifteen_of_K4No51_le {W : Submodule K (Mat73 K)}
    (h : K4No51 (K := K) ≤ W) : 15 ≤ Module.finrank K W := by
  have hdim := Submodule.finrank_mono h
  rw [finrank_K4No51] at hdim
  exact hdim

/-- The first 15 members of `K4Basis` (indices `0..14`), omitting the
`S₂` matrix whose coordinate uses `M₅₁`. -/
noncomputable def K4Basis15 (k : Fin 15) : Mat73 K :=
  K4Basis (K := K) k.castSucc

lemma K4Basis15_mem_K4No51 (k : Fin 15) : K4Basis15 (K := K) k ∈ K4No51 := by
  fin_cases k <;>
    simp [K4Basis15, K4Basis, mem_K4No51_iff, Matrix.single_apply, outer,
      Matrix.vecMulVec_apply, e7, e3, Pi.single_apply]

lemma sum_K4Basis15 (M : Mat73 K) (hM : M ∈ K4No51) :
    ∑ k : Fin 15, K4Coeff M k.castSucc • K4Basis15 (K := K) k = M := by
  rcases (mem_K4No51_iff M).mp hM with ⟨h00, h10, h20, h30, hsum, h51⟩
  have h62 : M 6 2 = - M 4 0 - M 5 1 := by
    have h' : M 6 2 + (M 4 0 + M 5 1) = 0 := by
      rw [add_comm (M 6 2) (M 4 0 + M 5 1), hsum]
    have h'' : M 6 2 = -(M 4 0 + M 5 1) := eq_neg_of_add_eq_zero_left h'
    rw [h'', neg_add]
    exact (sub_eq_add_neg (-M 4 0) (M 5 1)).symm
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, K4Coeff, K4Basis15, K4Basis, Matrix.single_apply,
      outer, Matrix.vecMulVec_apply, e7, e3, Pi.single_apply,
      h00, h10, h20, h30, h62, h51, sub_eq_add_neg]

/-- The subspace `{M ∈ K₄ : M₅₁ = 0}` is exactly the span of the first
15 rank-one basis matrices. -/
theorem span_K4Basis15_eq_K4No51 :
    Submodule.span K (Set.range (K4Basis15 (K := K))) = K4No51 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact K4Basis15_mem_K4No51 k
  · intro M hM
    have hsum := sum_K4Basis15 (K := K) M hM
    rw [← hsum]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)


/-! ## Rank-one outer products with prescribed right-factor lines -/

/-- Proportionality of right factors. -/
def PropLine (w t : Fin 3 → K) : Prop := ∃ c : K, w = c • t

lemma propLine_trans {w t v0 : Fin 3 → K} (hwv : PropLine w v0)
    (hvt : PropLine v0 t) : PropLine w t := by
  rcases hwv with ⟨a, rfl⟩
  rcases hvt with ⟨b, rfl⟩
  exact ⟨a * b, by rw [smul_smul]⟩

lemma not_propLine_of_prop_v0 {w t v0 : Fin 3 → K}
    (hvt : PropLine v0 t) (hw : ¬ PropLine w t) : ¬ PropLine w v0 :=
  fun hwv => hw (propLine_trans hwv hvt)

lemma not_propLine_of_coord_ne {w t : Fin 3 → K} {i j : Fin 3}
    (h : w i * t j ≠ w j * t i) : ¬ PropLine w t := by
  rintro ⟨c, hc⟩
  have hi := congrFun hc i
  have hj := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  rw [hi, hj] at h
  apply h
  calc c * t i * t j = c * (t i * t j) := by rw [mul_assoc]
    _ = c * (t j * t i) := by rw [mul_comm (t i) (t j)]
    _ = c * t j * t i := by rw [mul_assoc]

/-- The five right-factor lines occurring in the rank-one basis of `K₄`. -/
noncomputable def lineRep : Fin 5 → Fin 3 → K :=
  ![e3 (0 : Fin 3), e3 (1 : Fin 3), e3 (2 : Fin 3),
    e3 (0 : Fin 3) + e3 2, e3 (1 : Fin 3) + e3 2]

/-- Left factors of the 16 rank-one basis matrices of `K₄`. -/
noncomputable def leftVector : Fin 16 → Fin 7 → K :=
  ![e7 0, e7 0, e7 1, e7 1, e7 2, e7 2, e7 3, e7 3,
    e7 4, e7 4, e7 5, e7 5, e7 6, e7 6,
    e7 4 - e7 6, e7 5 - e7 6]

/-- Right factors of the 16 rank-one basis matrices of `K₄`. -/
noncomputable def rightVector : Fin 16 → Fin 3 → K :=
  ![e3 1, e3 2, e3 1, e3 2, e3 1, e3 2, e3 1, e3 2,
    e3 1, e3 2, e3 0, e3 2, e3 0, e3 1,
    e3 0 + e3 2, e3 1 + e3 2]

/-- Index of the right-factor line of each basis vector in `lineRep`. -/
noncomputable def rightIndex : Fin 16 → Fin 5 :=
  ![1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 3, 4]

lemma K4Basis_eq_outer (k : Fin 16) :
    K4Basis (K := K) k = outer (leftVector (K := K) k) (rightVector (K := K) k) := by
  fin_cases k <;>
    simp [K4Basis, leftVector, rightVector, outer, e7, e3, single_eq_outer]

lemma leftVector_ne_zero (k : Fin 16) : leftVector (K := K) k ≠ 0 := by
  have hrank : Matrix.rank (outer (leftVector (K := K) k) (rightVector (K := K) k)) = 1 := by
    rw [← K4Basis_eq_outer]
    exact rank_K4Basis k
  exact (rank_outer_eq_one_iff _ _).mp hrank |>.1

lemma rightVector_ne_zero (k : Fin 16) : rightVector (K := K) k ≠ 0 := by
  have hrank : Matrix.rank (outer (leftVector (K := K) k) (rightVector (K := K) k)) = 1 := by
    rw [← K4Basis_eq_outer]
    exact rank_K4Basis k
  exact (rank_outer_eq_one_iff _ _).mp hrank |>.2

lemma rightVector_eq_lineRep (k : Fin 16) :
    rightVector (K := K) k = lineRep (K := K) (rightIndex k) := by
  fin_cases k <;> simp [rightVector, rightIndex, lineRep, e3]

lemma lineRep_not_prop {r s : Fin 5} (h : r ≠ s) :
    ¬ PropLine (lineRep (K := K) r) (lineRep (K := K) s) := by
  fin_cases r <;> fin_cases s
  all_goals try exact (h rfl).elim
  all_goals
    first
    | (apply not_propLine_of_coord_ne (i := 0) (j := 1);
        norm_num [lineRep, e3]; done)
    | (apply not_propLine_of_coord_ne (i := 0) (j := 2);
        norm_num [lineRep, e3]; done)
    | (apply not_propLine_of_coord_ne (i := 1) (j := 2);
        norm_num [lineRep, e3]; done)

lemma rightVector_not_prop_lineRep_of_ne {k : Fin 16} {r : Fin 5}
    (h : rightIndex k ≠ r) :
    ¬ PropLine (rightVector (K := K) k) (lineRep (K := K) r) := by
  rw [rightVector_eq_lineRep]
  exact lineRep_not_prop h

/-- Rank-one matrices in `K₄` whose right factor is not proportional to `v0`. -/
def RightFactorNotProp (v0 : Fin 3 → K) (M : Mat73 K) : Prop :=
  ∃ u : Fin 7 → K, ∃ v : Fin 3 → K,
    M = outer u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ ¬ PropLine v v0

/-- The set of rank-one matrices in `K₄` with right factor outside the line
`K v0`. -/
def rankOneOutsideK4 (v0 : Fin 3 → K) : Set (Mat73 K) :=
  {M | M ∈ K4 ∧ RightFactorNotProp (K := K) v0 M}

/-- The span of rank-one matrices of `K₄` whose right factor is not
proportional to `v0`. -/
noncomputable def outsideSpanK4 (v0 : Fin 3 → K) : Submodule K (Mat73 K) :=
  Submodule.span K (rankOneOutsideK4 (K := K) v0)

lemma K4Basis_mem_rankOneOutside_of_not_prop (v0 : Fin 3 → K) (k : Fin 16)
    (h : ¬ PropLine (rightVector (K := K) k) v0) :
    K4Basis (K := K) k ∈ rankOneOutsideK4 (K := K) v0 := by
  refine ⟨K4Basis_mem_K4 k, ?_⟩
  refine ⟨leftVector (K := K) k, rightVector (K := K) k,
    K4Basis_eq_outer k, leftVector_ne_zero k, rightVector_ne_zero k, h⟩


/-! ## Auxiliary rank-one matrices used for the five right-factor lines -/

noncomputable def extraA : Mat73 K :=
  outer (e7 (5 : Fin 7)) (e3 (0 : Fin 3) + e3 2)

noncomputable def extraB : Mat73 K :=
  outer (e7 (6 : Fin 7)) (e3 (0 : Fin 3) + e3 1)

noncomputable def extraC (i : Fin 7) : Mat73 K :=
  outer (e7 i) (e3 (1 : Fin 3) + e3 2)

noncomputable def extraT : Mat73 K :=
  outer (e7 (6 : Fin 7) - e7 4) (e3 (0 : Fin 3) + e3 1 + e3 2)

lemma extraA_eq : extraA (K := K) = K4Basis 10 + K4Basis 11 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraA, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraB_eq : extraB (K := K) = K4Basis 12 + K4Basis 13 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraB, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraC_zero_eq : extraC (K := K) 0 = K4Basis 0 + K4Basis 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraC, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraC_one_eq : extraC (K := K) 1 = K4Basis 2 + K4Basis 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraC, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraC_two_eq : extraC (K := K) 2 = K4Basis 4 + K4Basis 5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraC, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraC_three_eq : extraC (K := K) 3 = K4Basis 6 + K4Basis 7 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraC, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraC_four_eq : extraC (K := K) 4 = K4Basis 8 + K4Basis 9 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraC, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]

lemma extraT_eq : extraT (K := K) = K4Basis 13 - K4Basis 8 - K4Basis 14 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extraT, K4Basis, outer, Matrix.single_apply, Matrix.vecMulVec_apply,
      e7, e3, Pi.single_apply]


lemma outer_mem_rankOneOutside_of_K4 {v0 : Fin 3 → K} {u : Fin 7 → K}
    {v : Fin 3 → K} (hK : outer u v ∈ K4) (hu : u ≠ 0) (hv : v ≠ 0)
    (hnot : ¬ PropLine v v0) :
    outer u v ∈ rankOneOutsideK4 (K := K) v0 :=
  ⟨hK, ⟨u, v, rfl, hu, hv, hnot⟩⟩

lemma e7_ne_zero (i : Fin 7) : e7 (K := K) i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [e7] at this

lemma e3_ne_zero (i : Fin 3) : e3 (K := K) i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [e3] at this

lemma extraA_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (0 : Fin 3) + e3 2) v0) :
    extraA (K := K) ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraA (K := K) ∈ K4
    rw [extraA_eq]
    exact K4.add_mem (K4Basis_mem_K4 10) (K4Basis_mem_K4 11)
  · exact e7_ne_zero 5
  · intro h
    have := congrFun h 0
    simp [e3] at this
  · exact hnot

lemma extraB_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (0 : Fin 3) + e3 1) v0) :
    extraB (K := K) ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraB (K := K) ∈ K4
    rw [extraB_eq]
    exact K4.add_mem (K4Basis_mem_K4 12) (K4Basis_mem_K4 13)
  · exact e7_ne_zero 6
  · intro h
    have := congrFun h 0
    simp [e3] at this
  · exact hnot

lemma extraC_zero_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0) :
    extraC (K := K) 0 ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraC 0 (K := K) ∈ K4
    rw [extraC_zero_eq]
    exact K4.add_mem (K4Basis_mem_K4 0) (K4Basis_mem_K4 1)
  · exact e7_ne_zero 0
  · intro h
    have := congrFun h 1
    simp [e3] at this
  · exact hnot

lemma extraC_one_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0) :
    extraC (K := K) 1 ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraC 1 (K := K) ∈ K4
    rw [extraC_one_eq]
    exact K4.add_mem (K4Basis_mem_K4 2) (K4Basis_mem_K4 3)
  · exact e7_ne_zero 1
  · intro h
    have := congrFun h 1
    simp [e3] at this
  · exact hnot

lemma extraC_two_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0) :
    extraC (K := K) 2 ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraC 2 (K := K) ∈ K4
    rw [extraC_two_eq]
    exact K4.add_mem (K4Basis_mem_K4 4) (K4Basis_mem_K4 5)
  · exact e7_ne_zero 2
  · intro h
    have := congrFun h 1
    simp [e3] at this
  · exact hnot

lemma extraC_three_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0) :
    extraC (K := K) 3 ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraC 3 (K := K) ∈ K4
    rw [extraC_three_eq]
    exact K4.add_mem (K4Basis_mem_K4 6) (K4Basis_mem_K4 7)
  · exact e7_ne_zero 3
  · intro h
    have := congrFun h 1
    simp [e3] at this
  · exact hnot

lemma extraC_four_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0) :
    extraC (K := K) 4 ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraC 4 (K := K) ∈ K4
    rw [extraC_four_eq]
    exact K4.add_mem (K4Basis_mem_K4 8) (K4Basis_mem_K4 9)
  · exact e7_ne_zero 4
  · intro h
    have := congrFun h 1
    simp [e3] at this
  · exact hnot

lemma extraT_mem_rankOneOutside (v0 : Fin 3 → K)
    (hnot : ¬ PropLine (e3 (0 : Fin 3) + e3 1 + e3 2) v0) :
    extraT (K := K) ∈ rankOneOutsideK4 (K := K) v0 := by
  apply outer_mem_rankOneOutside_of_K4
  · change extraT (K := K) ∈ K4
    rw [extraT_eq]
    exact Submodule.sub_mem (K4 (K := K))
      (Submodule.sub_mem (K4 (K := K)) (K4Basis_mem_K4 13) (K4Basis_mem_K4 8))
      (K4Basis_mem_K4 14)
  · intro h
    have := congrFun h 6
    simp [e7] at this
  · intro h
    have := congrFun h 0
    simp [e3] at this
  · exact hnot

lemma extraB_not_prop_lineRep_zero :
    ¬ PropLine (e3 (0 : Fin 3) + e3 1 : Fin 3 → K) (lineRep 0) := by
  apply not_propLine_of_coord_ne (i := 0) (j := 1)
  norm_num [lineRep, e3]

lemma extraB_not_prop_lineRep_one :
    ¬ PropLine (e3 (0 : Fin 3) + e3 1 : Fin 3 → K) (lineRep 1) := by
  apply not_propLine_of_coord_ne (i := 0) (j := 1)
  norm_num [lineRep, e3]

lemma extraT_not_prop_lineRep_three :
    ¬ PropLine (e3 (0 : Fin 3) + e3 1 + e3 2 : Fin 3 → K) (lineRep 3) := by
  apply not_propLine_of_coord_ne (i := 1) (j := 0)
  norm_num [lineRep, e3]


lemma lineRep_ne_zero (r : Fin 5) : lineRep (K := K) r ≠ 0 := by
  intro h
  fin_cases r
  · have := congrFun h 0; simp [lineRep, e3] at this
  · have := congrFun h 1; simp [lineRep, e3] at this
  · have := congrFun h 2; simp [lineRep, e3] at this
  · have := congrFun h 0; simp [lineRep, e3] at this
  · have := congrFun h 1; simp [lineRep, e3] at this

lemma propLine_symm_of_ne_zero {w v : Fin 3 → K} (hw : w ≠ 0)
    (h : PropLine w v) : PropLine v w := by
  rcases h with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro hc
    apply hw
    rw [hc, zero_smul]
  refine ⟨c⁻¹, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma K4Basis_mem_outsideSpan_of_lineRep {v0 : Fin 3 → K} {r : Fin 5}
    (hv0 : PropLine v0 (lineRep (K := K) r)) (k : Fin 16)
    (hk : rightIndex k ≠ r) :
    K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 := by
  apply Submodule.subset_span
  apply K4Basis_mem_rankOneOutside_of_not_prop
  exact not_propLine_of_prop_v0 hv0 (rightVector_not_prop_lineRep_of_ne hk)

/-- Lemma `lem:outside-line` for `K₄`: for every projective line in `K³`,
the rank-one matrices of `K₄` whose right factor avoids that line span a
subspace of dimension at least `15 = dim K₄ - 1`. -/
theorem outside_line_K4 (v0 : Fin 3 → K) (hv0 : v0 ≠ 0) :
    15 ≤ Module.finrank K (outsideSpanK4 (K := K) v0) := by
  by_cases h0 : PropLine v0 (lineRep (K := K) 0)
  · -- excluded line e0
    have hB : ∀ k : Fin 16, rightIndex k ≠ 0 →
        K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 :=
      fun k hk => K4Basis_mem_outsideSpan_of_lineRep h0 k hk
    have hA : extraA (K := K) ∈ outsideSpanK4 (K := K) v0 := by
      apply Submodule.subset_span
      apply extraA_mem_rankOneOutside
      have h := not_propLine_of_prop_v0 h0
        (lineRep_not_prop (K := K) (r := 3) (s := 0) (by decide))
      simpa [lineRep] using h
    have hBext : extraB (K := K) ∈ outsideSpanK4 (K := K) v0 := by
      apply Submodule.subset_span
      apply extraB_mem_rankOneOutside
      exact not_propLine_of_prop_v0 h0 (extraB_not_prop_lineRep_zero (K := K))
    have hb10 : K4Basis (K := K) 10 ∈ outsideSpanK4 (K := K) v0 := by
      have heq : K4Basis (K := K) 10 = extraA (K := K) - K4Basis 11 := by
        rw [extraA_eq]; abel
      rw [heq]
      exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hA (hB 11 (by decide))
    have hb12 : K4Basis (K := K) 12 ∈ outsideSpanK4 (K := K) v0 := by
      have heq : K4Basis (K := K) 12 = extraB (K := K) - K4Basis 13 := by
        rw [extraB_eq]; abel
      rw [heq]
      exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hBext (hB 13 (by decide))
    apply finrank_ge_fifteen_of_K4No51_le
    rw [← span_K4Basis15_eq_K4No51]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · simpa [K4Basis15] using hB 0 (by decide)
    · simpa [K4Basis15] using hB 1 (by decide)
    · simpa [K4Basis15] using hB 2 (by decide)
    · simpa [K4Basis15] using hB 3 (by decide)
    · simpa [K4Basis15] using hB 4 (by decide)
    · simpa [K4Basis15] using hB 5 (by decide)
    · simpa [K4Basis15] using hB 6 (by decide)
    · simpa [K4Basis15] using hB 7 (by decide)
    · simpa [K4Basis15] using hB 8 (by decide)
    · simpa [K4Basis15] using hB 9 (by decide)
    · simpa [K4Basis15] using hb10
    · simpa [K4Basis15] using hB 11 (by decide)
    · simpa [K4Basis15] using hb12
    · simpa [K4Basis15] using hB 13 (by decide)
    · simpa [K4Basis15] using hB 14 (by decide)
  · by_cases h1 : PropLine v0 (lineRep (K := K) 1)
    · -- excluded line e1
      have hB : ∀ k : Fin 16, rightIndex k ≠ 1 →
          K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 :=
        fun k hk => K4Basis_mem_outsideSpan_of_lineRep h1 k hk
      have hBext : extraB (K := K) ∈ outsideSpanK4 (K := K) v0 := by
        apply Submodule.subset_span
        apply extraB_mem_rankOneOutside
        exact not_propLine_of_prop_v0 h1 (extraB_not_prop_lineRep_one (K := K))
      have hb13 : K4Basis (K := K) 13 ∈ outsideSpanK4 (K := K) v0 := by
        have heq : K4Basis (K := K) 13 = extraB (K := K) - K4Basis 12 := by
          rw [extraB_eq]; abel
        rw [heq]
        exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hBext (hB 12 (by decide))
      have hnotC : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0 := by
        have hnot := not_propLine_of_prop_v0 h1
          (lineRep_not_prop (K := K) (r := 4) (s := 1) (by decide))
        simpa [lineRep] using hnot
      have hCi0 : extraC (K := K) 0 ∈ outsideSpanK4 (K := K) v0 :=
        Submodule.subset_span (extraC_zero_mem_rankOneOutside v0 hnotC)
      have hCi1 : extraC (K := K) 1 ∈ outsideSpanK4 (K := K) v0 :=
        Submodule.subset_span (extraC_one_mem_rankOneOutside v0 hnotC)
      have hCi2 : extraC (K := K) 2 ∈ outsideSpanK4 (K := K) v0 :=
        Submodule.subset_span (extraC_two_mem_rankOneOutside v0 hnotC)
      have hCi3 : extraC (K := K) 3 ∈ outsideSpanK4 (K := K) v0 :=
        Submodule.subset_span (extraC_three_mem_rankOneOutside v0 hnotC)
      have hCi4 : extraC (K := K) 4 ∈ outsideSpanK4 (K := K) v0 :=
        Submodule.subset_span (extraC_four_mem_rankOneOutside v0 hnotC)
      have hb0 : K4Basis (K := K) 0 ∈ outsideSpanK4 (K := K) v0 := by
        have heq : K4Basis (K := K) 0 = extraC (K := K) 0 - K4Basis 1 := by
          rw [extraC_zero_eq]; abel
        rw [heq]
        exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi0 (hB 1 (by decide))
      have hb2 : K4Basis (K := K) 2 ∈ outsideSpanK4 (K := K) v0 := by
        have heq : K4Basis (K := K) 2 = extraC (K := K) 1 - K4Basis 3 := by
          rw [extraC_one_eq]; abel
        rw [heq]
        exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi1 (hB 3 (by decide))
      have hb4 : K4Basis (K := K) 4 ∈ outsideSpanK4 (K := K) v0 := by
        have heq : K4Basis (K := K) 4 = extraC (K := K) 2 - K4Basis 5 := by
          rw [extraC_two_eq]; abel
        rw [heq]
        exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi2 (hB 5 (by decide))
      have hb6 : K4Basis (K := K) 6 ∈ outsideSpanK4 (K := K) v0 := by
        have heq : K4Basis (K := K) 6 = extraC (K := K) 3 - K4Basis 7 := by
          rw [extraC_three_eq]; abel
        rw [heq]
        exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi3 (hB 7 (by decide))
      have hb8 : K4Basis (K := K) 8 ∈ outsideSpanK4 (K := K) v0 := by
        have heq : K4Basis (K := K) 8 = extraC (K := K) 4 - K4Basis 9 := by
          rw [extraC_four_eq]; abel
        rw [heq]
        exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi4 (hB 9 (by decide))
      apply finrank_ge_fifteen_of_K4No51_le
      rw [← span_K4Basis15_eq_K4No51]
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · simpa [K4Basis15] using hb0
      · simpa [K4Basis15] using hB 1 (by decide)
      · simpa [K4Basis15] using hb2
      · simpa [K4Basis15] using hB 3 (by decide)
      · simpa [K4Basis15] using hb4
      · simpa [K4Basis15] using hB 5 (by decide)
      · simpa [K4Basis15] using hb6
      · simpa [K4Basis15] using hB 7 (by decide)
      · simpa [K4Basis15] using hb8
      · simpa [K4Basis15] using hB 9 (by decide)
      · simpa [K4Basis15] using hB 10 (by decide)
      · simpa [K4Basis15] using hB 11 (by decide)
      · simpa [K4Basis15] using hB 12 (by decide)
      · simpa [K4Basis15] using hb13
      · simpa [K4Basis15] using hB 14 (by decide)
    · by_cases h2 : PropLine v0 (lineRep (K := K) 2)
      · -- excluded line e2
        have hB : ∀ k : Fin 16, rightIndex k ≠ 2 →
            K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 :=
          fun k hk => K4Basis_mem_outsideSpan_of_lineRep h2 k hk
        have hA : extraA (K := K) ∈ outsideSpanK4 (K := K) v0 := by
          apply Submodule.subset_span
          apply extraA_mem_rankOneOutside
          have h := not_propLine_of_prop_v0 h2
            (lineRep_not_prop (K := K) (r := 3) (s := 2) (by decide))
          simpa [lineRep] using h
        have hb11 : K4Basis (K := K) 11 ∈ outsideSpanK4 (K := K) v0 := by
          have heq : K4Basis (K := K) 11 = extraA (K := K) - K4Basis 10 := by
            rw [extraA_eq]; abel
          rw [heq]
          exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hA (hB 10 (by decide))
        have hnotC : ¬ PropLine (e3 (1 : Fin 3) + e3 2) v0 := by
          have hnot := not_propLine_of_prop_v0 h2
            (lineRep_not_prop (K := K) (r := 4) (s := 2) (by decide))
          simpa [lineRep] using hnot
        have hCi0 : extraC (K := K) 0 ∈ outsideSpanK4 (K := K) v0 :=
          Submodule.subset_span (extraC_zero_mem_rankOneOutside v0 hnotC)
        have hCi1 : extraC (K := K) 1 ∈ outsideSpanK4 (K := K) v0 :=
          Submodule.subset_span (extraC_one_mem_rankOneOutside v0 hnotC)
        have hCi2 : extraC (K := K) 2 ∈ outsideSpanK4 (K := K) v0 :=
          Submodule.subset_span (extraC_two_mem_rankOneOutside v0 hnotC)
        have hCi3 : extraC (K := K) 3 ∈ outsideSpanK4 (K := K) v0 :=
          Submodule.subset_span (extraC_three_mem_rankOneOutside v0 hnotC)
        have hCi4 : extraC (K := K) 4 ∈ outsideSpanK4 (K := K) v0 :=
          Submodule.subset_span (extraC_four_mem_rankOneOutside v0 hnotC)
        have hb1 : K4Basis (K := K) 1 ∈ outsideSpanK4 (K := K) v0 := by
          have heq : K4Basis (K := K) 1 = extraC (K := K) 0 - K4Basis 0 := by
            rw [extraC_zero_eq]; abel
          rw [heq]
          exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi0 (hB 0 (by decide))
        have hb3 : K4Basis (K := K) 3 ∈ outsideSpanK4 (K := K) v0 := by
          have heq : K4Basis (K := K) 3 = extraC (K := K) 1 - K4Basis 2 := by
            rw [extraC_one_eq]; abel
          rw [heq]
          exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi1 (hB 2 (by decide))
        have hb5 : K4Basis (K := K) 5 ∈ outsideSpanK4 (K := K) v0 := by
          have heq : K4Basis (K := K) 5 = extraC (K := K) 2 - K4Basis 4 := by
            rw [extraC_two_eq]; abel
          rw [heq]
          exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi2 (hB 4 (by decide))
        have hb7 : K4Basis (K := K) 7 ∈ outsideSpanK4 (K := K) v0 := by
          have heq : K4Basis (K := K) 7 = extraC (K := K) 3 - K4Basis 6 := by
            rw [extraC_three_eq]; abel
          rw [heq]
          exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi3 (hB 6 (by decide))
        have hb9 : K4Basis (K := K) 9 ∈ outsideSpanK4 (K := K) v0 := by
          have heq : K4Basis (K := K) 9 = extraC (K := K) 4 - K4Basis 8 := by
            rw [extraC_four_eq]; abel
          rw [heq]
          exact Submodule.sub_mem (outsideSpanK4 (K := K) v0) hCi4 (hB 8 (by decide))
        apply finrank_ge_fifteen_of_K4No51_le
        rw [← span_K4Basis15_eq_K4No51]
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · simpa [K4Basis15] using hB 0 (by decide)
        · simpa [K4Basis15] using hb1
        · simpa [K4Basis15] using hB 2 (by decide)
        · simpa [K4Basis15] using hb3
        · simpa [K4Basis15] using hB 4 (by decide)
        · simpa [K4Basis15] using hb5
        · simpa [K4Basis15] using hB 6 (by decide)
        · simpa [K4Basis15] using hb7
        · simpa [K4Basis15] using hB 8 (by decide)
        · simpa [K4Basis15] using hb9
        · simpa [K4Basis15] using hB 10 (by decide)
        · simpa [K4Basis15] using hb11
        · simpa [K4Basis15] using hB 12 (by decide)
        · simpa [K4Basis15] using hB 13 (by decide)
        · simpa [K4Basis15] using hB 14 (by decide)
      · by_cases h3 : PropLine v0 (lineRep (K := K) 3)
        · -- excluded line (1,0,1)
          have hB : ∀ k : Fin 16, rightIndex k ≠ 3 →
              K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 :=
            fun k hk => K4Basis_mem_outsideSpan_of_lineRep h3 k hk
          have hT : extraT (K := K) ∈ outsideSpanK4 (K := K) v0 := by
            apply Submodule.subset_span
            apply extraT_mem_rankOneOutside
            exact not_propLine_of_prop_v0 h3 (extraT_not_prop_lineRep_three (K := K))
          have hb14 : K4Basis (K := K) 14 ∈ outsideSpanK4 (K := K) v0 := by
            have heq : K4Basis (K := K) 14 =
                K4Basis 13 - K4Basis 8 - extraT (K := K) := by
              rw [extraT_eq]; abel
            rw [heq]
            exact Submodule.sub_mem (outsideSpanK4 (K := K) v0)
              (Submodule.sub_mem (outsideSpanK4 (K := K) v0)
                (hB 13 (by decide)) (hB 8 (by decide))) hT
          apply finrank_ge_fifteen_of_K4No51_le
          rw [← span_K4Basis15_eq_K4No51]
          apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          fin_cases k
          · simpa [K4Basis15] using hB 0 (by decide)
          · simpa [K4Basis15] using hB 1 (by decide)
          · simpa [K4Basis15] using hB 2 (by decide)
          · simpa [K4Basis15] using hB 3 (by decide)
          · simpa [K4Basis15] using hB 4 (by decide)
          · simpa [K4Basis15] using hB 5 (by decide)
          · simpa [K4Basis15] using hB 6 (by decide)
          · simpa [K4Basis15] using hB 7 (by decide)
          · simpa [K4Basis15] using hB 8 (by decide)
          · simpa [K4Basis15] using hB 9 (by decide)
          · simpa [K4Basis15] using hB 10 (by decide)
          · simpa [K4Basis15] using hB 11 (by decide)
          · simpa [K4Basis15] using hB 12 (by decide)
          · simpa [K4Basis15] using hB 13 (by decide)
          · simpa [K4Basis15] using hb14
        · by_cases h4 : PropLine v0 (lineRep (K := K) 4)
          · -- excluded line (0,1,1)
            have hB : ∀ k : Fin 16, rightIndex k ≠ 4 →
                K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 :=
              fun k hk => K4Basis_mem_outsideSpan_of_lineRep h4 k hk
            apply finrank_ge_fifteen_of_K4No51_le
            rw [← span_K4Basis15_eq_K4No51]
            apply Submodule.span_le.mpr
            rintro _ ⟨k, rfl⟩
            fin_cases k
            · simpa [K4Basis15] using hB 0 (by decide)
            · simpa [K4Basis15] using hB 1 (by decide)
            · simpa [K4Basis15] using hB 2 (by decide)
            · simpa [K4Basis15] using hB 3 (by decide)
            · simpa [K4Basis15] using hB 4 (by decide)
            · simpa [K4Basis15] using hB 5 (by decide)
            · simpa [K4Basis15] using hB 6 (by decide)
            · simpa [K4Basis15] using hB 7 (by decide)
            · simpa [K4Basis15] using hB 8 (by decide)
            · simpa [K4Basis15] using hB 9 (by decide)
            · simpa [K4Basis15] using hB 10 (by decide)
            · simpa [K4Basis15] using hB 11 (by decide)
            · simpa [K4Basis15] using hB 12 (by decide)
            · simpa [K4Basis15] using hB 13 (by decide)
            · simpa [K4Basis15] using hB 14 (by decide)
          · -- no rank-one basis line equals K v0: all 16 basis matrices are allowed
            have hbasis : ∀ k : Fin 16,
                K4Basis (K := K) k ∈ outsideSpanK4 (K := K) v0 := by
              intro k
              apply Submodule.subset_span
              apply K4Basis_mem_rankOneOutside_of_not_prop
              intro hp
              have hp' : PropLine (lineRep (K := K) (rightIndex k)) v0 := by
                rw [← rightVector_eq_lineRep]
                exact hp
              have hv : PropLine v0 (lineRep (K := K) (rightIndex k)) :=
                propLine_symm_of_ne_zero (lineRep_ne_zero _) hp'
              have hcases : ∀ r : Fin 5, rightIndex k = r → False := by
                intro r hr
                rw [hr] at hv
                fin_cases r
                · exact h0 hv
                · exact h1 hv
                · exact h2 hv
                · exact h3 hv
                · exact h4 hv
              exact hcases (rightIndex k) rfl
            have hK4le : K4 (K := K) ≤ outsideSpanK4 (K := K) v0 := by
              rw [← (rank_one_bases_K4 (K := K)).2]
              apply Submodule.span_le.mpr
              rintro _ ⟨k, rfl⟩
              exact hbasis k
            have hdim := Submodule.finrank_mono hK4le
            rw [finrank_K4] at hdim
            omega

end ZpdAffineRankA4
