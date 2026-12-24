import Mathlib

/-!
# Lower bounds for the affine rank avoidance values of `A₃` and `A₄`

This module formalizes the constructive/lower-bound half of
`papers/zpd-affine-rank-a4.tex` over an arbitrary field `K`.

Contents:
* `a4c`, `a4Mul`: the explicit structure-constant table and multiplication of the
  seven-dimensional model algebra `A₄`.
* `a4MulMatrixLM`, `VK4`: the multiplication kernel `ker μ_{A₄} ⊂ M₇(K)` and its
  five defining linear equations `M₀₀=M₁₀=M₂₀=M₃₀=0`, `M₄₀+M₅₁+M₆₂=0`.
* `VK3`: the adapted kernel space of `A₃` cut out by equations (1.3) of the paper.
* `K4Block`, `K3Block`: the kernel blocks; proved dimensions `16` and `23`.
* `flatK4`, `flatK3`: explicit affine `40`-flats inside `VK4` and `VK3`.
* `det_three_submatrix_ne_zero*`, `rank_ge_three_of_mem_flat*`: every point of each
  flat has a `3×3` minor of determinant `±1`, hence matrix rank at least three.
* `lem_lower`, `lem_lower_K4`, `lem_lower_K3`, `m_ge_40_K4`, `m_ge_40_K3`: the
  lower-bound statement `40 ≤ m(A₄)` and `40 ≤ m(A₃)`.

No `sorry`, `admit`, new axioms, `unsafe`, or `native_decide` are used.
-/

open Matrix

namespace Zpd.A4Lower

variable {K : Type*} [Field K]

/-- Structure constants of the model algebra `A_4` in the basis
`e, y₁, y₂, y₃, y₄, c₁, c₂` (indices `0,...,6`).
The only nonzero products are `e² = e`, `y_i e = y_i` (`1 ≤ i ≤ 4`),
`c₁ y₁ = y₄`, `c₂ y₂ = y₄`. -/
def a4c (i j k : Fin 7) : K :=
  if i = 0 ∧ j = 0 ∧ k = 0 then 1
  else if j = 0 ∧ i = k ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) then 1
  else if i = 5 ∧ j = 1 ∧ k = 4 then 1
  else if i = 6 ∧ j = 2 ∧ k = 4 then 1
  else 0

/-- The basis vector `e_i` of `K⁷`, represented as a function `Fin 7 → K`. -/
def bas (K : Type*) [Field K] (i : Fin 7) : Fin 7 → K :=
  fun j => if j = i then 1 else 0

/-- Multiplication on `A₄ ≅ K⁷` determined by the structure constants `a4c`. -/
def a4Mul (K : Type*) [Field K] (x y : Fin 7 → K) : Fin 7 → K :=
  fun k => ∑ i : Fin 7, ∑ j : Fin 7, x i * y j * a4c i j k

lemma a4Mul_bas (K : Type*) [Field K] (i j : Fin 7) :
    a4Mul K (bas K i) (bas K j) = fun k => a4c i j k := by
  ext k
  simp [a4Mul, bas]

lemma a4Mul_bas_00 (K : Type*) [Field K] :
    a4Mul K (bas K 0) (bas K 0) = bas K 0 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

lemma a4Mul_bas_10 (K : Type*) [Field K] :
    a4Mul K (bas K 1) (bas K 0) = bas K 1 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

lemma a4Mul_bas_20 (K : Type*) [Field K] :
    a4Mul K (bas K 2) (bas K 0) = bas K 2 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

lemma a4Mul_bas_30 (K : Type*) [Field K] :
    a4Mul K (bas K 3) (bas K 0) = bas K 3 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

lemma a4Mul_bas_40 (K : Type*) [Field K] :
    a4Mul K (bas K 4) (bas K 0) = bas K 4 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

lemma a4Mul_bas_51 (K : Type*) [Field K] :
    a4Mul K (bas K 5) (bas K 1) = bas K 4 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

lemma a4Mul_bas_62 (K : Type*) [Field K] :
    a4Mul K (bas K 6) (bas K 2) = bas K 4 := by
  ext k
  fin_cases k <;> simp [a4Mul_bas, a4c, bas]

/-- The matrix-to-algebra map on the first five output coordinates, induced by the
multiplication table of `A₄` under the identification of `A₄ ⊗ A₄` with `M₇(K)`.
The last two output coordinates vanish identically because `A₄²` has basis
`e, y₁, y₂, y₃, y₄`. -/
def a4MulMatrixLM : Matrix (Fin 7) (Fin 7) K →ₗ[K] (Fin 5 → K) where
  toFun M k := ∑ i : Fin 7, ∑ j : Fin 7, M i j * a4c i j ⟨k.1, by omega⟩
  map_add' M N := by
    ext k
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c M := by
    ext k
    simp [Finset.mul_sum, mul_assoc]

/-- The full multiplication kernel `ker μ_{A₄}` inside `M₇(K)`, identified with
`A₄ ⊗ A₄`. -/
def VK4 : Submodule K (Matrix (Fin 7) (Fin 7) K) := LinearMap.ker a4MulMatrixLM

/-- Concrete equations of the kernel block `K₄` (Definition 1.4 of the paper). -/
lemma mem_VK4_iff (M : Matrix (Fin 7) (Fin 7) K) :
    M ∈ VK4 ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        M 4 0 + M 5 1 + M 6 2 = 0 := by
  constructor
  · intro h
    simp only [VK4, LinearMap.mem_ker, a4MulMatrixLM, LinearMap.coe_mk, AddHom.coe_mk,
      funext_iff] at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [Fin.sum_univ_seven, a4c] at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    simp only [VK4, LinearMap.mem_ker, a4MulMatrixLM, LinearMap.coe_mk, AddHom.coe_mk]
    ext k
    fin_cases k <;> simp [Fin.sum_univ_seven, a4c, h0, h1, h2, h3, h4]

/-- The multiplication map `a4MulMatrixLM` is surjective. -/
lemma a4MulMatrixLM_surjective :
    Function.Surjective (a4MulMatrixLM (K := K)) := by
  intro v
  classical
  let M : Matrix (Fin 7) (Fin 7) K :=
    Matrix.of fun i j => if h : j = 0 ∧ i.1 < 5 then v ⟨i.1, h.2⟩ else 0
  refine ⟨M, ?_⟩
  ext k
  fin_cases k <;> simp [a4MulMatrixLM, a4c, Fin.sum_univ_seven, M]

/-- Dimension of the full multiplication kernel `\ker μ_{A₄}`: `44`. -/
lemma finrank_VK4 : Module.finrank K (VK4 (K := K)) = 44 := by
  have h := LinearMap.finrank_range_add_finrank_ker (a4MulMatrixLM (K := K))
  rw [LinearMap.range_eq_top.mpr a4MulMatrixLM_surjective, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_matrix, Module.finrank_self] at h
  norm_num at h
  change Module.finrank K (LinearMap.ker (a4MulMatrixLM (K := K))) = 44
  omega

/-- The linear map extracting the four coordinates `M₀₁, M₀₂, M₁₁, M₅₀` of a matrix. -/
def cutLM (K : Type*) [Field K] :
    Matrix (Fin 7) (Fin 7) K →ₗ[K] (Fin 4 → K) where
  toFun M := ![M 0 1, M 0 2, M 1 1, M 5 0]
  map_add' M N := by
    ext j
    fin_cases j <;> simp
  map_smul' c M := by
    ext j
    fin_cases j <;> simp

lemma cutLM_eq_zero_iff (K : Type*) [Field K] (X : Matrix (Fin 7) (Fin 7) K) :
    cutLM K X = 0 ↔
      X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 1 = 0 ∧ X 5 0 = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    have h3 := congr_fun h 3
    simp [cutLM] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext j
    fin_cases j <;> simp [cutLM, h0, h1, h2, h3]

/-- The direction of the universal 40-flat in `V_{K₄}`. -/
def DK4 (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) :=
  VK4 (K := K) ⊓ LinearMap.ker (cutLM K)

lemma mem_DK4_iff (K : Type*) [Field K] (X : Matrix (Fin 7) (Fin 7) K) :
    X ∈ DK4 K ↔
      X ∈ VK4 ∧ X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 1 = 0 ∧ X 5 0 = 0 := by
  rw [DK4, Submodule.mem_inf, LinearMap.mem_ker, cutLM_eq_zero_iff]

/-- Base point of the universal 40-flat: `M₀₁ = 0`, `M₀₂ = M₁₁ = M₅₀ = 1`, all other
entries zero. -/
def baseK4 (K : Type*) [Field K] : Matrix (Fin 7) (Fin 7) K :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 5 ∧ j = 0) then 1 else 0

lemma baseK4_mem_VK4 (K : Type*) [Field K] : baseK4 K ∈ VK4 := by
  rw [mem_VK4_iff]
  simp [baseK4]

/-- The universal `40`-flat of Lemma `lem:lower` for `A₄`:
`M₀₁ = 0`, `M₀₂ = 1`, `M₁₁ = 1`, `M₅₀ = 1` inside `V_{K₄}`. -/
def flatK4 (K : Type*) [Field K] :
    AffineSubspace K (Matrix (Fin 7) (Fin 7) K) :=
  AffineSubspace.mk' (baseK4 K) (DK4 K)

lemma flatK4_subset_VK4 (K : Type*) [Field K] :
    ((flatK4 K : Set (Matrix (Fin 7) (Fin 7) K)) ⊆
      ((VK4 (K := K)) : Set (Matrix (Fin 7) (Fin 7) K))) := by
  intro A hA
  have hA' : A - baseK4 K ∈ DK4 K := by
    simpa [flatK4] using hA
  have hdiff : A - baseK4 K ∈ VK4 := ((mem_DK4_iff K _).mp hA').1
  have hbase : baseK4 K ∈ VK4 := baseK4_mem_VK4 K
  have hsum : (A - baseK4 K) + baseK4 K = A := by abel
  rw [← hsum]
  exact (VK4 (K := K)).add_mem hdiff hbase

lemma mem_flatK4_iff (K : Type*) [Field K] (A : Matrix (Fin 7) (Fin 7) K) :
    A ∈ flatK4 K ↔
      A ∈ VK4 ∧ A 0 1 = 0 ∧ A 0 2 = 1 ∧ A 1 1 = 1 ∧ A 5 0 = 1 := by
  constructor
  · intro hA
    have hVK : A ∈ VK4 := flatK4_subset_VK4 K hA
    have hA' : A - baseK4 K ∈ DK4 K := by
      simpa [flatK4] using hA
    obtain ⟨_, h01, h02, h11, h50⟩ := (mem_DK4_iff K _).mp hA'
    refine ⟨hVK, ?_, ?_, ?_, ?_⟩
    · simpa [baseK4, Matrix.sub_apply] using h01
    · have h : A 0 2 - 1 = 0 := by simpa [baseK4, Matrix.sub_apply] using h02
      exact sub_eq_zero.mp h
    · have h : A 1 1 - 1 = 0 := by simpa [baseK4, Matrix.sub_apply] using h11
      exact sub_eq_zero.mp h
    · have h : A 5 0 - 1 = 0 := by simpa [baseK4, Matrix.sub_apply] using h50
      exact sub_eq_zero.mp h
  · rintro ⟨hVK, h01, h02, h11, h50⟩
    have hbase : baseK4 K ∈ VK4 := baseK4_mem_VK4 K
    have hdiff : A - baseK4 K ∈ DK4 K := by
      rw [mem_DK4_iff]
      refine ⟨(VK4 (K := K)).sub_mem hVK hbase, ?_, ?_, ?_, ?_⟩ <;>
        simp [baseK4, Matrix.sub_apply, h01, h02, h11, h50]
    simpa [flatK4] using hdiff

lemma baseK4_cut (K : Type*) [Field K] :
    cutLM K (baseK4 K) = ![0, 1, 1, 1] := by
  ext j
  fin_cases j <;> simp [cutLM, baseK4]

/-- The restriction of the four-entry extraction map to `V_{K₄}`. -/
def cutV (K : Type*) [Field K] :
    VK4 (K := K) →ₗ[K] (Fin 4 → K) :=
  (cutLM K).comp (VK4 (K := K)).subtype

lemma cutV_surjective (K : Type*) [Field K] :
    Function.Surjective (cutV K) := by
  intro a
  classical
  let M : Matrix (Fin 7) (Fin 7) K :=
    Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then a 0
      else if i = 0 ∧ j = 2 then a 1
      else if i = 1 ∧ j = 1 then a 2
      else if i = 5 ∧ j = 0 then a 3
      else 0
  have hM : M ∈ VK4 := by
    rw [mem_VK4_iff]
    simp [M]
  refine ⟨⟨M, hM⟩, ?_⟩
  ext j
  fin_cases j <;> simp [cutV, cutLM, M]

lemma DK4_eq_map_ker_cutV (K : Type*) [Field K] :
    DK4 K = (LinearMap.ker (cutV K)).map (VK4 (K := K)).subtype := by
  ext X
  constructor
  · intro hX
    have hX' := (mem_DK4_iff K X).mp hX
    have hker : cutV K ⟨X, hX'.1⟩ = 0 := by
      apply (cutLM_eq_zero_iff K X).mpr
      exact ⟨hX'.2.1, hX'.2.2.1, hX'.2.2.2.1, hX'.2.2.2.2⟩
    exact Submodule.mem_map.mpr ⟨⟨X, hX'.1⟩, by simpa using hker, rfl⟩
  · intro hX
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hX
    have hv' : cutLM K (v : Matrix (Fin 7) (Fin 7) K) = 0 := by
      simpa [cutV] using hv
    rw [mem_DK4_iff]
    refine ⟨v.2, ?_, ?_, ?_, ?_⟩
    exact (cutLM_eq_zero_iff K _).mp hv' |>.1
    exact (cutLM_eq_zero_iff K _).mp hv' |>.2.1
    exact (cutLM_eq_zero_iff K _).mp hv' |>.2.2.1
    exact (cutLM_eq_zero_iff K _).mp hv' |>.2.2.2

lemma finrank_ker_cutV (K : Type*) [Field K] :
    Module.finrank K (LinearMap.ker (cutV K)) = 40 := by
  have h := LinearMap.finrank_range_add_finrank_ker (cutV K)
  rw [LinearMap.range_eq_top.mpr (cutV_surjective K), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [finrank_VK4] at h
  omega

lemma finrank_DK4 (K : Type*) [Field K] :
    Module.finrank K (DK4 K) = 40 := by
  rw [DK4_eq_map_ker_cutV, Submodule.finrank_map_subtype_eq]
  exact finrank_ker_cutV K

lemma flatK4_finrank_direction (K : Type*) [Field K] :
    Module.finrank K (flatK4 K).direction = 40 := by
  rw [flatK4, AffineSubspace.direction_mk']
  exact finrank_DK4 K

def rows3 : Fin 3 → Fin 7 := ![0, 1, 5]
def cols3 : Fin 3 → Fin 7 := ![0, 1, 2]

lemma det_three_submatrix_ne_zero (K : Type*) [Field K]
    {A : Matrix (Fin 7) (Fin 7) K} (hA : A ∈ flatK4 K) :
    (A.submatrix rows3 cols3).det ≠ 0 := by
  obtain ⟨hVK, h01, h02, h11, h50⟩ := (mem_flatK4_iff K A).mp hA
  obtain ⟨h00, h10, _, _, _⟩ := (mem_VK4_iff A).mp hVK
  have hdet : (A.submatrix rows3 cols3).det = -1 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix, rows3, cols3, h00, h10, h01, h02, h11, h50]
  rw [hdet]
  simp

lemma rank_ge_three_of_mem_flatK4 (K : Type*) [Field K]
    {A : Matrix (Fin 7) (Fin 7) K} (hA : A ∈ flatK4 K) :
    3 ≤ A.rank := by
  have hdet := det_three_submatrix_ne_zero K hA
  have hrank_sub : (A.submatrix rows3 cols3).rank = 3 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle : (A.submatrix rows3 cols3).rank ≤ A.rank :=
    Matrix.rank_submatrix_le_of_finite_width A rows3 cols3
  omega

/-- Predicate that an affine subspace avoids all matrices of rank `≤ 2`. -/
def AvoidsRankLe2 (K : Type*) [Field K]
    (S : AffineSubspace K (Matrix (Fin 7) (Fin 7) K)) : Prop :=
  ∀ A ∈ S, 3 ≤ A.rank

/-- A `d`-dimensional affine subspace of a linear subspace `V` avoiding rank `≤ 2`. -/
def HasAvoidingFlat (K : Type*) [Field K]
    (V : Submodule K (Matrix (Fin 7) (Fin 7) K)) (d : ℕ) : Prop :=
  ∃ S : AffineSubspace K (Matrix (Fin 7) (Fin 7) K),
    (S : Set (Matrix (Fin 7) (Fin 7) K)) ⊆ (V : Set (Matrix (Fin 7) (Fin 7) K)) ∧
      Module.finrank K S.direction = d ∧ AvoidsRankLe2 K S

/-- `m(V) ≥ d`: existence of a `d`-dimensional rank-avoiding affine flat in `V`. -/
def MGE (K : Type*) [Field K]
    (V : Submodule K (Matrix (Fin 7) (Fin 7) K)) (d : ℕ) : Prop :=
  HasAvoidingFlat K V d

/-- Lemma `lem:lower` for `A₄`: over every field, `V_{K₄}` contains a `40`-dimensional
affine subspace on which every matrix has rank at least three. -/
theorem lem_lower_K4 (K : Type*) [Field K] :
    HasAvoidingFlat K (VK4 (K := K)) 40 := by
  refine ⟨flatK4 K, flatK4_subset_VK4 K, flatK4_finrank_direction K, ?_⟩
  intro A hA
  exact rank_ge_three_of_mem_flatK4 K hA

/-- The `m(A₄) ≥ 40` lower bound. -/
theorem m_ge_40_K4 (K : Type*) [Field K] : MGE K (VK4 (K := K)) 40 :=
  lem_lower_K4 K

/-! ## The `K₃` lower-bound flat (adapted kernel coordinates) -/

/-- The five defining linear constraints (1.3) of the adapted kernel block `K₃`:
`M₀₀ = M₁₀ = M₄₃ = 0`, `M₂₀ + M₅₁ = 0`, `M₃₀ + M₄₂ + M₆₁ = 0`. -/
def a3ConstraintLM (K : Type*) [Field K] :
    Matrix (Fin 7) (Fin 7) K →ₗ[K] (Fin 5 → K) where
  toFun M := ![M 0 0, M 1 0, M 4 3, M 2 0 + M 5 1, M 3 0 + M 4 2 + M 6 1]
  map_add' M N := by
    ext k
    fin_cases k <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' c M := by
    ext k
    fin_cases k <;> simp [mul_add]

/-- The full adapted kernel space `V_{K₃}` cut out by (1.3). -/
def VK3 (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) :=
  LinearMap.ker (a3ConstraintLM K)

lemma mem_VK3_iff (K : Type*) [Field K] (M : Matrix (Fin 7) (Fin 7) K) :
    M ∈ VK3 K ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 3 = 0 ∧
        M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 4 2 + M 6 1 = 0 := by
  constructor
  · intro h
    simp only [VK3, LinearMap.mem_ker, a3ConstraintLM, LinearMap.coe_mk, AddHom.coe_mk] at h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    have h3 := congr_fun h 3
    have h4 := congr_fun h 4
    simp at h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    simp only [VK3, LinearMap.mem_ker, a3ConstraintLM, LinearMap.coe_mk, AddHom.coe_mk]
    ext k
    fin_cases k <;> simp [h0, h1, h2, h3, h4]

lemma a3ConstraintLM_surjective (K : Type*) [Field K] :
    Function.Surjective (a3ConstraintLM K) := by
  intro v
  classical
  let M : Matrix (Fin 7) (Fin 7) K :=
    Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then v 0
      else if i = 1 ∧ j = 0 then v 1
      else if i = 4 ∧ j = 3 then v 2
      else if i = 5 ∧ j = 1 then v 3
      else if i = 4 ∧ j = 2 then v 4
      else 0
  refine ⟨M, ?_⟩
  ext k
  fin_cases k <;> simp [a3ConstraintLM, M]

lemma finrank_VK3 (K : Type*) [Field K] :
    Module.finrank K (VK3 K) = 44 := by
  have h := LinearMap.finrank_range_add_finrank_ker (a3ConstraintLM K)
  rw [LinearMap.range_eq_top.mpr (a3ConstraintLM_surjective K), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_matrix, Module.finrank_self] at h
  norm_num at h
  change Module.finrank K (LinearMap.ker (a3ConstraintLM K)) = 44
  omega

def cut3LM (K : Type*) [Field K] :
    Matrix (Fin 7) (Fin 7) K →ₗ[K] (Fin 4 → K) where
  toFun M := ![M 0 1, M 0 2, M 1 1, M 5 1]
  map_add' M N := by
    ext j
    fin_cases j <;> simp
  map_smul' c M := by
    ext j
    fin_cases j <;> simp

lemma cut3LM_eq_zero_iff (K : Type*) [Field K] (X : Matrix (Fin 7) (Fin 7) K) :
    cut3LM K X = 0 ↔
      X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 1 = 0 ∧ X 5 1 = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    have h3 := congr_fun h 3
    simp [cut3LM] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext j
    fin_cases j <;> simp [cut3LM, h0, h1, h2, h3]

/-- Direction of the `K₃` universal 40-flat. -/
def DK3 (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) :=
  VK3 K ⊓ LinearMap.ker (cut3LM K)

lemma mem_DK3_iff (K : Type*) [Field K] (X : Matrix (Fin 7) (Fin 7) K) :
    X ∈ DK3 K ↔
      X ∈ VK3 K ∧ X 0 1 = 0 ∧ X 0 2 = 0 ∧ X 1 1 = 0 ∧ X 5 1 = 0 := by
  rw [DK3, Submodule.mem_inf, LinearMap.mem_ker, cut3LM_eq_zero_iff]

/-- Base point of the `K₃` flat: `M₀₁ = 0`, `M₀₂ = M₁₁ = M₅₁ = 1`, and hence `M₂₀ = -1`. -/
def baseK3 (K : Type*) [Field K] : Matrix (Fin 7) (Fin 7) K :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 5 ∧ j = 1) then 1
    else if i = 2 ∧ j = 0 then -1
    else 0

lemma baseK3_mem_VK3 (K : Type*) [Field K] : baseK3 K ∈ VK3 K := by
  rw [mem_VK3_iff]
  simp [baseK3]

def flatK3 (K : Type*) [Field K] :
    AffineSubspace K (Matrix (Fin 7) (Fin 7) K) :=
  AffineSubspace.mk' (baseK3 K) (DK3 K)

lemma flatK3_subset_VK3 (K : Type*) [Field K] :
    ((flatK3 K : Set (Matrix (Fin 7) (Fin 7) K)) ⊆
      ((VK3 K) : Set (Matrix (Fin 7) (Fin 7) K))) := by
  intro A hA
  have hA' : A - baseK3 K ∈ DK3 K := by
    simpa [flatK3] using hA
  have hdiff : A - baseK3 K ∈ VK3 K := ((mem_DK3_iff K _).mp hA').1
  have hbase : baseK3 K ∈ VK3 K := baseK3_mem_VK3 K
  have hsum : (A - baseK3 K) + baseK3 K = A := by abel
  rw [← hsum]
  exact (VK3 K).add_mem hdiff hbase

lemma mem_flatK3_iff (K : Type*) [Field K] (A : Matrix (Fin 7) (Fin 7) K) :
    A ∈ flatK3 K ↔
      A ∈ VK3 K ∧ A 0 1 = 0 ∧ A 0 2 = 1 ∧ A 1 1 = 1 ∧ A 5 1 = 1 := by
  constructor
  · intro hA
    have hVK : A ∈ VK3 K := flatK3_subset_VK3 K hA
    have hA' : A - baseK3 K ∈ DK3 K := by
      simpa [flatK3] using hA
    obtain ⟨_, h01, h02, h11, h51⟩ := (mem_DK3_iff K _).mp hA'
    refine ⟨hVK, ?_, ?_, ?_, ?_⟩
    · simpa [baseK3, Matrix.sub_apply] using h01
    · have h : A 0 2 - 1 = 0 := by simpa [baseK3, Matrix.sub_apply] using h02
      exact sub_eq_zero.mp h
    · have h : A 1 1 - 1 = 0 := by simpa [baseK3, Matrix.sub_apply] using h11
      exact sub_eq_zero.mp h
    · have h : A 5 1 - 1 = 0 := by simpa [baseK3, Matrix.sub_apply] using h51
      exact sub_eq_zero.mp h
  · rintro ⟨hVK, h01, h02, h11, h51⟩
    have hbase : baseK3 K ∈ VK3 K := baseK3_mem_VK3 K
    have hdiff : A - baseK3 K ∈ DK3 K := by
      rw [mem_DK3_iff]
      refine ⟨(VK3 K).sub_mem hVK hbase, ?_, ?_, ?_, ?_⟩ <;>
        simp [baseK3, Matrix.sub_apply, h01, h02, h11, h51]
    simpa [flatK3] using hdiff

/-- Restriction of the `K₃` four-entry extraction to `V_{K₃}`. -/
def cut3V (K : Type*) [Field K] :
    VK3 K →ₗ[K] (Fin 4 → K) :=
  (cut3LM K).comp (VK3 K).subtype

lemma cut3V_surjective (K : Type*) [Field K] :
    Function.Surjective (cut3V K) := by
  intro a
  classical
  let M : Matrix (Fin 7) (Fin 7) K :=
    Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then a 0
      else if i = 0 ∧ j = 2 then a 1
      else if i = 1 ∧ j = 1 then a 2
      else if i = 5 ∧ j = 1 then a 3
      else if i = 2 ∧ j = 0 then -a 3
      else 0
  have hM : M ∈ VK3 K := by
    rw [mem_VK3_iff]
    simp [M]
  refine ⟨⟨M, hM⟩, ?_⟩
  ext j
  fin_cases j <;> simp [cut3V, cut3LM, M]

lemma DK3_eq_map_ker_cut3V (K : Type*) [Field K] :
    DK3 K = (LinearMap.ker (cut3V K)).map (VK3 K).subtype := by
  ext X
  constructor
  · intro hX
    have hX' := (mem_DK3_iff K X).mp hX
    have hker : cut3V K ⟨X, hX'.1⟩ = 0 := by
      apply (cut3LM_eq_zero_iff K X).mpr
      exact ⟨hX'.2.1, hX'.2.2.1, hX'.2.2.2.1, hX'.2.2.2.2⟩
    exact Submodule.mem_map.mpr ⟨⟨X, hX'.1⟩, by simpa using hker, rfl⟩
  · intro hX
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hX
    have hv' : cut3LM K (v : Matrix (Fin 7) (Fin 7) K) = 0 := by
      simpa [cut3V] using hv
    rw [mem_DK3_iff]
    refine ⟨v.2, ?_, ?_, ?_, ?_⟩
    exact (cut3LM_eq_zero_iff K _).mp hv' |>.1
    exact (cut3LM_eq_zero_iff K _).mp hv' |>.2.1
    exact (cut3LM_eq_zero_iff K _).mp hv' |>.2.2.1
    exact (cut3LM_eq_zero_iff K _).mp hv' |>.2.2.2

lemma finrank_ker_cut3V (K : Type*) [Field K] :
    Module.finrank K (LinearMap.ker (cut3V K)) = 40 := by
  have h := LinearMap.finrank_range_add_finrank_ker (cut3V K)
  rw [LinearMap.range_eq_top.mpr (cut3V_surjective K), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [finrank_VK3] at h
  omega

lemma finrank_DK3 (K : Type*) [Field K] :
    Module.finrank K (DK3 K) = 40 := by
  rw [DK3_eq_map_ker_cut3V, Submodule.finrank_map_subtype_eq]
  exact finrank_ker_cut3V K

lemma flatK3_finrank_direction (K : Type*) [Field K] :
    Module.finrank K (flatK3 K).direction = 40 := by
  rw [flatK3, AffineSubspace.direction_mk']
  exact finrank_DK3 K

def rows3K : Fin 3 → Fin 7 := ![0, 1, 2]

lemma det_three_submatrix_ne_zero_K3 (K : Type*) [Field K]
    {A : Matrix (Fin 7) (Fin 7) K} (hA : A ∈ flatK3 K) :
    (A.submatrix rows3K cols3).det ≠ 0 := by
  obtain ⟨hVK, h01, h02, h11, h51⟩ := (mem_flatK3_iff K A).mp hA
  obtain ⟨h00, h10, _, h20, _⟩ := (mem_VK3_iff K A).mp hVK
  have h20' : A 2 0 = -1 := by
    have h : A 2 0 + 1 = 0 := by simpa [h51] using h20
    exact eq_neg_of_add_eq_zero_left h
  have hdet : (A.submatrix rows3K cols3).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix, rows3K, cols3, h00, h10, h01, h02, h11, h20']
  rw [hdet]
  simp

lemma rank_ge_three_of_mem_flatK3 (K : Type*) [Field K]
    {A : Matrix (Fin 7) (Fin 7) K} (hA : A ∈ flatK3 K) :
    3 ≤ A.rank := by
  have hdet := det_three_submatrix_ne_zero_K3 K hA
  have hrank_sub : (A.submatrix rows3K cols3).rank = 3 := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle : (A.submatrix rows3K cols3).rank ≤ A.rank :=
    Matrix.rank_submatrix_le_of_finite_width A rows3K cols3
  omega

/-- Lemma `lem:lower` for `A₃`: over every field, `V_{K₃}` contains a `40`-dimensional
affine subspace on which every matrix has rank at least three. -/
theorem lem_lower_K3 (K : Type*) [Field K] :
    HasAvoidingFlat K (VK3 K) 40 := by
  refine ⟨flatK3 K, flatK3_subset_VK3 K, flatK3_finrank_direction K, ?_⟩
  intro A hA
  exact rank_ge_three_of_mem_flatK3 K hA

/-- The `m(A₃) ≥ 40` lower bound. -/
theorem m_ge_40_K3 (K : Type*) [Field K] : MGE K (VK3 K) 40 :=
  lem_lower_K3 K

/-! ## Kernel block and border dimensions -/

def border4LM (K : Type*) [Field K] :
    Matrix (Fin 7) (Fin 7) K →ₗ[K] (Fin 7 × Fin 4 → K) where
  toFun M q := M q.1 ⟨q.2.1 + 3, by omega⟩
  map_add' M N := by
    ext q
    simp
  map_smul' c M := by
    ext q
    simp

/-- The `K₄` block consists of matrices in `V_{K₄}` whose columns `3,...,6` vanish. -/
def K4Block (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) :=
  VK4 (K := K) ⊓ LinearMap.ker (border4LM K)

def border4V (K : Type*) [Field K] :
    VK4 (K := K) →ₗ[K] (Fin 7 × Fin 4 → K) :=
  (border4LM K).comp (VK4 (K := K)).subtype

lemma border4V_surjective (K : Type*) [Field K] :
    Function.Surjective (border4V K) := by
  intro v
  classical
  let M : Matrix (Fin 7) (Fin 7) K :=
    Matrix.of fun i j =>
      if h : 3 ≤ j.1 then v (i, ⟨j.1 - 3, by omega⟩) else 0
  have hM : M ∈ VK4 (K := K) := by
    rw [mem_VK4_iff]
    simp [M]
  refine ⟨⟨M, hM⟩, ?_⟩
  ext q
  simp [border4V, border4LM, M]

lemma K4Block_eq_map_ker_border4V (K : Type*) [Field K] :
    K4Block K = (LinearMap.ker (border4V K)).map (VK4 (K := K)).subtype := by
  ext X
  constructor
  · intro hX
    have hX' : X ∈ VK4 ∧ border4LM K X = 0 := by
      simpa [K4Block, Submodule.mem_inf, LinearMap.mem_ker] using hX
    refine Submodule.mem_map.mpr ⟨⟨X, hX'.1⟩, ?_, rfl⟩
    simpa [border4V] using hX'.2
  · intro hX
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hX
    have hv' : border4LM K (v : Matrix (Fin 7) (Fin 7) K) = 0 := by
      simpa [border4V] using hv
    simpa [K4Block, Submodule.mem_inf, LinearMap.mem_ker] using And.intro v.2 hv'

lemma finrank_ker_border4V (K : Type*) [Field K] :
    Module.finrank K (LinearMap.ker (border4V K)) = 16 := by
  have h := LinearMap.finrank_range_add_finrank_ker (border4V K)
  rw [LinearMap.range_eq_top.mpr (border4V_surjective K), finrank_top,
    Module.finrank_fintype_fun_eq_card] at h
  simp [Fintype.card_prod, Fintype.card_fin] at h
  rw [finrank_VK4] at h
  omega

/-- The stated dimension `dim K₄ = 16` of Definition 1.4. -/
lemma finrank_K4Block (K : Type*) [Field K] :
    Module.finrank K (K4Block K) = 16 := by
  rw [K4Block_eq_map_ker_border4V, Submodule.finrank_map_subtype_eq]
  exact finrank_ker_border4V K

def border3LM (K : Type*) [Field K] :
    Matrix (Fin 7) (Fin 7) K →ₗ[K] (Fin 7 × Fin 3 → K) where
  toFun M q := M q.1 ⟨q.2.1 + 4, by omega⟩
  map_add' M N := by
    ext q
    simp
  map_smul' c M := by
    ext q
    simp

/-- The `K₃` block consists of adapted matrices in `V_{K₃}` whose border columns `4,5,6`
vanish. -/
def K3Block (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) :=
  VK3 K ⊓ LinearMap.ker (border3LM K)

def border3V (K : Type*) [Field K] :
    VK3 K →ₗ[K] (Fin 7 × Fin 3 → K) :=
  (border3LM K).comp (VK3 K).subtype

lemma border3V_surjective (K : Type*) [Field K] :
    Function.Surjective (border3V K) := by
  intro v
  classical
  let M : Matrix (Fin 7) (Fin 7) K :=
    Matrix.of fun i j =>
      if h : 4 ≤ j.1 then v (i, ⟨j.1 - 4, by omega⟩) else 0
  have hM : M ∈ VK3 K := by
    rw [mem_VK3_iff]
    simp [M]
  refine ⟨⟨M, hM⟩, ?_⟩
  ext q
  simp [border3V, border3LM, M]

lemma K3Block_eq_map_ker_border3V (K : Type*) [Field K] :
    K3Block K = (LinearMap.ker (border3V K)).map (VK3 K).subtype := by
  ext X
  constructor
  · intro hX
    have hX' : X ∈ VK3 K ∧ border3LM K X = 0 := by
      simpa [K3Block, Submodule.mem_inf, LinearMap.mem_ker] using hX
    refine Submodule.mem_map.mpr ⟨⟨X, hX'.1⟩, ?_, rfl⟩
    simpa [border3V] using hX'.2
  · intro hX
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hX
    have hv' : border3LM K (v : Matrix (Fin 7) (Fin 7) K) = 0 := by
      simpa [border3V] using hv
    simpa [K3Block, Submodule.mem_inf, LinearMap.mem_ker] using And.intro v.2 hv'

lemma finrank_ker_border3V (K : Type*) [Field K] :
    Module.finrank K (LinearMap.ker (border3V K)) = 23 := by
  have h := LinearMap.finrank_range_add_finrank_ker (border3V K)
  rw [LinearMap.range_eq_top.mpr (border3V_surjective K), finrank_top,
    Module.finrank_fintype_fun_eq_card] at h
  simp [Fintype.card_prod, Fintype.card_fin] at h
  rw [finrank_VK3] at h
  omega

/-- The stated dimension `dim K₃ = 23` of Definition 1.4. -/
lemma finrank_K3Block (K : Type*) [Field K] :
    Module.finrank K (K3Block K) = 23 := by
  rw [K3Block_eq_map_ker_border3V, Submodule.finrank_map_subtype_eq]
  exact finrank_ker_border3V K

/-- The combined statement of Lemma `lem:lower`: both kernel spaces `V_{K₃}` and `V_{K₄}`
contain affine subspaces of dimension `40` with every matrix of rank at least three. -/
theorem lem_lower (K : Type*) [Field K] :
    HasAvoidingFlat K (VK3 K) 40 ∧ HasAvoidingFlat K (VK4 (K := K)) 40 :=
  ⟨lem_lower_K3 K, lem_lower_K4 K⟩

end Zpd.A4Lower


#print axioms Zpd.A4Lower.lem_lower
#print axioms Zpd.A4Lower.lem_lower_K4
#print axioms Zpd.A4Lower.lem_lower_K3
#print axioms Zpd.A4Lower.m_ge_40_K4
#print axioms Zpd.A4Lower.m_ge_40_K3
#print axioms Zpd.A4Lower.finrank_VK4
#print axioms Zpd.A4Lower.finrank_VK3
#print axioms Zpd.A4Lower.finrank_K4Block
#print axioms Zpd.A4Lower.finrank_K3Block
