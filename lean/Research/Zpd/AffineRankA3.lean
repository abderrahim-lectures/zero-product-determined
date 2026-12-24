import Mathlib

/-!
# Affine rank avoidance for the model algebra A3

Self-contained formalization of the model algebra `A3` of
`papers/zpd-affine-rank-a4.tex` (Definition 1.1 and Definition 1.3), its
multiplication kernel in adapted coordinates, the explicit `40`-dimensional
rank-avoiding affine flat of Lemma `lem:lower`, and the general affine-fibre
criterion of Lemma `lem:affine-fibre`.

The algebra is presented by its structure constants in the adapted bases of
Definition 1.3: the left basis is `e,v,w,u,x,y,z` and the right basis is
`e,v,w,y,u,x,z`.
-/

open Matrix
open scoped BigOperators

namespace ZpdAffineA3

/-- `7 x 7` matrices over `K`. -/
abbrev Mat7 (K : Type*) := Matrix (Fin 7) (Fin 7) K

/-- `7 x 4` matrices over `K` (the `K3` block). -/
abbrev Mat74 (K : Type*) := Matrix (Fin 7) (Fin 4) K

variable {K : Type*} [Field K]

/-- Expand a sum over `Fin 7` into its seven terms. -/
lemma sum_fin7 {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  repeat rw [Fin.sum_univ_succ]
  simp [add_assoc]

/-- Structure constants of the model algebra `A3` in the adapted bases of
Definition 1.3.  Rows index the left factor in the order `e,v,w,u,x,y,z`;
columns index the right factor in the order `e,v,w,y,u,x,z`; `k` is the
output basis vector in the order `e,v,w,u,x,y,z`.

The eight nonzero products are
`e*e=e`, `v*e=v`, `w*e=w`, `u*e=u`, `y*v=w`, `z*v=u`, `x*w=u`, `x*y=z`. -/
def cA3 (i j k : Fin 7) : K :=
  if (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨
      (i = 2 ∧ j = 0 ∧ k = 2) ∨ (i = 3 ∧ j = 0 ∧ k = 3) ∨
      (i = 5 ∧ j = 1 ∧ k = 2) ∨ (i = 6 ∧ j = 1 ∧ k = 3) ∨
      (i = 4 ∧ j = 2 ∧ k = 3) ∨ (i = 4 ∧ j = 3 ∧ k = 6)
    then 1 else 0

/-- Multiplication map `μ_A3` on matrices, using the adapted bases: a matrix
`M` represents the tensor `∑ M i j • (left_i ⊗ right_j)` and is mapped to
`∑ M i j • cA3 i j` in `K^7`. -/
noncomputable def tensorMulA3 : Mat7 K →ₗ[K] (Fin 7 → K) where
  toFun M k := ∑ i : Fin 7, ∑ j : Fin 7, M i j * cA3 i j k
  map_add' M N := by
    funext k
    simp only [Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a M := by
    funext k
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The multiplication kernel `ker μ_A3` in adapted coordinates. -/
noncomputable def kerA3 : Submodule K (Mat7 K) := LinearMap.ker (tensorMulA3 (K := K))

lemma tensorMulA3_apply_zero (M : Mat7 K) :
    tensorMulA3 M 0 = M 0 0 := by
  simp [tensorMulA3, sum_fin7, cA3]

lemma tensorMulA3_apply_one (M : Mat7 K) :
    tensorMulA3 M 1 = M 1 0 := by
  simp [tensorMulA3, sum_fin7, cA3]

lemma tensorMulA3_apply_two (M : Mat7 K) :
    tensorMulA3 M 2 = M 2 0 + M 5 1 := by
  simp [tensorMulA3, sum_fin7, cA3]

lemma tensorMulA3_apply_three (M : Mat7 K) :
    tensorMulA3 M 3 = M 3 0 + M 4 2 + M 6 1 := by
  simp [tensorMulA3, sum_fin7, cA3]

lemma tensorMulA3_apply_four (M : Mat7 K) :
    tensorMulA3 M 4 = 0 := by
  simp [tensorMulA3, sum_fin7, cA3]

lemma tensorMulA3_apply_five (M : Mat7 K) :
    tensorMulA3 M 5 = 0 := by
  simp [tensorMulA3, sum_fin7, cA3]

lemma tensorMulA3_apply_six (M : Mat7 K) :
    tensorMulA3 M 6 = M 4 3 := by
  simp [tensorMulA3, sum_fin7, cA3]

/-- Explicit kernel equations (1.3) of the paper. -/
theorem mem_kerA3_iff (M : Mat7 K) :
    M ∈ kerA3 (K := K) ↔
      M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 4 3 = 0 ∧
        M 2 0 + M 5 1 = 0 ∧ M 3 0 + M 4 2 + M 6 1 = 0 := by
  constructor
  · intro h
    have h0 : tensorMulA3 M = 0 := h
    have hz0 := congrFun h0 0
    have hz1 := congrFun h0 1
    have hz2 := congrFun h0 2
    have hz3 := congrFun h0 3
    have hz6 := congrFun h0 6
    simp only [Pi.zero_apply] at hz0 hz1 hz2 hz3 hz6
    rw [tensorMulA3_apply_zero] at hz0
    rw [tensorMulA3_apply_one] at hz1
    rw [tensorMulA3_apply_two] at hz2
    rw [tensorMulA3_apply_three] at hz3
    rw [tensorMulA3_apply_six] at hz6
    exact ⟨hz0, hz1, hz6, hz2, hz3⟩
  · rintro ⟨h00, h10, h43, h20, h30⟩
    funext k
    fin_cases k <;>
      simp [tensorMulA3, sum_fin7, cA3, h00, h10, h43, h20, h30]

/-! ## Dimension of the A3 kernel -/

lemma sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  repeat rw [Fin.sum_univ_succ]
  simp [add_assoc]

/-- The five independent linear functionals cutting out `ker A3`: the
coordinates `M₀₀`, `M₁₀`, `M₂₀+M₅₁`, `M₃₀+M₄₂+M₆₁`, `M₄₃`. -/
noncomputable def toCoeffs : Mat7 K →ₗ[K] (Fin 5 → K) where
  toFun M :=
    ![M 0 0, M 1 0, M 2 0 + M 5 1, M 3 0 + M 4 2 + M 6 1, M 4 3]
  map_add' M N := by
    funext t
    fin_cases t <;> simp <;> ring
  map_smul' a M := by
    funext t
    fin_cases t <;> simp <;> ring

/-- Elementary matrix unit. -/
def matE (i j : Fin 7) : Mat7 K := fun r c => if r = i ∧ c = j then (1 : K) else 0

/-- The five matrix units `E₀₀, E₁₀, E₂₀, E₃₀, E₄₃`. -/
noncomputable def basisMat : Fin 5 → Mat7 K :=
  ![matE (K := K) 0 0, matE 1 0, matE 2 0, matE 3 0, matE 4 3]

/-- The section of `toCoeffs` given by the five matrix units. -/
noncomputable def fromCoeffs : (Fin 5 → K) →ₗ[K] Mat7 K where
  toFun a := ∑ t : Fin 5, a t • basisMat t
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]

lemma toCoeffs_fromCoeffs (a : Fin 5 → K) : toCoeffs (fromCoeffs a) = a := by
  funext t
  fin_cases t <;>
    simp [toCoeffs, fromCoeffs, basisMat, matE, sum_fin5]

lemma toCoeffs_surjective : Function.Surjective (toCoeffs (K := K)) :=
  fun b => ⟨fromCoeffs b, toCoeffs_fromCoeffs b⟩

lemma mem_ker_toCoeffs_iff (M : Mat7 K) :
    M ∈ LinearMap.ker (toCoeffs (K := K)) ↔ M ∈ kerA3 (K := K) := by
  rw [LinearMap.mem_ker, mem_kerA3_iff]
  constructor
  · intro h
    have h0 : M 0 0 = 0 := by simpa [toCoeffs] using congrFun h 0
    have h1 : M 1 0 = 0 := by simpa [toCoeffs] using congrFun h 1
    have h2 : M 2 0 + M 5 1 = 0 := by simpa [toCoeffs] using congrFun h 2
    have h3 : M 3 0 + M 4 2 + M 6 1 = 0 := by simpa [toCoeffs] using congrFun h 3
    have h4 : M 4 3 = 0 := by simpa [toCoeffs] using congrFun h 4
    exact ⟨h0, h1, h4, h2, h3⟩
  · rintro ⟨h00, h10, h43, h20, h30⟩
    funext t
    fin_cases t <;> simp [toCoeffs, h00, h10, h43, h20, h30]

lemma finrank_Mat7 : Module.finrank K (Mat7 K) = 49 := by
  simp [Mat7, Module.finrank_matrix]

/-- The kernel block `K3` has dimension `23`, and the full A3 multiplication
kernel has dimension `44 = 49 - 5`. -/
theorem finrank_kerA3 : Module.finrank K (kerA3 (K := K)) = 44 := by
  have hsurj : LinearMap.range (toCoeffs (K := K)) = ⊤ :=
    LinearMap.range_eq_top.mpr (toCoeffs_surjective (K := K))
  have hrn := LinearMap.finrank_range_add_finrank_ker (toCoeffs (K := K))
  rw [hsurj] at hrn
  rw [finrank_top (R := K)] at hrn
  rw [Module.finrank_fin_fun K] at hrn
  have hker_sub : LinearMap.ker (toCoeffs (K := K)) = kerA3 (K := K) :=
    Submodule.ext (fun M => mem_ker_toCoeffs_iff (K := K) M)
  rw [hker_sub, finrank_Mat7 (K := K)] at hrn
  norm_num at hrn ⊢
  omega

/-! ## The kernel block `K3 ⊆ M_{7×4}(K)` -/

/-- Elementary matrix unit in `M_{7×4}(K)`. -/
def matE74 (i : Fin 7) (j : Fin 4) : Mat74 K :=
  fun r c => if r = i ∧ c = j then (1 : K) else 0

/-- The five independent functionals cutting out `K3` in `M_{7×4}(K)`. -/
noncomputable def toCoeffsK3 : Mat74 K →ₗ[K] (Fin 5 → K) where
  toFun M :=
    ![M 0 0, M 1 0, M 2 0 + M 5 1, M 3 0 + M 4 2 + M 6 1, M 4 3]
  map_add' M N := by
    funext t
    fin_cases t <;> simp <;> ring
  map_smul' a M := by
    funext t
    fin_cases t <;> simp <;> ring

/-- The five matrix units giving a section of `toCoeffsK3`. -/
noncomputable def basisMatK3 : Fin 5 → Mat74 K :=
  ![matE74 (K := K) 0 0, matE74 1 0, matE74 2 0, matE74 3 0, matE74 4 3]

noncomputable def fromCoeffsK3 : (Fin 5 → K) →ₗ[K] Mat74 K where
  toFun a := ∑ t : Fin 5, a t • basisMatK3 t
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]

lemma toCoeffsK3_fromCoeffsK3 (a : Fin 5 → K) :
    toCoeffsK3 (fromCoeffsK3 a) = a := by
  funext t
  fin_cases t <;>
    simp [toCoeffsK3, fromCoeffsK3, basisMatK3, matE74, sum_fin5]

lemma toCoeffsK3_surjective : Function.Surjective (toCoeffsK3 (K := K)) :=
  fun b => ⟨fromCoeffsK3 b, toCoeffsK3_fromCoeffsK3 b⟩

/-- The kernel block `K3` of Definition 1.3 inside `M_{7×4}(K)`. -/
noncomputable def kerK3 : Submodule K (Mat74 K) :=
  LinearMap.ker (toCoeffsK3 (K := K))

theorem finrank_kerK3 : Module.finrank K (kerK3 (K := K)) = 23 := by
  have hsurj : LinearMap.range (toCoeffsK3 (K := K)) = ⊤ :=
    LinearMap.range_eq_top.mpr (toCoeffsK3_surjective (K := K))
  have hrn := LinearMap.finrank_range_add_finrank_ker (toCoeffsK3 (K := K))
  rw [hsurj] at hrn
  rw [finrank_top (R := K)] at hrn
  rw [Module.finrank_fin_fun K] at hrn
  have hmat : Module.finrank K (Mat74 K) = 28 := by
    simp [Mat74, Module.finrank_matrix]
  rw [hmat] at hrn
  norm_num at hrn
  change Module.finrank K (LinearMap.ker (toCoeffsK3 (K := K))) = 23
  omega

/-! ## Affine subspaces and the affine rank-avoidance value -/

/-- An affine subspace of a `K`-vector space, presented by a base point and a
direction submodule. -/
structure AffineFlat (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  base : V
  dir : Submodule K V

namespace AffineFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The carrier of an affine subspace `base + dir`. -/
def carrier (S : AffineFlat K V) : Set V := {x | x - S.base ∈ S.dir}

/-- The affine dimension, i.e. the dimension of the direction. -/
noncomputable def dim (S : AffineFlat K V) : ℕ := Module.finrank K S.dir

end AffineFlat

/-- `m(V)` for a matrix subspace `V ⊆ M₇(K)`: the maximal affine dimension of
an affine subspace of `V` on which every matrix has rank at least `3`. -/
noncomputable def mValue (V : Submodule K (Mat7 K)) : ℕ :=
  sSup {d : ℕ | ∃ S : AffineFlat K (Mat7 K), S.dim = d ∧
    (∀ x ∈ S.carrier, x ∈ V) ∧ (∀ x ∈ S.carrier, 3 ≤ Matrix.rank x)}

/-! ## The explicit 40-dimensional flat in `ker A3` -/

lemma sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  repeat rw [Fin.sum_univ_succ]
  simp [add_assoc]

/-- The nine independent linear functionals cutting out the direction of the
universal 40-flat: the five kernel equations together with
`M₀₁ = M₀₂ = M₁₁ = M₅₁ = 0`. -/
noncomputable def toCoeffs9 : Mat7 K →ₗ[K] (Fin 9 → K) where
  toFun M :=
    ![M 0 0, M 1 0, M 2 0 + M 5 1, M 3 0 + M 4 2 + M 6 1, M 4 3,
      M 0 1, M 0 2, M 1 1, M 5 1]
  map_add' M N := by
    funext t
    fin_cases t <;> simp <;> ring
  map_smul' a M := by
    funext t
    fin_cases t <;> simp <;> ring

/-- The nine matrix columns giving a section of `toCoeffs9`. -/
noncomputable def basisMat9 : Fin 9 → Mat7 K :=
  ![matE (K := K) 0 0, matE 1 0, matE 2 0, matE 3 0, matE 4 3,
    matE 0 1, matE 0 2, matE 1 1, matE 5 1 - matE 2 0]

/-- Section of `toCoeffs9`. -/
noncomputable def fromCoeffs9 : (Fin 9 → K) →ₗ[K] Mat7 K where
  toFun a := ∑ t : Fin 9, a t • basisMat9 t
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]

lemma toCoeffs9_fromCoeffs9 (a : Fin 9 → K) :
    toCoeffs9 (fromCoeffs9 a) = a := by
  funext t
  fin_cases t <;>
    simp [toCoeffs9, fromCoeffs9, basisMat9, matE, sum_fin9] <;> ring

lemma toCoeffs9_surjective : Function.Surjective (toCoeffs9 (K := K)) :=
  fun b => ⟨fromCoeffs9 b, toCoeffs9_fromCoeffs9 b⟩

/-- Direction of the universal 40-flat in `ker A3`. -/
noncomputable def flatDir : Submodule K (Mat7 K) :=
  LinearMap.ker (toCoeffs9 (K := K))

lemma finrank_flatDir : Module.finrank K (flatDir (K := K)) = 40 := by
  have hsurj : LinearMap.range (toCoeffs9 (K := K)) = ⊤ :=
    LinearMap.range_eq_top.mpr (toCoeffs9_surjective (K := K))
  have hrn := LinearMap.finrank_range_add_finrank_ker (toCoeffs9 (K := K))
  rw [hsurj] at hrn
  rw [finrank_top (R := K)] at hrn
  rw [Module.finrank_fin_fun K] at hrn
  rw [finrank_Mat7 (K := K)] at hrn
  norm_num at hrn
  change Module.finrank K (LinearMap.ker (toCoeffs9 (K := K))) = 40
  omega

lemma flatDir_le_kerA3 : flatDir (K := K) ≤ kerA3 (K := K) := by
  intro M hM
  rw [flatDir, LinearMap.mem_ker] at hM
  rw [mem_kerA3_iff]
  have h0 : M 0 0 = 0 := by simpa [toCoeffs9] using congrFun hM 0
  have h1 : M 1 0 = 0 := by simpa [toCoeffs9] using congrFun hM 1
  have h2 : M 2 0 + M 5 1 = 0 := by simpa [toCoeffs9] using congrFun hM 2
  have h3 : M 3 0 + M 4 2 + M 6 1 = 0 := by simpa [toCoeffs9] using congrFun hM 3
  have h4 : M 4 3 = 0 := by simpa [toCoeffs9] using congrFun hM 4
  exact ⟨h0, h1, h4, h2, h3⟩

/-- Base point of the universal 40-flat: `M₀₂ = M₁₁ = M₅₁ = 1`, `M₂₀ = -1`. -/
noncomputable def pFlat : Mat7 K :=
  matE (K := K) 0 2 + matE 1 1 + matE 5 1 - matE 2 0

lemma pFlat_mem_kerA3 : pFlat (K := K) ∈ kerA3 (K := K) := by
  rw [mem_kerA3_iff]
  simp [pFlat, matE]

/-- The universal 40-flat `S = pFlat + flatDir`. -/
noncomputable def universalFlat : AffineFlat K (Mat7 K) :=
  ⟨pFlat, flatDir⟩

lemma universalFlat_dim : (universalFlat (K := K)).dim = 40 := finrank_flatDir

lemma universalFlat_mem_kerA3 :
    ∀ x ∈ (universalFlat (K := K)).carrier, x ∈ kerA3 (K := K) := by
  intro x hx
  have hx' : x - pFlat ∈ flatDir (K := K) := hx
  have hmem : x - pFlat ∈ kerA3 (K := K) := flatDir_le_kerA3 hx'
  have hp : pFlat (K := K) ∈ kerA3 (K := K) := pFlat_mem_kerA3
  have hx_eq : x = pFlat + (x - pFlat) := by abel
  rw [hx_eq]
  exact (kerA3 (K := K)).add_mem hp hmem

/-- Every member of the universal 40-flat has rank at least `3`, because its
top-left `3 × 3` block has determinant `1`. -/
lemma universalFlat_rank :
    ∀ x ∈ (universalFlat (K := K)).carrier, 3 ≤ Matrix.rank x := by
  intro x hx
  set p : Mat7 K := pFlat (K := K)
  have hx' : x - p ∈ flatDir (K := K) := hx
  have hto : toCoeffs9 (x - p) = 0 := hx'
  have e0 : (x - p) 0 0 = 0 := by simpa [toCoeffs9] using congrFun hto 0
  have e1 : (x - p) 1 0 = 0 := by simpa [toCoeffs9] using congrFun hto 1
  have e2 : (x - p) 2 0 + (x - p) 5 1 = 0 := by
    simpa [toCoeffs9] using congrFun hto 2
  have e4 : (x - p) 4 3 = 0 := by simpa [toCoeffs9] using congrFun hto 4
  have e5 : (x - p) 0 1 = 0 := by simpa [toCoeffs9] using congrFun hto 5
  have e6 : (x - p) 0 2 = 0 := by simpa [toCoeffs9] using congrFun hto 6
  have e7 : (x - p) 1 1 = 0 := by simpa [toCoeffs9] using congrFun hto 7
  have e8 : (x - p) 5 1 = 0 := by simpa [toCoeffs9] using congrFun hto 8
  have hx00 : x 0 0 = 0 := by
    have h := e0
    simp [Matrix.sub_apply, p, pFlat, matE] at h
    exact h
  have hx10 : x 1 0 = 0 := by
    have h := e1
    simp [Matrix.sub_apply, p, pFlat, matE] at h
    exact h
  have hx01 : x 0 1 = 0 := by
    have h := e5
    simp [Matrix.sub_apply, p, pFlat, matE] at h
    exact h
  have hx02 : x 0 2 = 1 := by
    have h := e6
    simp [Matrix.sub_apply, p, pFlat, matE] at h
    exact sub_eq_zero.mp h
  have hx11 : x 1 1 = 1 := by
    have h := e7
    simp [Matrix.sub_apply, p, pFlat, matE] at h
    exact sub_eq_zero.mp h
  have hx51 : x 5 1 = 1 := by
    have h := e8
    simp [Matrix.sub_apply, p, pFlat, matE] at h
    exact sub_eq_zero.mp h
  have hx20 : x 2 0 = -1 := by
    have h := e2
    simp [Matrix.sub_apply, p, pFlat, matE, hx51] at h
    exact eq_neg_iff_add_eq_zero.mpr h
  let r : Fin 3 → Fin 7 := ![0, 1, 2]
  let c : Fin 3 → Fin 7 := ![0, 1, 2]
  have hdet : (x.submatrix r c).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix, r, c, hx00, hx01, hx02, hx10, hx11, hx20] <;> ring
  have hne : (x.submatrix r c).det ≠ 0 := by
    rw [hdet]
    norm_num
  have hrank_sub : (x.submatrix r c).rank = 3 := by
    simpa using Matrix.rank_of_det_ne_zero hne
  have hle : (x.submatrix r c).rank ≤ x.rank :=
    Matrix.rank_submatrix_le_of_finite_width (A := x) r c
  omega

/-- Lemma `lem:lower` for `A3`: over every field `K`, `ker μ_A3` contains an
affine subspace of dimension `40` on which every matrix has rank at least `3`. -/
theorem lem_lower_a3 : 40 ≤ mValue (K := K) (kerA3 (K := K)) := by
  unfold mValue
  refine le_csSup ?_ ⟨universalFlat (K := K), universalFlat_dim,
    universalFlat_mem_kerA3, universalFlat_rank⟩
  refine ⟨49, ?_⟩
  rintro d ⟨S, hdim, hS, hrank⟩
  rw [← hdim]
  calc Module.finrank K S.dir ≤ Module.finrank K (Mat7 K) := Submodule.finrank_le S.dir
    _ = 49 := finrank_Mat7

/-- A coarse upper bound: the affine rank-avoidance value is at most the
dimension `44` of the kernel. -/
theorem mValue_kerA3_le_44 : mValue (K := K) (kerA3 (K := K)) ≤ 44 := by
  unfold mValue
  refine csSup_le ?_ ?_
  · exact ⟨40, universalFlat (K := K), universalFlat_dim,
      universalFlat_mem_kerA3, universalFlat_rank⟩
  · rintro d ⟨S, hdim, hS, _⟩
    rw [← hdim]
    have hbase : S.base ∈ S.carrier := by
      simp [AffineFlat.carrier]
    have hbase_mem : S.base ∈ kerA3 (K := K) := hS S.base hbase
    have hdir_le : S.dir ≤ kerA3 (K := K) := by
      intro d hd
      have hbd : S.base + d ∈ S.carrier := by
        show S.base + d - S.base ∈ S.dir
        simpa using hd
      have hmem := hS (S.base + d) hbd
      have hsub := (kerA3 (K := K)).sub_mem hmem hbase_mem
      simpa using hsub
    calc Module.finrank K S.dir ≤ Module.finrank K (kerA3 (K := K)) :=
          Submodule.finrank_mono hdir_le
      _ = 44 := finrank_kerA3

/-- Lemma `lem:affine-fibre` in its general linear-algebra form: for a
surjective linear map `π : V → K^c`, a set `X` containing `0`, and `b ∈ K^c`,
the fibre `{v | π v = b}` avoids `X` iff `b ≠ 0` and `b` is not in `π '' X`. -/
theorem lem_affine_fibre {V : Type*} [AddCommGroup V] [Module K V]
    (c : ℕ) (π : V →ₗ[K] (Fin c → K)) (hπ : Function.Surjective π)
    (X : Set V) (hX0 : (0 : V) ∈ X) (b : Fin c → K) :
    {v : V | π v = b} ∩ X = ∅ ↔ b ≠ 0 ∧ b ∉ π '' X := by
  constructor
  · intro h
    constructor
    · intro hb
      have hmem : (0 : V) ∈ {v : V | π v = b} ∩ X := by
        refine ⟨?_, hX0⟩
        simp [hb]
      rw [h] at hmem
      simp at hmem
    · rintro ⟨x, hxX, hxb⟩
      have hmem : x ∈ {v : V | π v = b} ∩ X := ⟨hxb, hxX⟩
      rw [h] at hmem
      simp at hmem
  · rintro ⟨hb0, hbX⟩
    ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hvπ, hvX⟩
    exact hbX ⟨v, hvX, hvπ⟩

/-- Specialization of `lem_affine_fibre` to the `A3` multiplication kernel and
the rank-`≤ 2` locus `R_{≤2}(A3)`. -/
theorem lem_affine_fibre_a3 (c : ℕ)
    (π : kerA3 (K := K) →ₗ[K] (Fin c → K))
    (hπ : Function.Surjective π) (b : Fin c → K) :
    {v : kerA3 (K := K) | π v = b} ∩
        {x : kerA3 (K := K) | Matrix.rank (x : Mat7 K) ≤ 2} = ∅ ↔
      b ≠ 0 ∧ b ∉ π '' {x : kerA3 (K := K) | Matrix.rank (x : Mat7 K) ≤ 2} := by
  refine lem_affine_fibre (K := K) c π hπ _ ?_ b
  change Matrix.rank ((0 : kerA3 (K := K)) : Mat7 K) ≤ 2
  simp [Matrix.rank_zero]

/-- The lower bound `40 ≤ m(A3)` over `𝔽₂`. -/
theorem mValue_kerA3_F2_ge_40 :
    40 ≤ mValue (K := ZMod 2) (kerA3 (K := ZMod 2)) :=
  lem_lower_a3 (K := ZMod 2)

/-- The coarse upper bound `m(A3) ≤ 44` over `𝔽₂`. -/
theorem mValue_kerA3_F2_le_44 :
    mValue (K := ZMod 2) (kerA3 (K := ZMod 2)) ≤ 44 :=
  mValue_kerA3_le_44 (K := ZMod 2)

end ZpdAffineA3
