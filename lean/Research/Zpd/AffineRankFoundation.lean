import Mathlib

/-!
# Shared definitions for affine rank avoidance

This file sets up structure-constant algebras, their multiplication kernel as a
space of matrices, affine subspaces avoiding rank at most two, and the invariant
`mValue`.  It is self-contained and imports only Mathlib.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false

namespace ZpdAffineRank

variable {K : Type*} [Field K]

/-- An `n`-dimensional `K`-algebra presented by its structure constants. -/
structure StructAlgebra (K : Type*) [Field K] (n : ℕ) where
  c : Fin n → Fin n → Fin n → K

namespace StructAlgebra

variable {n : ℕ} (A : StructAlgebra K n)

/-- The multiplication map `A ⊗ A → A`, in coordinates: a matrix `M` with
`M i j` the coefficient of `b_i ⊗ b_j` is sent to the vector with `k`-th
coordinate `∑ i j, M i j * c i j k`. -/
def mulMatLinear : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) where
  toFun M k := ∑ i, ∑ j, M i j * A.c i j k
  map_add' M N := by
    ext k
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a M := by
    ext k
    simp [Matrix.smul_apply, Finset.mul_sum, mul_assoc]

/-- The multiplication kernel inside `A ⊗ A ≅ M_n(K)`. -/
def kerMuMat : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker A.mulMatLinear

@[simp]
lemma mem_kerMuMat (M : Matrix (Fin n) (Fin n) K) :
    M ∈ A.kerMuMat ↔ ∀ k : Fin n, ∑ i, ∑ j, M i j * A.c i j k = 0 := by
  simp [kerMuMat, LinearMap.mem_ker, mulMatLinear, funext_iff]

end StructAlgebra

/-- A matrix `M` has rank at most two. -/
def RankLe2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) : Prop :=
  M.rank ≤ 2

/-- An affine subspace avoids rank at most two (equivalently every member has
rank at least three). -/
def AvoidsRankLe2 {m n : ℕ} (S : AffineSubspace K (Matrix (Fin m) (Fin n) K)) : Prop :=
  ∀ M ∈ S, 3 ≤ M.rank

/-- The affine rank-avoidance value `m(V)` for a linear space of matrices `V`:
the maximal affine dimension of a nonempty affine subspace of `V` all of whose
members have rank at least three. -/
noncomputable def mValue {m n : ℕ}
    (V : Submodule K (Matrix (Fin m) (Fin n) K)) : ℕ :=
  sSup {d : ℕ | ∃ S : AffineSubspace K (Matrix (Fin m) (Fin n) K),
    (↑S : Set (Matrix (Fin m) (Fin n) K)) ⊆ ↑V ∧
    (↑S : Set (Matrix (Fin m) (Fin n) K)).Nonempty ∧
    AvoidsRankLe2 S ∧ Module.finrank K S.direction = d}

/-- Entry functional `M ↦ M i j` on a matrix space. -/
def entryL {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) K →ₗ[K] K where
  toFun M := M i j
  map_add' M N := rfl
  map_smul' a M := rfl

@[simp]
lemma entryL_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (M : Matrix (Fin m) (Fin n) K) :
    entryL (K := K) i j M = M i j := rfl

/-- The linear functional `M ↦ ∑ i, M i i` (matrix trace). -/
def traceL (n : ℕ) : Matrix (Fin n) (Fin n) K →ₗ[K] K where
  toFun M := ∑ i, M i i
  map_add' M N := by simp [Finset.sum_add_distrib]
  map_smul' a M := by simp [Finset.mul_sum, mul_assoc]

@[simp]
lemma traceL_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    traceL (K := K) n M = ∑ i, M i i := rfl

end ZpdAffineRank
