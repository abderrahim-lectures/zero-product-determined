import Research.Zpd.AffineRankMonomialBase

/-!
# The characteristic-two finite geometry used in `papers/zpd-affine-rank-monomial.tex`

This module defines the field `F₂`, the `F₂`-vector space `F₂^5`, its 2-planes,
orthogonality, the row/column bad-plane sets `B(W)`, and the row-subspaces
`K_W`, `K_Λ` used in the stratum analysis of the paper.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

/-- The prime field of two elements. -/
abbrev F2 : Type := ZMod 2

/-- The vector space `F₂^5`. -/
abbrev V5 : Type := Fin 5 → F2

/-- The standard scalar product on `F₂^5`. -/
def dot (v w : V5) : F2 := ∑ i : Fin 5, v i * w i

/-- Orthogonal complement of a vector, as a subspace of `F₂^5`. -/
def vecPerp (v : V5) : Submodule F2 V5 where
  carrier := {w : V5 | dot v w = 0}
  add_mem' := by
    intro x y hx hy
    have hx' : ∑ i : Fin 5, v i * x i = 0 := hx
    have hy' : ∑ i : Fin 5, v i * y i = 0 := hy
    change dot v (x + y) = 0
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx', hy',
      add_zero]
  zero_mem' := by
    change dot v 0 = 0
    simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  smul_mem' := by
    intro a x hx
    change dot v (a • x) = 0
    have hx' : dot v x = 0 := hx
    simp only [dot, Pi.smul_apply, smul_eq_mul]
    calc (∑ i : Fin 5, v i * (a * x i))
        = ∑ i : Fin 5, a * (v i * x i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = a * (∑ i : Fin 5, v i * x i) := by rw [Finset.mul_sum]
      _ = 0 := by rw [show (∑ i : Fin 5, v i * x i) = 0 from hx', mul_zero]

lemma mem_vecPerp {v w : V5} : w ∈ vecPerp v ↔ dot v w = 0 := Iff.rfl

/-- A 2-plane of `F₂^5`. -/
def IsPlane2 (L : Submodule F2 V5) : Prop := Module.finrank F2 L = 2

/-- Orthogonality of a vector to the two columns of a `5 × 2` matrix. -/
def orthCol (w : Mat52 F2) (l : V5) : Prop :=
  ∀ j : Fin 2, (∑ i : Fin 5, l i * w i j) = 0

/-- For `W ≤ M_{5×2}(F₂)`, the set of 2-planes orthogonal to some nonzero
element of `W`. -/
def BMat (W : Submodule F2 (Mat52 F2)) : Set (Submodule F2 V5) :=
  {L | IsPlane2 L ∧ ∃ w ∈ W, w ≠ 0 ∧ ∀ l ∈ L, orthCol w l}

/-- For a 2-plane `V ≤ F₂^5`, the set `B(V)` of 2-planes orthogonal to some
nonzero vector of `V`. -/
def BVec (V : Submodule F2 V5) : Set (Submodule F2 V5) :=
  {L | IsPlane2 L ∧ ∃ v ∈ V, v ≠ 0 ∧ L ≤ vecPerp v}

/-- The subspace `K_W = {C ∈ K_S : every row of C lies in W}`. -/
def KW (W : Submodule F2 V5) : Submodule F2 (KSpace F2) where
  carrier := {C : KSpace F2 | ∀ i : Fin 5, (fun j : Fin 5 => C.1 i j) ∈ W}
  add_mem' := by
    intro A B hA hB i
    have hEq : (fun j : Fin 5 => (A + B).1 i j) =
        (fun j : Fin 5 => A.1 i j) + (fun j : Fin 5 => B.1 i j) := by
      funext j
      rfl
    rw [hEq]
    exact W.add_mem (hA i) (hB i)
  zero_mem' := by
    intro i
    have hEq : (fun j : Fin 5 => (0 : KSpace F2).1 i j) = (0 : V5) := by
      funext j
      rfl
    rw [hEq]
    exact W.zero_mem
  smul_mem' := by
    intro a A hA i
    have hEq : (fun j : Fin 5 => (a • A).1 i j) =
        a • (fun j : Fin 5 => A.1 i j) := by
      funext j
      rfl
    rw [hEq]
    exact W.smul_mem a (hA i)

/-- The subspace `K_Λ = {C ∈ K_S : C Λ = 0}` for a subspace `Λ ≤ F₂^5`. -/
def KLambda (Lam : Submodule F2 V5) : Submodule F2 (KSpace F2) where
  carrier := {C : KSpace F2 | ∀ v ∈ Lam, C.1.mulVec v = 0}
  add_mem' := by
    intro A B hA hB v hv
    change (A.1 + B.1).mulVec v = 0
    rw [Matrix.add_mulVec, hA v hv, hB v hv, add_zero]
  zero_mem' := by
    intro v hv
    change (0 : Mat5 F2).mulVec v = 0
    rw [Matrix.zero_mulVec]
  smul_mem' := by
    intro a A hA v hv
    change (a • A.1).mulVec v = 0
    rw [Matrix.smul_mulVec, hA v hv, smul_zero]

/-- The `s = 1` forbidden set `E_w = D_1 ∪ {rank-2 C : wᵀ C ≠ 0}`. -/
def Ew (w : V5) : Set (KSpace F2) :=
  {C | C.1.rank ≤ 1 ∨
    (C.1.rank = 2 ∧ ∃ j : Fin 5, (∑ i : Fin 5, w i * C.1 i j) ≠ 0)}

/-- The column 2-plane of a rank-2 matrix in `K_S`. -/
def colPlane (C : KSpace F2) : Submodule F2 V5 :=
  Submodule.span F2 (Set.range (fun j : Fin 5 => (fun i : Fin 5 => C.1 i j)))

/-- The row 2-plane of a rank-2 matrix in `K_S`. -/
def rowPlane (C : KSpace F2) : Submodule F2 V5 :=
  Submodule.span F2 (Set.range (fun i : Fin 5 => (fun j : Fin 5 => C.1 i j)))

/-- The `s = 2` spanning set `D_2^{(2)}(V_A,V_B)`. -/
def D2Set (VA VB : Submodule F2 V5) : Set (KSpace F2) :=
  {C | C.1.rank = 2 ∧
    (colPlane C ∉ BVec VA ∨ rowPlane C ∉ BVec VB)}

end Monomial
end ZpdAffineRank
