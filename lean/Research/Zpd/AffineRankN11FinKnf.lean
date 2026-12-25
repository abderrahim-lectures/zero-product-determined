import Research.Zpd.AffineRankN11FinVec

/-!
# Coordinates of `K_nf` and the dual equivalence `Vec31 ≃ Dual F2 (KNf F2)`
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace ZpdAffineRank
namespace N11
namespace Finite

/-! ## Free coordinates of `K_nf` -/

/-- The 31 free positions of a matrix in `K_nf`, in row-major order, skipping
the pivot positions `(0,2),(1,3),(1,4),(1,5),(5,5)`. -/
def freePosList : List (Fin 6 × Fin 6) :=
  [ (0,0), (0,1), (0,3), (0,4), (0,5),
    (1,0), (1,1), (1,2),
    (2,0), (2,1), (2,2), (2,3), (2,4), (2,5),
    (3,0), (3,1), (3,2), (3,3), (3,4), (3,5),
    (4,0), (4,1), (4,2), (4,3), (4,4), (4,5),
    (5,0), (5,1), (5,2), (5,3), (5,4) ]

/-- The `k`-th free position. -/
def freePos (k : Fin 31) : Fin 6 × Fin 6 :=
  match k.val with
  | 0 => (0,0) | 1 => (0,1) | 2 => (0,3) | 3 => (0,4) | 4 => (0,5)
  | 5 => (1,0) | 6 => (1,1) | 7 => (1,2)
  | 8 => (2,0) | 9 => (2,1) | 10 => (2,2) | 11 => (2,3) | 12 => (2,4) | 13 => (2,5)
  | 14 => (3,0) | 15 => (3,1) | 16 => (3,2) | 17 => (3,3) | 18 => (3,4) | 19 => (3,5)
  | 20 => (4,0) | 21 => (4,1) | 22 => (4,2) | 23 => (4,3) | 24 => (4,4) | 25 => (4,5)
  | 26 => (5,0) | 27 => (5,1) | 28 => (5,2) | 29 => (5,3) | _ => (5,4)

/-- The 31 free coordinates of a normal-form matrix `A ∈ K_nf`. -/
def freeCoord (A : KNf F2) : Vec31 := fun k =>
  let p := freePos k
  A.1 p.1 p.2

/-- The matrix in `K_nf` with prescribed 31 free coordinates. -/
def matOfFree (v : Vec31) : Mat6 F2 :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => v 0
    | 0, 1 => v 1
    | 0, 2 => 0
    | 0, 3 => v 2
    | 0, 4 => v 3
    | 0, 5 => v 4
    | 1, 0 => v 5
    | 1, 1 => v 6
    | 1, 2 => v 7
    | 1, 3 => v 18 + v 25
    | 1, 4 => v 19
    | 1, 5 => 0
    | 2, 0 => v 8
    | 2, 1 => v 9
    | 2, 2 => v 10
    | 2, 3 => v 11
    | 2, 4 => v 12
    | 2, 5 => v 13
    | 3, 0 => v 14
    | 3, 1 => v 15
    | 3, 2 => v 16
    | 3, 3 => v 17
    | 3, 4 => v 18
    | 3, 5 => v 19
    | 4, 0 => v 20
    | 4, 1 => v 21
    | 4, 2 => v 22
    | 4, 3 => v 23
    | 4, 4 => v 24
    | 4, 5 => v 25
    | 5, 0 => v 26
    | 5, 1 => v 27
    | 5, 2 => v 28
    | 5, 3 => v 29
    | 5, 4 => v 30
    | 5, 5 => v 0 + v 6 + v 10 + v 17 + v 24
    | _, _ => 0

lemma matOfFree_mem_KNf (v : Vec31) : matOfFree v ∈ KNf F2 := by
  rw [mem_KNf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [matOfFree, Fin.sum_univ_six]
    have h := add_self_eq_zero_of_f2 (v 0 + v 6 + v 10 + v 17 + v 24)
    simpa [add_assoc, add_comm, add_left_comm] using h
  · simp [matOfFree]
  · simp [matOfFree]
  · simp [matOfFree]
    have h := add_self_eq_zero_of_f2 (v 19)
    simpa using h
  · simp [matOfFree]
    have h := add_self_eq_zero_of_f2 (v 18 + v 25)
    simpa [add_assoc, add_comm, add_left_comm] using h

lemma freeCoord_matOfFree (v : Vec31) : freeCoord ⟨matOfFree v, matOfFree_mem_KNf v⟩ = v := by
  funext k
  fin_cases k <;> rfl

lemma matOfFree_freeCoord (A : KNf F2) : matOfFree (freeCoord A) = A.1 := by
  have hA := (mem_KNf A.1).mp A.2
  obtain ⟨htr, h02, h15, h1435, h133445⟩ := hA
  have htr' : A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 + A.1 5 5 = 0 := by
    simpa [Fin.sum_univ_six] using htr
  have h14 : A.1 1 4 = A.1 3 5 := eq_of_add_eq_zero_f2 (by simpa using h1435)
  have h13 : A.1 1 3 = A.1 3 4 + A.1 4 5 := by
    have h' : A.1 1 3 + A.1 3 4 + A.1 4 5 = 0 := by simpa using h133445
    exact eq_add_of_add_add_eq_zero h'
  have h55 : A.1 5 5 = A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 := by
    let S : F2 := A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4
    have hS : A.1 5 5 + S = 0 := by
      have := htr'
      calc A.1 5 5 + S = A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 + A.1 4 4 + A.1 5 5 := by
            simp [S]; ring
        _ = 0 := htr'
    exact eq_of_add_eq_zero_f2 hS
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOfFree, freeCoord, freePos, h02, h15, h14, h13, h55]

/-- The linear equivalence between `K_nf` and its 31 free coordinates. -/
noncomputable def freeCoordLinear : KNf F2 ≃ₗ[F2] Vec31 where
  toFun := freeCoord
  invFun := fun v => ⟨matOfFree v, matOfFree_mem_KNf v⟩
  left_inv := fun A => by
    apply Subtype.ext
    exact matOfFree_freeCoord A
  right_inv := fun v => freeCoord_matOfFree v
  map_add' := by
    intro A B
    funext k
    rfl
  map_smul' := by
    intro a A
    funext k
    rfl


end Finite
end N11
end ZpdAffineRank
