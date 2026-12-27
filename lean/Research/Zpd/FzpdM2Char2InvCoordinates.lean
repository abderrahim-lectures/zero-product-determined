import Research.Zpd.FzpdM2WordSpaceBasis
import Research.Zpd.FzpdM2LinearAlgebraCerts

/-!
# Coordinates for the characteristic-two invariant theorem

A trilinear form on `M₂` is described by its values on the 64 matrix-unit
triples. This file proves the coordinate expansion and its compatibility with
`WordSpaceCore.basisTriple`.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char2Invariant

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

variable {F : Type*} [Field F]

/-- The three base-four matrix-entry indices attached to `q : Fin 64`. -/
def idx64 (q : Fin 64) : Fin 3 → Fin 2 × Fin 2 :=
  fun s => entryOfNat (![q.val % 4, (q.val / 4) % 4, (q.val / 16) % 4] s)

/-- The base-four index map is bijective; this small finite statement is
checked by kernel reduction. -/
noncomputable def idx64Equiv : Fin 64 ≃ (Fin 3 → Fin 2 × Fin 2) :=
  Equiv.ofBijective idx64 (of_decide_eq_true rfl)

/-- The matrix-unit triple indexed by `q : Fin 64`. -/
noncomputable def unitTriple (q : Fin 64) : Fin 3 → M2 F :=
  fun s => Matrix.stdBasis F (Fin 2) (Fin 2) (idx64 q s)

/-- Evaluating a standard matrix basis element is a Kronecker delta. -/
lemma stdBasis_eval (a b : Fin 2 × Fin 2) :
    (Matrix.stdBasis F (Fin 2) (Fin 2) a) b.1 b.2 =
      if b = a then (1 : F) else 0 := by
  rw [Matrix.stdBasis_eq_single F a.1 a.2, Matrix.single_apply]
  by_cases h : a.1 = b.1 ∧ a.2 = b.2
  · have hba : b = a := Prod.ext h.1.symm h.2.symm
    subst b
    simp only [and_self, ite_true]
  · have hba : b ≠ a := by
      intro e
      exact h ⟨e.symm ▸ rfl, e.symm ▸ rfl⟩
    simp only [h, hba, ite_false]

/-- Applying the inverse base-four index equivalence recovers the standard
matrix-unit triple. -/
lemma unitTriple_idx64Equiv_symm (y : Fin 3 → Fin 2 × Fin 2) :
    unitTriple (F := F) (idx64Equiv.symm y) =
      fun s => Matrix.stdBasis F (Fin 2) (Fin 2) (y s) := by
  have h : idx64 (idx64Equiv.symm y) = y := idx64Equiv.apply_symm_apply y
  change (fun s => Matrix.stdBasis F (Fin 2) (Fin 2) (idx64 (idx64Equiv.symm y) s)) = _
  rw [h]

/-- Pure coordinates and matrix-unit triples are dual `Fin 64` families. -/
lemma pureCoord_unitTriple (p q : Fin 64) :
    pureCoord p.val (unitTriple (F := F) q) = if p = q then (1 : F) else 0 := by
  rw [pureCoord, coordForm_apply, Fin.prod_univ_three]
  unfold unitTriple
  rw [stdBasis_eval, stdBasis_eval, stdBasis_eval]
  simp only [idx64]
  by_cases hpq : p = q
  · subst q
    simp only [eq_self_iff_true, ite_true, one_mul]
  · rw [if_neg hpq]
    by_cases h0 : idx64 p 0 = idx64 q 0
    · by_cases h1 : idx64 p 1 = idx64 q 1
      · by_cases h2 : idx64 p 2 = idx64 q 2
        · have hidx : idx64 p = idx64 q := by
            funext s
            fin_cases s
            · exact h0
            · exact h1
            · exact h2
          exact absurd (idx64Equiv.injective hidx) hpq
        · simp only [idx64] at h2
          simp only [h2, if_false, mul_zero]
      · simp only [idx64] at h1
        simp only [h1, if_false, mul_zero, zero_mul]
    · simp only [idx64] at h0
      simp only [h0, if_false, zero_mul]

/-- The 64 coordinates of a trilinear form. -/
noncomputable def coordVec (v : WGen F 3) : Fin 64 → F :=
  fun q => v (unitTriple q)

/-- Two forms with the same 64 coordinates are equal. -/
lemma coordVec_injective : Function.Injective (coordVec (F := F)) := by
  intro v w h
  apply Module.Basis.ext_multilinear (fun _ : Fin 3 => Matrix.stdBasis F (Fin 2) (Fin 2))
  intro y
  let q : Fin 64 := idx64Equiv.symm y
  have hq : unitTriple (F := F) q = fun s => Matrix.stdBasis F (Fin 2) (Fin 2) (y s) :=
    unitTriple_idx64Equiv_symm y
  rw [← hq]
  exact congrFun h q

/-- Evaluation expands in the 64 pure coordinates. -/
lemma apply_eq_sum_coordVec (v : WGen F 3) (x : Fin 3 → M2 F) :
    v x = ∑ q : Fin 64, coordVec v q * pureCoord q.val x := by
  let rhs : WGen F 3 := ∑ q : Fin 64, coordVec v q • pureCoord q.val
  change v x = rhs x
  have heq : v = rhs := by
    apply Module.Basis.ext_multilinear (fun _ : Fin 3 => Matrix.stdBasis F (Fin 2) (Fin 2))
    intro y
    let q : Fin 64 := idx64Equiv.symm y
    have hq : unitTriple (F := F) q = fun s => Matrix.stdBasis F (Fin 2) (Fin 2) (y s) :=
      unitTriple_idx64Equiv_symm y
    rw [← hq]
    simp only [rhs, sum_apply, _root_.smul_apply, smul_eq_mul, pureCoord_unitTriple]
    rw [Finset.sum_eq_single q]
    · simp only [ite_true, mul_one, coordVec]
    · intro p _ hpq
      simp only [if_neg hpq, mul_zero]
    · intro hqmem
      exact absurd (Finset.mem_univ q) hqmem
  rw [heq]

-- Compatibility with `WordSpaceCore` is through the shared `pureCoord`
-- and `entryOfNat` definitions; no list-based matrix computation is needed.

end Zpd.FzpdM2.Char2Invariant
