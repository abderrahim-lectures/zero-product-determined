import Research.Zpd.FzpdM2Char2InvField

/-!
# The conjugation action of `g_t` on ternary coordinates

This module formalizes the explicit action of simultaneous conjugation by
`g_t = [[1,t],[0,1]]` in characteristic two on the 64 pure coordinates of a
trilinear form.  Every matrix entry of `g_t E g_t` is a monomial in `t`, so
the induced coordinate map is monomial as well.
-/

open scoped BigOperators
open Matrix Module

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.Char2Invariant

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

variable {F : Type*} [Field F]

/-- The exponent of `t` in the `new` entry of `g_t E_old g_t`; `none` means
the entry is zero. -/
def actExpEntry (new old : Fin 2 × Fin 2) : Option (Fin 3) :=
  if new = (0, 0) then
    if old = (0, 0) then some 0 else if old = (1, 0) then some 1 else none
  else if new = (0, 1) then
    if old = (0, 0) then some 1 else if old = (0, 1) then some 0
    else if old = (1, 0) then some 2 else some 1
  else if new = (1, 0) then
    if old = (1, 0) then some 0 else none
  else
    if old = (1, 0) then some 1 else if old = (1, 1) then some 0 else none

/-- Entry of the conjugated matrix unit equals the dictated monomial in `t`. -/
lemma actEntry_eq (t : F) (new old : Fin 2 × Fin 2) :
    (gMat t * Matrix.stdBasis F (Fin 2) (Fin 2) old * gMat t) new.1 new.2 =
      match actExpEntry new old with
      | some e => t ^ (e : ℕ)
      | none => 0 := by
  rcases new with ⟨a, b⟩
  rcases old with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [actExpEntry, gMat, Matrix.stdBasis_eq_single, Matrix.mul_apply,
      Matrix.single_apply, Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum,
      dotProduct, pow_two]

/-- Exponent of `t` in a triple of conjugated matrix-unit entries, with `none`
when one entry vanishes. -/
def actExpTotal (qout qin : Fin 64) : Option (Fin 7) :=
  match actExpEntry (idx64 qin 0) (idx64 qout 0),
        actExpEntry (idx64 qin 1) (idx64 qout 1),
        actExpEntry (idx64 qin 2) (idx64 qout 2) with
  | some a, some b, some c =>
      some ⟨a.val + b.val + c.val, by
        have h₁ : a.val ≤ 2 := Nat.lt_succ_iff.mp a.isLt
        have h₂ : b.val ≤ 2 := Nat.lt_succ_iff.mp b.isLt
        have h₃ : c.val ≤ 2 := Nat.lt_succ_iff.mp c.isLt
        have hsum : a.val + b.val + c.val ≤ 6 := by
          have h := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
          norm_num at h
          exact h
        exact Nat.lt_succ_of_le hsum⟩
  | _, _, _ => none

/-- Matrix coefficient multiplying the old coordinate `qin` in the conjugated
coordinate `qout`. -/
noncomputable def actCoeff (t : F) (qout qin : Fin 64) : F :=
  ∏ s : Fin 3,
    (gMat t * Matrix.stdBasis F (Fin 2) (Fin 2) (idx64 qout s) * gMat t)
      (idx64 qin s).1 (idx64 qin s).2

/-- The coordinate coefficient is the monomial dictated by `actExpTotal`. -/
lemma actCoeff_eq_match (t : F) (qout qin : Fin 64) :
    actCoeff t qout qin =
      match actExpTotal qout qin with
      | some e => t ^ (e : ℕ)
      | none => 0 := by
  unfold actCoeff actExpTotal
  rw [Fin.prod_univ_three]
  rw [actEntry_eq t (idx64 qin 0) (idx64 qout 0),
      actEntry_eq t (idx64 qin 1) (idx64 qout 1),
      actEntry_eq t (idx64 qin 2) (idx64 qout 2)]
  generalize ha : actExpEntry (idx64 qin 0) (idx64 qout 0) = a
  generalize hb : actExpEntry (idx64 qin 1) (idx64 qout 1) = b
  generalize hc : actExpEntry (idx64 qin 2) (idx64 qout 2) = c
  cases a <;> cases b <;> cases c <;> simp [pow_add, mul_assoc]

/-- Expansion of the coordinate coefficient over the seven monomials. -/
lemma actCoeff_eq_sum (t : F) (qout qin : Fin 64) :
    actCoeff t qout qin =
      ∑ k : Fin 7,
        (if actExpTotal qout qin = some k then (1 : F) else 0) *
          t ^ (k : ℕ) := by
  rw [actCoeff_eq_match]
  cases h : actExpTotal qout qin with
  | none =>
      simp [h]
  | some e =>
      simp only [h]
      change t ^ (e : ℕ) = ∑ k : Fin 7,
        (if (some e : Option (Fin 7)) = some k then (1 : F) else 0) * t ^ (k : ℕ)
      symm
      rw [Finset.sum_eq_single e]
      · simp
      · intro k _ hk
        have hne : (some e : Option (Fin 7)) ≠ some k := by
          intro heq
          exact hk (Option.some.inj heq).symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ e) hnot

/-- The `pureCoord` function is the product of the entries selected by the
base-four index `q`. -/
lemma pureCoord_apply_idx64 (q : Fin 64) (x : Fin 3 → M2 F) :
    pureCoord q.val x =
      ∏ s : Fin 3, x s (idx64 q s).1 (idx64 q s).2 := by
  rw [pureCoord, coordForm_apply]
  apply Finset.prod_congr rfl
  intro s _
  rfl

/-- Pure coordinates of the conjugate `φ ∘ (X ↦ g_t X g_t)`. -/
lemma coordVec_conj (t : F) (φ : WGen F 3) (qout : Fin 64) :
    coordVec (conjForm3 (gMat t) (gMat t) φ) qout =
      ∑ qin : Fin 64, coordVec φ qin * actCoeff t qout qin := by
  rw [coordVec, conjForm3_apply]
  rw [apply_eq_sum_coordVec φ
    (fun s => gMat t * unitTriple (F := F) qout s * gMat t)]
  apply Finset.sum_congr rfl
  intro qin _
  rw [pureCoord_apply_idx64]
  congr 1

end Zpd.FzpdM2.Char2Invariant
