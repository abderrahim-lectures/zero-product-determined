import FzpdM2ExamplesF3FDenseDualDef

/-!
# Fast zero-factor evaluator for sparse dual terms

The stored dual term lists contain only terms that already have a zero factor
on the certified zero tuples.  This module adds a Boolean zero-factor test and
a short-circuiting evaluator, proves it agrees with `evalDTerms`, and defines a
fast version of `dualCheckRow`.  The concrete checks in `DualRows7` are then
cheap kernel reductions.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace Zpd.FzpdM2.ExamplesF3.FDense
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3

/-- The product of the four selected entries of a coded tuple, in `ZMod 3`
arithmetic on natural representatives. -/
def dcoordCode (d : Fin 4 → Fin 4) (x : Fin 4 → Vec3) : Nat :=
  mul3 (mul3 (mul3 (x 0 (d 0)) (x 1 (d 1))) (x 2 (d 2))) (x 3 (d 3))

/-- Boolean disjunction testing whether a term has a zero factor.  Boolean
short-circuiting avoids all modular arithmetic for such terms. -/
def dcoordZero (d : Fin 4 → Fin 4) (x : Fin 4 → Vec3) : Bool :=
  decide (x 0 (d 0) = 0) || decide (x 1 (d 1) = 0) ||
    decide (x 2 (d 2) = 0) || decide (x 3 (d 3) = 0)

/-- Soundness of the explicit-digit zero-factor test. -/
lemma dcoordCode_eq_zero_of_dcoordZero {d : Fin 4 → Fin 4} {x : Fin 4 → Vec3}
    (h : dcoordZero d x = true) : dcoordCode d x = 0 := by
  simp only [dcoordZero, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h0 | h1) | h2) | h3)
  · simp [dcoordCode, mul3, h0]
  · simp [dcoordCode, mul3, h1]
  · simp [dcoordCode, mul3, h2]
  · simp [dcoordCode, mul3, h3]

/-- Short-circuiting evaluation of explicit-digit sparse terms: terms with a
zero factor are skipped. -/
def evalDTermsFast : DTerms → (Fin 4 → Vec3) → Nat
  | [], _ => 0
  | (d, c) :: ts, x =>
      add3 (if dcoordZero d x then 0 else mul3 c (dcoordCode d x))
        (evalDTermsFast ts x)

/-- The short-circuiting evaluator agrees with `evalDTerms`. -/
lemma evalDTermsFast_eq (ts : DTerms) (x : Fin 4 → Vec3) :
    evalDTermsFast ts x = evalDTerms ts x := by
  induction ts with
  | nil => rfl
  | cons dc ts ih =>
      rcases dc with ⟨d, c⟩
      rw [evalDTermsFast, evalDTerms, ih]
      split_ifs with h
      · change add3 0 (evalDTerms ts x) = add3 (mul3 c (dcoordCode d x)) (evalDTerms ts x)
        rw [dcoordCode_eq_zero_of_dcoordZero h]
        simp only [mul3, Nat.mul_zero, Nat.zero_mod]
      · rfl

/-- Congruence of `allFin` under pointwise Boolean equality. -/
lemma allFin_congr : ∀ {n : Nat} {p q : Fin n → Bool},
    (∀ i, p i = q i) → allFin n p = allFin n q := by
  intro n
  induction n with
  | zero =>
      intro p q h
      rfl
  | succ n ih =>
      intro p q h
      rw [allFin, allFin, ih (fun i => by rw [h i.castSucc]), h (Fin.last n)]

/-- The dense-prefix check using the short-circuiting evaluator. -/
def dualCheckRowFast (i : Fin 251) : Bool :=
  allFin 32 fun j =>
    if j.val < i.val then
      decide (evalDTermsFast (fastPsiTerms ⟨j.val, by exact Nat.lt_of_lt_of_le j.isLt (by norm_num)⟩)
        (Zcodes i) = 0)
    else true

/-- Soundness of the fast dense-prefix check for the original checker. -/
lemma dualCheckRow_of_fast {i : Fin 251} (h : dualCheckRowFast i = true) :
    dualCheckRow i = true := by
  unfold dualCheckRowFast at h
  unfold dualCheckRow
  have hpoint : ∀ j : Fin 32,
      (if j.val < i.val then
        decide (evalDTerms (fastPsiTerms
          ⟨j.val, by exact Nat.lt_of_lt_of_le j.isLt (by norm_num)⟩) (Zcodes i) = 0)
      else true) =
      (if j.val < i.val then
        decide (evalDTermsFast (fastPsiTerms
          ⟨j.val, by exact Nat.lt_of_lt_of_le j.isLt (by norm_num)⟩) (Zcodes i) = 0)
      else true) := by
    intro j
    by_cases hj : j.val < i.val
    · rw [if_pos hj, if_pos hj, evalDTermsFast_eq]
    · rw [if_neg hj, if_neg hj]
  rw [allFin_congr hpoint]
  exact h

end Zpd.FzpdM2.ExamplesF3.FDense
