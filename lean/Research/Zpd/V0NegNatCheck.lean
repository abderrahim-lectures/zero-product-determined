import Research.Zpd.V0NegPositivity

/-! # Natural-number matrix-product checks for large finite certificates -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Module

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative

local notation "F3" => ZMod 3

/-- A modular dot product of two natural-number matrix rows, evaluated by a
short recursive loop rather than a large `ZMod` sum. -/
def dotCode {n : ℕ} (L B : Matrix (Fin n) (Fin n) Nat) (i j : Fin n) : Nat :=
  (List.finRange n).foldl
    (fun a k => add3 a (mul3 (L i k) (B j k))) 0

/-- Casting the accumulator through a modular dot-product loop gives the
corresponding list of ordinary field products. -/
lemma cast_dotCode_aux {n : ℕ} (L B : Matrix (Fin n) (Fin n) Nat)
    (i j : Fin n) (xs : List (Fin n)) (acc : Nat) :
    ((xs.foldl (fun a k => add3 a (mul3 (L i k) (B j k))) acc : Nat) : F3) =
      (acc : F3) + (xs.map (fun k => (L i k : F3) * (B j k : F3))).sum := by
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil,
      Nat.cast_zero, add_zero]
  | cons a xs ih =>
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons, cast_add3, cast_mul3]
      exact add_assoc _ _ _

/-- The natural-number dot product casts to the corresponding finite sum. -/
lemma cast_dotCode {n : ℕ} (L B : Matrix (Fin n) (Fin n) Nat) (i j : Fin n) :
    (dotCode L B i j : F3) = ∑ k, (L i k : F3) * (B j k : F3) := by
  rw [dotCode, cast_dotCode_aux, Nat.cast_zero, zero_add,
    Fin.sum_univ_def]

/-- A Boolean check of all entries in one row of the natural-number product. -/
def dotRowBool {n : ℕ} (L B : Matrix (Fin n) (Fin n) Nat) (i : Fin n) : Bool :=
  (List.finRange n).all (fun j =>
    decide (dotCode L B i j = if i = j then 1 else 0))

/-- Soundness of the natural-number row checker, stated for the matrices after
casting every entry to `ZMod 3`. -/
lemma dotRowBool_spec {n : ℕ} {L B : Matrix (Fin n) (Fin n) Nat} {i : Fin n}
    (h : dotRowBool L B i = true) :
    ((Matrix.of fun i j => (L i j : F3)) * (Matrix.of fun i j => (B i j : F3))ᵀ) i =
      (1 : Matrix (Fin n) (Fin n) F3) i := by
  funext j
  have hj := (List.all_eq_true.mp h) j (List.mem_finRange j)
  have hv : dotCode L B i j = if i = j then 1 else 0 := of_decide_eq_true hj
  have hc := congrArg (fun n : Nat => (n : F3)) hv
  rw [cast_dotCode] at hc
  by_cases hij : i = j
  · subst i
    simpa only [if_pos rfl, ite_true, Nat.cast_one, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply] using hc
  · simpa only [if_neg hij, ite_false, Nat.cast_zero, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply] using hc

end Zpd.FzpdM2.ExamplesF3.V0Negative
