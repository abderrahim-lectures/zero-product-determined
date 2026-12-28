import Research.Zpd.FzpdM2ExamplesF3Fast

/-! A short-circuiting evaluator for explicit-digit sparse terms.

The certificate lists contain many terms whose monomial has a zero factor at a
given coded tuple.  Testing for a zero factor first avoids multiplying the
four coordinates for those terms.  The result agrees with `evalDTerms`. -/

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.Squarefree4 Zpd.FZPDM2.Bits4
open Zpd.FzpdM2.ExamplesF3

namespace Zpd.FzpdM2.ExamplesF3

/-- A monomial with explicit digit indices has a zero coordinate. -/
def dCoordZero (d : Fin 4 → Fin 4) (x : Fin 4 → Vec3) : Bool :=
  decide (x 0 (d 0) = 0) || decide (x 1 (d 1) = 0) ||
    decide (x 2 (d 2) = 0) || decide (x 3 (d 3) = 0)

/-- Soundness of the zero-coordinate test for a digit monomial. -/
lemma dProd_eq_zero_of_dCoordZero {d : Fin 4 → Fin 4} {x : Fin 4 → Vec3}
    (h : dCoordZero d x = true) :
    mul3 (mul3 (mul3 (x 0 (d 0)) (x 1 (d 1))) (x 2 (d 2)))
      (x 3 (d 3)) = 0 := by
  simp only [dCoordZero, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h0 | h1) | h2) | h3)
  · simp only [mul3, h0, Nat.zero_mul, Nat.zero_mod]
  · simp only [mul3, h1, Nat.mul_zero, Nat.zero_mul, Nat.zero_mod]
  · simp only [mul3, h2, Nat.mul_zero, Nat.zero_mul, Nat.zero_mod]
  · simp only [mul3, h3, Nat.mul_zero, Nat.zero_mod]

/-- Short-circuiting explicit-digit sparse term evaluation. -/
def evalDTermsFast : DTerms → (Fin 4 → Vec3) → Nat
  | [], _ => 0
  | (d, c) :: ts, x =>
      add3 (mul3 c (if dCoordZero d x then 0 else
        mul3 (mul3 (mul3 (x 0 (d 0)) (x 1 (d 1))) (x 2 (d 2))) (x 3 (d 3))))
        (evalDTermsFast ts x)

/-- The short-circuiting evaluator agrees with `evalDTerms`. -/
lemma evalDTermsFast_eq (ts : DTerms) (x : Fin 4 → Vec3) :
    evalDTermsFast ts x = evalDTerms ts x := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨d, c⟩
      rw [evalDTermsFast, evalDTerms, ih]
      split_ifs with h
      · rw [dProd_eq_zero_of_dCoordZero h]
      · rfl

end Zpd.FzpdM2.ExamplesF3
