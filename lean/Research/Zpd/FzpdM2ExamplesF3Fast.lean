import Research.Zpd.FzpdM2ExamplesF3Base

/-! Faster kernel certificates for vanishing of sparse coordinate forms. -/

open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4
open Zpd.FzpdM2.Squarefree4

namespace Zpd.FzpdM2.ExamplesF3

/-- A coordinate monomial has a zero factor.  Boolean disjunction
short-circuits, so most off-diagonal checks need no modular multiplication. -/
def coordZero (q : Fin 256) (x : Fin 4 → Vec3) : Bool :=
  decide (x 0 (digit4 q 0) = 0) || decide (x 1 (digit4 q 1) = 0) ||
    decide (x 2 (digit4 q 2) = 0) || decide (x 3 (digit4 q 3) = 0)

/-- Soundness of the zero-factor test. -/
lemma coordCode_eq_zero_of_coordZero {q : Fin 256} {x : Fin 4 → Vec3}
    (h : coordZero q x = true) : coordCode q x = 0 := by
  simp only [coordZero, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h0 | h1) | h2) | h3)
  · simp only [coordCode, mul3, h0, Nat.zero_mul, Nat.zero_mod]
  · simp only [coordCode, mul3, h1, Nat.mul_zero, Nat.zero_mul, Nat.zero_mod]
  · simp only [coordCode, mul3, h2, Nat.mul_zero, Nat.zero_mul, Nat.zero_mod]
  · simp only [coordCode, mul3, h3, Nat.mul_zero, Nat.zero_mod]

/-- Every monomial in a sparse form has a zero factor. -/
def termsZero (ts : Terms) (x : Fin 4 → Vec3) : Bool :=
  ts.all fun qc => coordZero qc.1 x

/-- Soundness of the sparse zero-factor check. -/
lemma evalTerms_eq_zero_of_termsZero (ts : Terms) (x : Fin 4 → Vec3)
    (h : termsZero ts x = true) : evalTerms ts x = 0 := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      change (coordZero qc.1 x && termsZero ts x) = true at h
      have h' := (Bool.and_eq_true _ _).mp h
      rw [evalTerms, coordCode_eq_zero_of_coordZero h'.1, ih h'.2]
      simp only [mul3, add3, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]


/-- Evaluate a sparse form while skipping every monomial with a certified zero
factor.  Nonzero monomials are still evaluated, so cancellations are retained. -/
def evalTermsFast : Terms → (Fin 4 → Vec3) → Nat
  | [], _ => 0
  | (q, c) :: ts, x =>
      add3 (mul3 c (if coordZero q x then 0 else coordCode q x))
        (evalTermsFast ts x)

/-- The zero-factor optimization agrees with the original evaluator. -/
lemma evalTermsFast_eq (ts : Terms) (x : Fin 4 → Vec3) :
    evalTermsFast ts x = evalTerms ts x := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      rw [evalTermsFast, evalTerms, ih]
      split_ifs with h
      · rw [coordCode_eq_zero_of_coordZero h]
      · rfl


/-- Sparse terms with the four coordinate indices stored explicitly. -/
abbrev DTerms := List ((Fin 4 → Fin 4) × Nat)

/-- Convert quotient-coordinate indices to explicit digit functions. -/
def toDTerms (ts : Terms) : DTerms := ts.map fun qc => (digit4 qc.1, qc.2)

/-- Evaluate explicit-digit sparse terms. -/
def evalDTerms : DTerms → (Fin 4 → Vec3) → Nat
  | [], _ => 0
  | (d, c) :: ts, x =>
      add3 (mul3 c (mul3 (mul3 (mul3 (x 0 (d 0)) (x 1 (d 1)))
        (x 2 (d 2))) (x 3 (d 3)))) (evalDTerms ts x)

/-- Explicit-digit evaluation agrees with quotient-index evaluation. -/
lemma evalDTerms_toDTerms (ts : Terms) (x : Fin 4 → Vec3) :
    evalDTerms (toDTerms ts) x = evalTerms ts x := by
  induction ts with
  | nil => rfl
  | cons qc ts ih =>
      rcases qc with ⟨q, c⟩
      change add3 (mul3 c (coordCode q x)) (evalDTerms (toDTerms ts) x) =
        add3 (mul3 c (coordCode q x)) (evalTerms ts x)
      rw [ih]

end Zpd.FzpdM2.ExamplesF3
