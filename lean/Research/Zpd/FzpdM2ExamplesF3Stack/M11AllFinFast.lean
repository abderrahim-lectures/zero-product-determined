import Mathlib.Data.List.FinRange

/-! A fast Boolean conjunction over `Fin n` for the row-block certificates.

The inherited `Zpd.FZPDM2.Bits4.allFin` applies `Fin.castSucc` repeatedly
through a recursive definition on `n`; at `n = 250` this creates very large
intermediate terms in kernel reduction.  `List.finRange` enumerates the same
indices linearly, with the same soundness specification. -/

namespace Zpd.FzpdM2.ExamplesF3

/-- Conjunction of a Boolean predicate over `Fin n`, evaluated on the explicit
list `List.finRange n`. -/
def allFinFast (n : Nat) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

/-- Soundness of `allFinFast`: a true conjunction validates every index. -/
lemma allFinFast_spec {n : Nat} {p : Fin n → Bool}
    (h : allFinFast n p = true) : ∀ i : Fin n, p i = true := by
  rw [allFinFast, List.all_eq_true] at h
  intro i
  exact h i (List.mem_finRange i)

end Zpd.FzpdM2.ExamplesF3
