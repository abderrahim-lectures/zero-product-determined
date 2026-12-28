import Research.Zpd.F2NegStack

/-!
# Sliced verification of packed binary row factors

The monolithic packed check traverses all 4096 first-three-matrix triples in
one kernel reduction.  This module exposes the same Boolean computation one
first-matrix code at a time, and proves that sixteen successful slices are
exactly the original packed check.  No semantic assumption is added.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.Squarefree4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.F2NegCert

/-- A finite Boolean predicate holds when every one of its pointwise values is
`true`.  This is the converse direction of `allFin_spec`. -/
lemma allFin_true_of_forall {n : Nat} {p : Fin n → Bool}
    (h : ∀ i, p i = true) : allFin n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allFin, ih (fun i => h i.castSucc), h (Fin.last n)]
      rfl

/-- The packed row-factor check restricted to one first-matrix code. -/
def packedCheckTSlice (c : Fin 24 → Bool) (supp : List (Fin 256))
    (factors : Nat) (a : Fin 16) : Bool :=
  allFin 16 fun b => allFin 16 fun d => allFin 4 fun r =>
    decide (xorFin 4 (fun s => Nat.testBit
      (factorAt factors a b d &&& (codedPackT c a b d >>> (4 * r.val))) s.val) =
      ellBits supp a.val b.val d.val r)

/-- The sixteen first-matrix slices recombine into the original packed check. -/
theorem packedCheckT_of_slices {c : Fin 24 → Bool} {supp : List (Fin 256)}
    {factors : Nat} (h : ∀ a, packedCheckTSlice c supp factors a = true) :
    packedCheckT c supp factors = true := by
  exact allFin_true_of_forall h

#print axioms Zpd.FZPDM2.F2NegCert.allFin_true_of_forall
#print axioms Zpd.FZPDM2.F2NegCert.packedCheckTSlice
#print axioms Zpd.FZPDM2.F2NegCert.packedCheckT_of_slices

end Zpd.FZPDM2.F2NegCert
