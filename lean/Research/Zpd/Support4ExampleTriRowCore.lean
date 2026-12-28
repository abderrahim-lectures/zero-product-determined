import Research.Zpd.Support4ExampleTriFineCore

/-!
# Single-row triangular checks

The final rows of the concrete certificate have larger sparse test terms.  A
single-row checker keeps their kernel reductions independent and bounded.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- All strict lower-triangular entries in one row. -/
def triRowCheck (C : TriangularZeroCert 240) (i : Fin 240) : Bool :=
  allFinFast 240 fun j =>
    if j < i then decide (evalTermsFast (C.tests j) (C.zeros i) = 0) else true

/-- A checked row gives each of its strict lower-triangular equations. -/
lemma triCheckFast_of_triRowCheck {C : TriangularZeroCert 240} {i : Fin 240}
    (h : triRowCheck C i = true) {j : Fin 240} (hji : j < i) :
    evalTerms (C.tests j) (C.zeros i) = 0 := by
  have hij := allFinFast_spec h j
  rw [ite_eq_left hji] at hij
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true hij

#print axioms Zpd.FzpdM2.Sparse4.triRowCheck
#print axioms Zpd.FzpdM2.Sparse4.triCheckFast_of_triRowCheck

end Zpd.FzpdM2.Sparse4
