import Research.Zpd.Support4ExampleData

/-!
# Row decomposition for residual-on-common cross checks

Each residual test is checked against all 240 common points in an independent
module.  The assembly lemma is generic for a 240-point common block and a
12-point residual block.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- One residual test evaluated on every common zero. -/
def crossRowCheck (common : TriangularZeroCert 240)
    (residual : TriangularZeroCert 12) (i : Fin 12) : Bool :=
  allFinFast 240 fun k =>
    decide (evalTermsFast (residual.tests i) (common.zeros k) = 0)

/-- A checked cross row gives every one of its coded equations. -/
lemma crossRowCheck_spec {common : TriangularZeroCert 240}
    {residual : TriangularZeroCert 12} {i : Fin 12}
    (h : crossRowCheck common residual i = true) (k : Fin 240) :
    evalTerms (residual.tests i) (common.zeros k) = 0 := by
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Twelve checked cross rows prove the full fast cross check. -/
lemma crossCheckFast_of_crossRows {common : TriangularZeroCert 240}
    {residual : TriangularZeroCert 12}
    (h : ∀ i, crossRowCheck common residual i = true) :
    crossCheckFast common residual = true := by
  apply allFinFast_intro
  intro i
  exact h i

#print axioms Zpd.FzpdM2.Sparse4.crossRowCheck
#print axioms Zpd.FzpdM2.Sparse4.crossRowCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.crossCheckFast_of_crossRows

end Zpd.FzpdM2.Sparse4
