import Research.Zpd.Support4ExampleCrossRowCore

/-!
# Thirty-point decomposition of cross rows

The common-point axis of a cross row is divided into the same eight 30-point
blocks as the common-zero certificate.  This avoids a monolithic 240-point
reduction for residual tests with many terms.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- One residual test on the common points in a 30-row block. -/
def crossFineCheck (common : TriangularZeroCert 240)
    (residual : TriangularZeroCert 12) (i : Fin 12) (b : Fin 8) : Bool :=
  allFinFast 30 fun k =>
    decide (evalTermsFast (residual.tests i) (common.zeros (triIndexOf b k)) = 0)

/-- Pointwise specification of a checked 30-point cross block. -/
lemma crossFineCheck_spec {common : TriangularZeroCert 240}
    {residual : TriangularZeroCert 12} {i : Fin 12} {b : Fin 8}
    (h : crossFineCheck common residual i b = true) (k : Fin 30) :
    evalTermsFast (residual.tests i) (common.zeros (triIndexOf b k)) = 0 := by
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Eight checked cross blocks prove the corresponding full cross row. -/
lemma crossRowCheck_of_crossFineBlocks {common : TriangularZeroCert 240}
    {residual : TriangularZeroCert 12} {i : Fin 12}
    (h : ∀ b, crossFineCheck common residual i b = true) :
    crossRowCheck common residual i = true := by
  apply allFinFast_intro
  intro k
  apply decide_eq_true
  have hv := crossFineCheck_spec (h (triBlockOf k)) (triSlotOf k)
  rwa [triIndexOf_block_slot] at hv

#print axioms Zpd.FzpdM2.Sparse4.crossFineCheck
#print axioms Zpd.FzpdM2.Sparse4.crossFineCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.crossRowCheck_of_crossFineBlocks

end Zpd.FzpdM2.Sparse4
