import Research.Zpd.Support4ExampleData

/-!
# Row-block decomposition for common-zero checks

The common-zero certificate is checked in eight blocks of thirty points.  The
pointwise specification and the assembly lemma are generic: they apply to any
support and any 240-point coded certificate, so the same decomposition can be
reused for other support-four forms.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- The common-zero equations whose point lies in one 30-row block. -/
def commonZeroBlockCheck (S : Finset (Fin 24))
    (C : TriangularZeroCert 240) (b : Fin 8) : Bool :=
  allFinFast 30 fun k => decide (∀ j ∈ S, wordVec j (C.zeros (triIndexOf b k)) = zeroVec)

/-- A checked block gives the common-zero equation at each of its points. -/
lemma commonZeroBlockCheck_spec {S : Finset (Fin 24)}
    {C : TriangularZeroCert 240} {b : Fin 8}
    (h : commonZeroBlockCheck S C b = true) (k : Fin 30) :
    ∀ j ∈ S, wordVec j (C.zeros (triIndexOf b k)) = zeroVec := by
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Eight checked blocks prove the full linear-list common-zero check. -/
lemma commonZeroCheckFast_of_commonZeroBlocks {S : Finset (Fin 24)}
    {C : TriangularZeroCert 240}
    (h : ∀ b, commonZeroBlockCheck S C b = true) :
    commonZeroCheckFast S C = true := by
  apply allFinFast_intro
  intro i
  apply decide_eq_true
  have hv := commonZeroBlockCheck_spec (h (triBlockOf i)) (triSlotOf i)
  rwa [triIndexOf_block_slot] at hv

#print axioms Zpd.FzpdM2.Sparse4.commonZeroBlockCheck
#print axioms Zpd.FzpdM2.Sparse4.commonZeroBlockCheck_spec
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheckFast_of_commonZeroBlocks

end Zpd.FzpdM2.Sparse4
