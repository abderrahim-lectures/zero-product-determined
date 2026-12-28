import Research.Zpd.Support4ExampleData

/-!
# Fine row decomposition for large triangular checks

Five-row blocks bound kernel memory on the later rows of a 240-point triangular
certificate.  The index and specification lemmas are generic and can be reused
for any coded certificate of the same size.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Flat index of row `k` in a five-row block `b`. -/
def triFineIndexOf (b : Fin 48) (k : Fin 5) : Fin 240 :=
  ⟨5 * b.val + k.val, by exact by omega⟩

/-- The five-row block containing a flat row index. -/
def triFineBlockOf (i : Fin 240) : Fin 48 :=
  ⟨i.val / 5, by exact by omega⟩

/-- The position of a flat row index within its five-row block. -/
def triFineSlotOf (i : Fin 240) : Fin 5 :=
  ⟨i.val % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩

/-- Fine block and slot coordinates reconstruct the original row index. -/
lemma triFineIndexOf_block_slot (i : Fin 240) :
    triFineIndexOf (triFineBlockOf i) (triFineSlotOf i) = i := by
  apply Fin.ext
  change 5 * (i.val / 5) + i.val % 5 = i.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod' i.val 5

/-- The triangular equations whose right-hand point lies in one five-row block. -/
def triFineCheck (C : TriangularZeroCert 240) (b : Fin 48) : Bool :=
  allFinFast 5 fun k => allFinFast 240 fun j =>
    if j < triFineIndexOf b k then
      decide (evalTermsFast (C.tests j) (C.zeros (triFineIndexOf b k)) = 0)
    else true

/-- Pointwise specification of one checked five-row triangular block. -/
lemma triCheckFast_of_triFineBlock {C : TriangularZeroCert 240} {b : Fin 48}
    (h : triFineCheck C b = true) {k : Fin 5} {j : Fin 240}
    (hji : j < triFineIndexOf b k) :
    evalTerms (C.tests j) (C.zeros (triFineIndexOf b k)) = 0 := by
  have hij := allFinFast_spec (allFinFast_spec h k) j
  rw [ite_eq_left hji] at hij
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true hij

#print axioms Zpd.FzpdM2.Sparse4.triFineIndexOf
#print axioms Zpd.FzpdM2.Sparse4.triFineBlockOf
#print axioms Zpd.FzpdM2.Sparse4.triFineSlotOf
#print axioms Zpd.FzpdM2.Sparse4.triFineIndexOf_block_slot
#print axioms Zpd.FzpdM2.Sparse4.triFineCheck
#print axioms Zpd.FzpdM2.Sparse4.triCheckFast_of_triFineBlock

end Zpd.FzpdM2.Sparse4
