import Research.Zpd.Support4ExampleTriRowCore

/-!
# Assembly of fine triangular blocks

This module relates the 30-row and five-row index systems.  It proves that
five checked rows give a fine block and that six fine blocks give an original
30-row block.  No concrete certificate is assumed.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Five individually checked rows prove their common fine-block check. -/
lemma triFineCheck_of_triRows {C : TriangularZeroCert 240} {b : Fin 48}
    (h : ∀ k : Fin 5, triRowCheck C (triFineIndexOf b k) = true) :
    triFineCheck C b = true := by
  apply allFinFast_intro
  intro k
  apply allFinFast_intro
  intro j
  by_cases hji : j < triFineIndexOf b k
  · rw [ite_eq_left hji]
    have hv := triCheckFast_of_triRowCheck (h k) hji
    apply decide_eq_true
    rw [evalTermsFast_eq]
    exact hv
  · rw [ite_eq_right hji]

/-- The fine block containing one of six groups in a 30-row block. -/
def triFineOfCoarse (b : Fin 8) (k : Fin 6) : Fin 48 :=
  ⟨6 * b.val + k.val, by exact by omega⟩

/-- Fine coordinates for an arbitrary row of a 30-row block. -/
def triFineGroupOfCoarse (k : Fin 30) : Fin 6 :=
  ⟨k.val / 5, by exact by omega⟩

/-- The position within that fine group. -/
def triFineSlotOfCoarse (k : Fin 30) : Fin 5 :=
  ⟨k.val % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩

/-- Coarse and fine row coordinates describe the same flat index. -/
lemma triFineIndexOf_coarse_eq (b : Fin 8) (k : Fin 30) :
    triFineIndexOf (triFineOfCoarse b (triFineGroupOfCoarse k))
      (triFineSlotOfCoarse k) = triIndexOf b k := by
  apply Fin.ext
  change 5 * (6 * b.val + k.val / 5) + k.val % 5 = 30 * b.val + k.val
  have hdiv := Nat.div_add_mod' k.val 5
  calc
    5 * (6 * b.val + k.val / 5) + k.val % 5
        = 5 * (6 * b.val) + (5 * (k.val / 5) + k.val % 5) := by
            rw [Nat.mul_add, Nat.add_assoc]
    _ = 5 * (6 * b.val) + (k.val / 5 * 5 + k.val % 5) := by
            rw [Nat.mul_comm 5 (k.val / 5)]
    _ = 5 * (6 * b.val) + k.val := by
            rw [hdiv]
    _ = 30 * b.val + k.val := by
            rw [← Nat.mul_assoc]

/-- Six checked fine blocks prove the original 30-row block check. -/
lemma triBlockCheck_of_triFineBlocks {C : TriangularZeroCert 240} {b : Fin 8}
    (h : ∀ k : Fin 6, triFineCheck C (triFineOfCoarse b k) = true) :
    triBlockCheck C b = true := by
  apply allFinFast_intro
  intro k
  apply allFinFast_intro
  intro j
  by_cases hji : j < triIndexOf b k
  · rw [ite_eq_left hji]
    have hlt : j < triFineIndexOf (triFineOfCoarse b (triFineGroupOfCoarse k))
        (triFineSlotOfCoarse k) := by
      rw [triFineIndexOf_coarse_eq]
      exact hji
    have hv := triCheckFast_of_triFineBlock
      (h (triFineGroupOfCoarse k)) hlt
    rw [triFineIndexOf_coarse_eq] at hv
    apply decide_eq_true
    rw [evalTermsFast_eq]
    exact hv
  · rw [ite_eq_right hji]

#print axioms Zpd.FzpdM2.Sparse4.triFineCheck_of_triRows
#print axioms Zpd.FzpdM2.Sparse4.triFineOfCoarse
#print axioms Zpd.FzpdM2.Sparse4.triFineGroupOfCoarse
#print axioms Zpd.FzpdM2.Sparse4.triFineSlotOfCoarse
#print axioms Zpd.FzpdM2.Sparse4.triFineIndexOf_coarse_eq
#print axioms Zpd.FzpdM2.Sparse4.triBlockCheck_of_triFineBlocks

end Zpd.FzpdM2.Sparse4
