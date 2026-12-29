import Research.Zpd.Support4SecondData

/-!
# Block interfaces for the support-`{0,7,16,23}` certificate

The 242 common rows are partitioned into eleven consecutive 22-row blocks.
Each interface below turns one checked block into pointwise equations and then
reconstructs the corresponding full `allFinFast` check.  Thus every large
Boolean reduction can be kernel-checked in a separate small module.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Introduction rule for the linear-list conjunction used by this package. -/
lemma allFinFast_intro_second {n : ℕ} {p : Fin n → Bool}
    (h : ∀ i, p i = true) : allFinFast n p = true := by
  rw [allFinFast, List.all_eq_true]
  intro i _hi
  exact h i

/-- Flat index of row `k` in common block `b`. -/
def secondIndex (b : Fin 11) (k : Fin 22) : Fin 242 :=
  ⟨22 * b.val + k.val, by exact by omega⟩

/-- The common block containing a flat row index. -/
def secondBlockOf (i : Fin 242) : Fin 11 :=
  ⟨i.val / 22, by exact by omega⟩

/-- The position of a flat row within its common block. -/
def secondSlotOf (i : Fin 242) : Fin 22 :=
  ⟨i.val % 22, Nat.mod_lt _ (Nat.zero_lt_succ 21)⟩

/-- Block and slot coordinates reconstruct every flat common-row index. -/
lemma secondIndex_block_slot (i : Fin 242) :
    secondIndex (secondBlockOf i) (secondSlotOf i) = i := by
  apply Fin.ext
  change 22 * (i.val / 22) + i.val % 22 = i.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod' i.val 22

/-- The common-word zero check restricted to one 22-row block. -/
def commonZeroBlock071623 (b : Fin 11) : Bool :=
  allFinFast 22 fun k => decide (∀ j ∈ support071623,
    wordVec j (common071623.zeros (secondIndex b k)) = zeroVec)

/-- One checked common-zero block gives all of its word equations. -/
lemma commonZeroBlock071623_spec {b : Fin 11}
    (h : commonZeroBlock071623 b = true) (k : Fin 22) :
    ∀ j ∈ support071623,
      wordVec j (common071623.zeros (secondIndex b k)) = zeroVec := by
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Eleven checked blocks prove the full fast common-zero check. -/
lemma commonZeroCheckFast071623_of_blocks
    (h : ∀ b, commonZeroBlock071623 b = true) :
    commonZeroCheckFast support071623 common071623 = true := by
  apply allFinFast_intro_second
  intro i
  have hi := commonZeroBlock071623_spec (h (secondBlockOf i)) (secondSlotOf i)
  rw [secondIndex_block_slot] at hi
  exact decide_eq_true hi

/-- The diagonal check restricted to one 22-row common block. -/
def commonDiagBlock071623 (b : Fin 11) : Bool :=
  allFinFast 22 fun k => decide
    (evalTermsFast (common071623.tests (secondIndex b k))
      (common071623.zeros (secondIndex b k)) = 1)

/-- One checked diagonal block gives all of its diagonal equations. -/
lemma commonDiagBlock071623_spec {b : Fin 11}
    (h : commonDiagBlock071623 b = true) (k : Fin 22) :
    evalTerms (common071623.tests (secondIndex b k))
      (common071623.zeros (secondIndex b k)) = 1 := by
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Eleven checked blocks prove the full fast diagonal check. -/
lemma commonDiagCheckFast071623_of_blocks
    (h : ∀ b, commonDiagBlock071623 b = true) :
    diagCheckFast common071623 = true := by
  apply allFinFast_intro_second
  intro i
  have hi := commonDiagBlock071623_spec (h (secondBlockOf i)) (secondSlotOf i)
  rw [secondIndex_block_slot] at hi
  rw [evalTermsFast_eq]
  exact decide_eq_true hi

/-- Flat index of row `k` in the finer triangular block `b`. -/
def triFineIndex (b : Fin 22) (k : Fin 11) : Fin 242 :=
  ⟨11 * b.val + k.val, by exact by omega⟩

/-- The finer triangular block containing a flat common-row index. -/
def secondTriBlockOf (i : Fin 242) : Fin 22 :=
  ⟨i.val / 11, by exact by omega⟩

/-- The position of a flat row within its finer triangular block. -/
def secondTriSlotOf (i : Fin 242) : Fin 11 :=
  ⟨i.val % 11, Nat.mod_lt _ (Nat.zero_lt_succ 10)⟩

/-- Fine block and slot coordinates reconstruct every common-row index. -/
lemma secondTriIndex_block_slot (i : Fin 242) :
    triFineIndex (secondTriBlockOf i) (secondTriSlotOf i) = i := by
  apply Fin.ext
  change 11 * (i.val / 11) + i.val % 11 = i.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod' i.val 11

/-- The strict triangular check for one individual common row. -/
def commonTriRow071623 (i : Fin 242) : Bool :=
  allFinFast 242 fun j =>
    if j < i then
      decide (evalTermsFast (common071623.tests j) (common071623.zeros i) = 0)
    else true

/-- The strict triangular check restricted to one finer 11-row block. -/
def commonTriFine071623 (b : Fin 22) : Bool :=
  allFinFast 11 fun k => allFinFast 242 fun j =>
    if j < triFineIndex b k then
      decide (evalTermsFast (common071623.tests j)
        (common071623.zeros (triFineIndex b k)) = 0)
    else true

/-- Eleven checked individual rows assemble one fine triangular block. -/
lemma commonTriFine071623_of_rows {b : Fin 22}
    (h : ∀ k, commonTriRow071623 (triFineIndex b k) = true) :
    commonTriFine071623 b = true := by
  apply allFinFast_intro_second
  intro k
  exact h k

/-- One checked fine triangular block gives its lower-triangular equations. -/
lemma commonTriFine071623_spec {b : Fin 22}
    (h : commonTriFine071623 b = true) {k : Fin 11} {j : Fin 242}
    (hji : j < triFineIndex b k) :
    evalTerms (common071623.tests j)
      (common071623.zeros (triFineIndex b k)) = 0 := by
  have hij := allFinFast_spec (allFinFast_spec h k) j
  rw [ite_eq_left hji] at hij
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true hij

/-- Twenty-two checked fine blocks prove the full fast triangular check. -/
lemma commonTriCheckFast071623_of_fine
    (h : ∀ b, commonTriFine071623 b = true) :
    triCheckFast common071623 = true := by
  apply allFinFast_intro_second
  intro i
  apply allFinFast_intro_second
  intro j
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    have hlt : j < triFineIndex (secondTriBlockOf i) (secondTriSlotOf i) := by
      rw [secondTriIndex_block_slot]
      exact hji
    have hv := commonTriFine071623_spec (h (secondTriBlockOf i)) hlt
    rw [secondTriIndex_block_slot] at hv
    rw [evalTermsFast_eq]
    exact decide_eq_true hv
  · rw [ite_eq_right hji]

/-- The cross check between one residual row and every common zero. -/
def residualCrossRow071623 (i : Fin 10) : Bool :=
  allFinFast 242 fun k => decide
    (evalTermsFast (residual071623.tests i) (common071623.zeros k) = 0)

/-- One checked residual cross row vanishes on every common zero. -/
lemma residualCrossRow071623_spec {i : Fin 10}
    (h : residualCrossRow071623 i = true) (k : Fin 242) :
    evalTerms (residual071623.tests i) (common071623.zeros k) = 0 := by
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Flat index of row `k` in residual-cross half `b`. -/
def crossHalfIndex (b : Fin 2) (k : Fin 121) : Fin 242 :=
  ⟨121 * b.val + k.val, by exact by omega⟩

/-- The residual-cross half containing a flat common-row index. -/
def crossHalfOf (i : Fin 242) : Fin 2 :=
  ⟨i.val / 121, by exact by omega⟩

/-- The position of a common row within its residual-cross half. -/
def crossHalfSlotOf (i : Fin 242) : Fin 121 :=
  ⟨i.val % 121, Nat.mod_lt _ (Nat.zero_lt_succ 120)⟩

/-- Half and slot coordinates reconstruct every common-row index. -/
lemma crossHalfIndex_block_slot (i : Fin 242) :
    crossHalfIndex (crossHalfOf i) (crossHalfSlotOf i) = i := by
  apply Fin.ext
  change 121 * (i.val / 121) + i.val % 121 = i.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod' i.val 121

/-- The cross check between one residual row and one half of the common rows. -/
def residualCrossHalf071623 (i : Fin 10) (b : Fin 2) : Bool :=
  allFinFast 121 fun k => decide
    (evalTermsFast (residual071623.tests i)
      (common071623.zeros (crossHalfIndex b k)) = 0)

/-- One checked residual half-row vanishes on each of its common zeros. -/
lemma residualCrossHalf071623_spec {i : Fin 10} {b : Fin 2}
    (h : residualCrossHalf071623 i b = true) (k : Fin 121) :
    evalTerms (residual071623.tests i)
      (common071623.zeros (crossHalfIndex b k)) = 0 := by
  rw [← evalTermsFast_eq]
  exact of_decide_eq_true (allFinFast_spec h k)

/-- Two checked half-rows prove one complete residual cross row. -/
lemma residualCrossRow071623_of_halves {i : Fin 10}
    (h : ∀ b, residualCrossHalf071623 i b = true) :
    residualCrossRow071623 i = true := by
  apply allFinFast_intro_second
  intro k
  have hv := residualCrossHalf071623_spec (h (crossHalfOf k)) (crossHalfSlotOf k)
  rw [crossHalfIndex_block_slot] at hv
  rw [evalTermsFast_eq]
  exact decide_eq_true hv

/-- Ten checked residual cross rows prove the full fast cross check. -/
lemma crossCheckFast071623_of_rows
    (h : ∀ i, residualCrossRow071623 i = true) :
    crossCheckFast common071623 residual071623 = true := by
  apply allFinFast_intro_second
  intro i
  apply allFinFast_intro_second
  intro k
  have hv := residualCrossRow071623_spec (h i) k
  rw [evalTermsFast_eq]
  exact decide_eq_true hv

end Zpd.FzpdM2.Sparse4
