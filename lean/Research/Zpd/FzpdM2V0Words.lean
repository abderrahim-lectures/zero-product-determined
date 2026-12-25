/-!
# Word contractions for the scalar-blind space `V_0`

This file starts the proof of `lem:v0-dim`.  It defines the contraction maps
`redIdx i` on the 24 quartic words and proves `word4_contract`: contracting a
quartic word at slot `i` produces the tabulated ternary word.
-/

import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdM2Deg3

open scoped BigOperators
open Matrix

namespace Zpd.FZPDM2.V0Dim

variable {F : Type*} [Field F]

/-- Index of a four-slot position in the three slots remaining after `i`. -/
def shiftIdx (i : Fin 4) (k : Fin 4) : Fin 3 :=
  ⟨if k.val < i.val then k.val else k.val - 1, by
    have hk : k.val < 4 := k.isLt
    have hi : i.val < 4 := i.isLt
    split_ifs with h
    · exact Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hi)
    · exact Nat.lt_of_le_of_lt
        (Nat.sub_le_sub_right (Nat.le_of_lt_succ hk) 1) (by norm_num)⟩

/-- The ternary word obtained by deleting slot zero from a quartic word. -/
def redIdx0 : Fin 24 → Fin 6 := ![0,1,5,4,2,3,0,1,0,0,1,1,5,4,5,5,4,4,2,3,2,2,3,3]
/-- The ternary word obtained by deleting slot one from a quartic word. -/
def redIdx1 : Fin 24 → Fin 6 := ![0,1,0,0,1,1,0,1,5,4,2,3,5,5,5,4,4,4,2,2,2,3,3,3]
/-- The ternary word obtained by deleting slot two from a quartic word. -/
def redIdx2 : Fin 24 → Fin 6 := ![0,0,0,1,1,1,5,5,5,4,4,4,0,1,5,4,2,3,2,2,3,3,2,3]
/-- The ternary word obtained by deleting slot three from a quartic word. -/
def redIdx3 : Fin 24 → Fin 6 := ![0,0,1,1,0,1,5,5,4,4,5,4,2,2,3,3,2,3,0,1,5,4,2,3]
/-- Delete the indicated slot and identify the resulting ternary word. -/
def redIdx : Fin 4 → Fin 24 → Fin 6 :=
  fun i => match i with
    | 0 => redIdx0
    | 1 => redIdx1
    | 2 => redIdx2
    | _ => redIdx3

/-- Contracting a quartic word at `i` gives the tabulated ternary word. -/
lemma word4_contract (i : Fin 4) (k : Fin 24) (x : Fin 3 → Zpd.M2 F) :
    Zpd.M2Deg4.word4 k
        (fun j => if j = i then (1 : Zpd.M2 F) else x (shiftIdx i j)) =
      Zpd.wordEval F (Zpd.w (redIdx i k)) x := by
  fin_cases i <;> fin_cases k <;>
    simp [Zpd.M2Deg4.word4, Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4,
      redIdx, redIdx0, redIdx1, redIdx2, redIdx3, shiftIdx,
      Zpd.wordEval, Zpd.w_zero, Zpd.w_one, Zpd.w_two, Zpd.w_three,
      Zpd.w_four, Zpd.w_five, Zpd.pv1_0, Zpd.pv1_1, Zpd.pv1_2,
      Zpd.pv2_0, Zpd.pv2_1, Zpd.pv2_2, Zpd.pv3_0, Zpd.pv3_1, Zpd.pv3_2,
      Zpd.pv4_0, Zpd.pv4_1, Zpd.pv4_2, Zpd.pv5_0, Zpd.pv5_1, Zpd.pv5_2,
      Zpd.pv6_0, Zpd.pv6_1, Zpd.pv6_2, Matrix.one_mul, Matrix.mul_one]

end Zpd.FZPDM2.V0Dim
