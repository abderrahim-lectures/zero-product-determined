import Research.Zpd.F4LiftC3.Block0
import Research.Zpd.F4LiftC3.Block1
import Research.Zpd.F4LiftC3.Block2
import Research.Zpd.F4LiftC3.Block3
import Research.Zpd.F4LiftC3.Block4
import Research.Zpd.F4LiftC3.Block5
import Research.Zpd.F4LiftC3.Block6
import Research.Zpd.F4LiftC3.Block7
import Research.Zpd.F4LiftC3.Block8
import Research.Zpd.F4LiftC3.Block9
import Research.Zpd.F4LiftC3.Block10
import Research.Zpd.F4LiftC3.Block11
import Research.Zpd.F4LiftC3.Block12
import Research.Zpd.F4LiftC3.Block13
import Research.Zpd.F4LiftC3.Block14
import Research.Zpd.F4LiftC3.Block15
import Research.Zpd.FzpdM2ExamplesF4Dimensions

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.F4Arithmetic
open Module

namespace Zpd.FzpdM2.F4LiftCount

open ExamplesF4 ExamplesF4Code F4Arithmetic.F4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Sparse evaluation agrees with the paper's evaluation for mask `0xc3`. -/
lemma evalA_c3 (x : Fin 4 → M2 F4) : evalA c3Terms x = eval4 c3Alpha x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  norm_num [evalA, c3Terms, c3Alpha, List.foldr, F4.decode] <;> simp only [add_assoc]

/-- Every generated zero block is kernel-checked. -/
lemma c3ZeroBlocks_true (b : Fin 16) : ZeroBlock c3Terms c3Z b = true := by
  fin_cases b
  · exact c3ZeroBlock0_true
  · exact c3ZeroBlock1_true
  · exact c3ZeroBlock2_true
  · exact c3ZeroBlock3_true
  · exact c3ZeroBlock4_true
  · exact c3ZeroBlock5_true
  · exact c3ZeroBlock6_true
  · exact c3ZeroBlock7_true
  · exact c3ZeroBlock8_true
  · exact c3ZeroBlock9_true
  · exact c3ZeroBlock10_true
  · exact c3ZeroBlock11_true
  · exact c3ZeroBlock12_true
  · exact c3ZeroBlock13_true
  · exact c3ZeroBlock14_true
  · exact c3ZeroBlock15_true

/-- Every generated triangular block is kernel-checked. -/
lemma c3TriBlocks_true (b : Fin 16) : TriBlock c3Z c3Forms b = true := by
  fin_cases b
  · exact c3TriBlock0_true
  · exact c3TriBlock1_true
  · exact c3TriBlock2_true
  · exact c3TriBlock3_true
  · exact c3TriBlock4_true
  · exact c3TriBlock5_true
  · exact c3TriBlock6_true
  · exact c3TriBlock7_true
  · exact c3TriBlock8_true
  · exact c3TriBlock9_true
  · exact c3TriBlock10_true
  · exact c3TriBlock11_true
  · exact c3TriBlock12_true
  · exact c3TriBlock13_true
  · exact c3TriBlock14_true
  · exact c3TriBlock15_true

/-- Four matrix-unit tuples used to certify image rank four. -/
def c3ImageX : Fin 4 → Fin 4 → M2 F4 :=
  ![![mE00 F4,mE01 F4,mE00 F4,mE10 F4],
    ![mE00 F4,mE01 F4,mE01 F4,mE10 F4],
    ![mE00 F4,mE10 F4,mE01 F4,mE10 F4],
    ![mE00 F4,mE10 F4,mE00 F4,mE01 F4]]

/-- Evaluation matrix on the four rank-certifying tuples. -/
noncomputable def c3EvalMat : Matrix (Fin 4) (Fin 4) F4 :=
  fun k r => entryForms F4 c3Alpha r (c3ImageX k)

/-- The four image vectors are the matrix units in their natural order. -/
lemma c3EvalMat_entries : c3EvalMat = !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [c3EvalMat, c3ImageX, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply, Zpd.M2Paper.entryCoord,
      LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  all_goals norm_num [c3Alpha, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    mE00, mE01, mE10, mE11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  all_goals rfl

/-- The identity is a left inverse of the evaluation matrix. -/
def c3InvTable : Matrix (Fin 4) (Fin 4) F4 :=
  !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]

/-- The four matrix-entry forms in `U_f` are independent. -/
lemma linearIndependent_entry_c3 : LinearIndependent F4 (entryForms F4 c3Alpha) := by
  apply linearIndependent_of_eval_leftInverse _ c3ImageX c3InvTable
  intro i j
  change (∑ k, c3InvTable i k * c3EvalMat k j) = if i = j then 1 else 0
  rw [c3EvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [c3InvTable, Fin.sum_univ_four]

/-- The image rank of mask `0xc3` is four. -/
lemma rf_c3 : rf (coeffP4 c3Alpha) = 4 := by
  rw [rf_eq_finrank_Uf]
  exact finrank_Uf_eq_four _ linearIndependent_entry_c3

/-- The binary quartic mask `0xc3` becomes positive over `F₄`. -/
theorem isFZPD4_c3 : IsFZPD4 c3Alpha :=
  isFZPD4_of_blocks evalA_c3 c3ZeroBlocks_true c3TriBlocks_true rf_c3

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.evalA_c3
#print axioms Zpd.FzpdM2.F4LiftCount.c3ZeroBlocks_true
#print axioms Zpd.FzpdM2.F4LiftCount.c3TriBlocks_true
#print axioms Zpd.FzpdM2.F4LiftCount.c3ImageX
#print axioms Zpd.FzpdM2.F4LiftCount.c3EvalMat
#print axioms Zpd.FzpdM2.F4LiftCount.c3EvalMat_entries
#print axioms Zpd.FzpdM2.F4LiftCount.c3InvTable
#print axioms Zpd.FzpdM2.F4LiftCount.linearIndependent_entry_c3
#print axioms Zpd.FzpdM2.F4LiftCount.rf_c3
#print axioms Zpd.FzpdM2.F4LiftCount.isFZPD4_c3
