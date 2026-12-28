import Research.Zpd.F4LiftP000006.Block0
import Research.Zpd.F4LiftP000006.Block1
import Research.Zpd.F4LiftP000006.Block2
import Research.Zpd.F4LiftP000006.Block3
import Research.Zpd.F4LiftP000006.Block4
import Research.Zpd.F4LiftP000006.Block5
import Research.Zpd.F4LiftP000006.Block6
import Research.Zpd.F4LiftP000006.Block7
import Research.Zpd.F4LiftP000006.Block8
import Research.Zpd.F4LiftP000006.Block9
import Research.Zpd.F4LiftP000006.Block10
import Research.Zpd.F4LiftP000006.Block11
import Research.Zpd.F4LiftP000006.Block12
import Research.Zpd.F4LiftP000006.Block13
import Research.Zpd.F4LiftP000006.Block14
import Research.Zpd.F4LiftP000006.Block15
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

/-- Sparse evaluation agrees with the paper's evaluation for mask `0x000006`. -/
lemma evalA_p000006 (x : Fin 4 → M2 F4) : evalA p000006Terms x = eval4 p000006Alpha x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  norm_num [evalA, p000006Terms, p000006Alpha, List.foldr, F4.decode] <;> simp only [add_assoc]

/-- Every generated zero block is kernel-checked. -/
lemma p000006ZeroBlocks_true (b : Fin 16) : ZeroBlock p000006Terms p000006Z b = true := by
  fin_cases b
  · exact p000006ZeroBlock0_true
  · exact p000006ZeroBlock1_true
  · exact p000006ZeroBlock2_true
  · exact p000006ZeroBlock3_true
  · exact p000006ZeroBlock4_true
  · exact p000006ZeroBlock5_true
  · exact p000006ZeroBlock6_true
  · exact p000006ZeroBlock7_true
  · exact p000006ZeroBlock8_true
  · exact p000006ZeroBlock9_true
  · exact p000006ZeroBlock10_true
  · exact p000006ZeroBlock11_true
  · exact p000006ZeroBlock12_true
  · exact p000006ZeroBlock13_true
  · exact p000006ZeroBlock14_true
  · exact p000006ZeroBlock15_true

/-- Every generated triangular block is kernel-checked. -/
lemma p000006TriBlocks_true (b : Fin 16) : TriBlock p000006Z p000006Forms b = true := by
  fin_cases b
  · exact p000006TriBlock0_true
  · exact p000006TriBlock1_true
  · exact p000006TriBlock2_true
  · exact p000006TriBlock3_true
  · exact p000006TriBlock4_true
  · exact p000006TriBlock5_true
  · exact p000006TriBlock6_true
  · exact p000006TriBlock7_true
  · exact p000006TriBlock8_true
  · exact p000006TriBlock9_true
  · exact p000006TriBlock10_true
  · exact p000006TriBlock11_true
  · exact p000006TriBlock12_true
  · exact p000006TriBlock13_true
  · exact p000006TriBlock14_true
  · exact p000006TriBlock15_true

/-- Four matrix-unit tuples used to certify image rank four. -/
def p000006ImageX : Fin 4 → Fin 4 → M2 F4 :=
  ![![mE00 F4,mE00 F4,mE00 F4,mE01 F4],
    ![mE00 F4,mE00 F4,mE10 F4,mE01 F4],
    ![mE10 F4,mE00 F4,mE00 F4,mE01 F4],
    ![mE10 F4,mE00 F4,mE10 F4,mE01 F4]]

/-- Evaluation matrix on the four rank-certifying tuples. -/
noncomputable def p000006EvalMat : Matrix (Fin 4) (Fin 4) F4 :=
  fun k r => entryForms F4 p000006Alpha r (p000006ImageX k)

/-- The four image vectors are the four matrix units in a permuted order. -/
lemma p000006EvalMat_entries : p000006EvalMat =
    !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [p000006EvalMat, p000006ImageX, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply, Zpd.M2Paper.entryCoord,
      LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  all_goals norm_num [p000006Alpha, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    mE00, mE01, mE10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  all_goals rfl

/-- Left inverse of the evaluation matrix. -/
def p000006InvTable : Matrix (Fin 4) (Fin 4) F4 :=
  !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]

/-- The four matrix-entry forms in `U_f` are independent. -/
lemma linearIndependent_entry_p000006 : LinearIndependent F4 (entryForms F4 p000006Alpha) := by
  apply linearIndependent_of_eval_leftInverse _ p000006ImageX p000006InvTable
  intro i j
  change (∑ k, p000006InvTable i k * p000006EvalMat k j) = if i = j then 1 else 0
  rw [p000006EvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [p000006InvTable, Fin.sum_univ_four]

/-- The image rank of mask `0x000006` is four. -/
lemma rf_p000006 : rf (coeffP4 p000006Alpha) = 4 := by
  rw [rf_eq_finrank_Uf]
  exact finrank_Uf_eq_four _ linearIndependent_entry_p000006

/-- The binary quartic mask `0x000006` becomes positive over `F₄`. -/
theorem isFZPD4_p000006 : IsFZPD4 p000006Alpha :=
  isFZPD4_of_blocks evalA_p000006 p000006ZeroBlocks_true p000006TriBlocks_true rf_p000006

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.evalA_p000006
#print axioms Zpd.FzpdM2.F4LiftCount.p000006ZeroBlocks_true
#print axioms Zpd.FzpdM2.F4LiftCount.p000006TriBlocks_true
#print axioms Zpd.FzpdM2.F4LiftCount.p000006ImageX
#print axioms Zpd.FzpdM2.F4LiftCount.p000006EvalMat
#print axioms Zpd.FzpdM2.F4LiftCount.p000006EvalMat_entries
#print axioms Zpd.FzpdM2.F4LiftCount.p000006InvTable
#print axioms Zpd.FzpdM2.F4LiftCount.linearIndependent_entry_p000006
#print axioms Zpd.FzpdM2.F4LiftCount.rf_p000006
#print axioms Zpd.FzpdM2.F4LiftCount.isFZPD4_p000006
