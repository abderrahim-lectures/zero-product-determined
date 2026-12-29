import Research.Zpd.F4Lift1E.Block0
import Research.Zpd.F4Lift1E.Block1
import Research.Zpd.F4Lift1E.Block2
import Research.Zpd.F4Lift1E.Block3
import Research.Zpd.F4Lift1E.Block4
import Research.Zpd.F4Lift1E.Block5
import Research.Zpd.F4Lift1E.Block6
import Research.Zpd.F4Lift1E.Block7
import Research.Zpd.F4Lift1E.Block8
import Research.Zpd.F4Lift1E.Block9
import Research.Zpd.F4Lift1E.Block10
import Research.Zpd.F4Lift1E.Block11
import Research.Zpd.F4Lift1E.Block12
import Research.Zpd.F4Lift1E.Block13
import Research.Zpd.F4Lift1E.Block14
import Research.Zpd.F4Lift1E.Block15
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

/-- Sparse evaluation agrees with the paper's evaluation for mask `0x1e`. -/
lemma evalA_oneE (x : Fin 4 → M2 F4) : evalA oneETerms x = eval4 oneEAlpha x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  norm_num [evalA, oneETerms, oneEAlpha, List.foldr, F4.decode] <;> simp only [add_assoc]
  all_goals rfl

/-- Every generated zero block is kernel-checked. -/
lemma oneEZeroBlocks_true (b : Fin 16) : ZeroBlock oneETerms oneEZ b = true := by
  fin_cases b
  · exact oneEZeroBlock0_true
  · exact oneEZeroBlock1_true
  · exact oneEZeroBlock2_true
  · exact oneEZeroBlock3_true
  · exact oneEZeroBlock4_true
  · exact oneEZeroBlock5_true
  · exact oneEZeroBlock6_true
  · exact oneEZeroBlock7_true
  · exact oneEZeroBlock8_true
  · exact oneEZeroBlock9_true
  · exact oneEZeroBlock10_true
  · exact oneEZeroBlock11_true
  · exact oneEZeroBlock12_true
  · exact oneEZeroBlock13_true
  · exact oneEZeroBlock14_true
  · exact oneEZeroBlock15_true

/-- Every generated triangular block is kernel-checked. -/
lemma oneETriBlocks_true (b : Fin 16) : TriBlock oneEZ oneEForms b = true := by
  fin_cases b
  · exact oneETriBlock0_true
  · exact oneETriBlock1_true
  · exact oneETriBlock2_true
  · exact oneETriBlock3_true
  · exact oneETriBlock4_true
  · exact oneETriBlock5_true
  · exact oneETriBlock6_true
  · exact oneETriBlock7_true
  · exact oneETriBlock8_true
  · exact oneETriBlock9_true
  · exact oneETriBlock10_true
  · exact oneETriBlock11_true
  · exact oneETriBlock12_true
  · exact oneETriBlock13_true
  · exact oneETriBlock14_true
  · exact oneETriBlock15_true

/-- Four matrix-unit tuples used to certify image rank four. -/
def oneEImageX : Fin 4 → Fin 4 → M2 F4 :=
  ![![mE00 F4,mE00 F4,mE01 F4,mE10 F4],
    ![mE00 F4,mE00 F4,mE00 F4,mE01 F4],
    ![mE10 F4,mE00 F4,mE01 F4,mE10 F4],
    ![mE10 F4,mE00 F4,mE00 F4,mE01 F4]]

/-- Evaluation matrix on the four rank-certifying tuples. -/
noncomputable def oneEEvalMat : Matrix (Fin 4) (Fin 4) F4 :=
  fun k r => entryForms F4 oneEAlpha r (oneEImageX k)

/-- The four image vectors are the matrix units in their natural order. -/
lemma oneEEvalMat_entries : oneEEvalMat = !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [oneEEvalMat, oneEImageX, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply, Zpd.M2Paper.entryCoord,
      LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  all_goals norm_num [oneEAlpha, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    mE00, mE01, mE10, mE11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  all_goals rfl

/-- The identity is a left inverse of the evaluation matrix. -/
def oneEInvTable : Matrix (Fin 4) (Fin 4) F4 :=
  !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1]

/-- The four matrix-entry forms in `U_f` are independent. -/
lemma linearIndependent_entry_oneE : LinearIndependent F4 (entryForms F4 oneEAlpha) := by
  apply linearIndependent_of_eval_leftInverse _ oneEImageX oneEInvTable
  intro i j
  change (∑ k, oneEInvTable i k * oneEEvalMat k j) = if i = j then 1 else 0
  rw [oneEEvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [oneEInvTable, Fin.sum_univ_four]
  all_goals rfl

/-- The image rank of mask `0x1e` is four. -/
lemma rf_oneE : rf (coeffP4 oneEAlpha) = 4 := by
  rw [rf_eq_finrank_Uf]
  exact finrank_Uf_eq_four _ linearIndependent_entry_oneE

/-- The binary quartic mask `0x1e` becomes positive over `F₄`. -/
theorem isFZPD4_oneE : IsFZPD4 oneEAlpha :=
  isFZPD4_of_blocks evalA_oneE oneEZeroBlocks_true oneETriBlocks_true rf_oneE

end Zpd.FzpdM2.F4LiftCount
