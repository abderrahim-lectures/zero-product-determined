import Research.Zpd.F4LiftM3.Block0
import Research.Zpd.F4LiftM3.Block1
import Research.Zpd.F4LiftM3.Block2
import Research.Zpd.F4LiftM3.Block3
import Research.Zpd.F4LiftM3.Block4
import Research.Zpd.F4LiftM3.Block5
import Research.Zpd.F4LiftM3.Block6
import Research.Zpd.F4LiftM3.Block7
import Research.Zpd.F4LiftM3.Block8
import Research.Zpd.F4LiftM3.Block9
import Research.Zpd.F4LiftM3.Block10
import Research.Zpd.F4LiftM3.Block11
import Research.Zpd.F4LiftM3.Block12
import Research.Zpd.F4LiftM3.Block13
import Research.Zpd.F4LiftM3.Block14
import Research.Zpd.F4LiftM3.Block15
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

/-- Sparse evaluation agrees with the paper's evaluation for mask `0x3`. -/
lemma evalA_m3 (x : Fin 4 → M2 F4) : evalA m3Terms x = eval4 m3Alpha x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  norm_num [evalA, m3Terms, m3Alpha, List.foldr, F4.decode] <;> simp only [add_assoc]

/-- Every generated zero block is kernel-checked. -/
lemma m3ZeroBlocks_true (b : Fin 16) : ZeroBlock m3Terms m3Z b = true := by
  fin_cases b
  · exact m3ZeroBlock0_true
  · exact m3ZeroBlock1_true
  · exact m3ZeroBlock2_true
  · exact m3ZeroBlock3_true
  · exact m3ZeroBlock4_true
  · exact m3ZeroBlock5_true
  · exact m3ZeroBlock6_true
  · exact m3ZeroBlock7_true
  · exact m3ZeroBlock8_true
  · exact m3ZeroBlock9_true
  · exact m3ZeroBlock10_true
  · exact m3ZeroBlock11_true
  · exact m3ZeroBlock12_true
  · exact m3ZeroBlock13_true
  · exact m3ZeroBlock14_true
  · exact m3ZeroBlock15_true

/-- Every generated triangular block is kernel-checked. -/
lemma m3TriBlocks_true (b : Fin 16) : TriBlock m3Z m3Forms b = true := by
  fin_cases b
  · exact m3TriBlock0_true
  · exact m3TriBlock1_true
  · exact m3TriBlock2_true
  · exact m3TriBlock3_true
  · exact m3TriBlock4_true
  · exact m3TriBlock5_true
  · exact m3TriBlock6_true
  · exact m3TriBlock7_true
  · exact m3TriBlock8_true
  · exact m3TriBlock9_true
  · exact m3TriBlock10_true
  · exact m3TriBlock11_true
  · exact m3TriBlock12_true
  · exact m3TriBlock13_true
  · exact m3TriBlock14_true
  · exact m3TriBlock15_true

/-- Four matrix-unit tuples used to certify image rank four. -/
def m3ImageX : Fin 4 → Fin 4 → M2 F4 :=
  ![![mE00 F4,mE00 F4,mE00 F4,mE01 F4],
    ![mE00 F4,mE00 F4,mE01 F4,mE10 F4],
    ![mE10 F4,mE00 F4,mE00 F4,mE01 F4],
    ![mE10 F4,mE00 F4,mE01 F4,mE10 F4]]

/-- Evaluation matrix on the four rank-certifying tuples. -/
noncomputable def m3EvalMat : Matrix (Fin 4) (Fin 4) F4 :=
  fun k r => entryForms F4 m3Alpha r (m3ImageX k)

/-- The four image vectors are the four matrix units in a permuted order. -/
lemma m3EvalMat_entries : m3EvalMat =
    !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [m3EvalMat, m3ImageX, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply, Zpd.M2Paper.entryCoord,
      LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  all_goals norm_num [m3Alpha, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    mE00, mE01, mE10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  all_goals rfl

/-- Left inverse of the evaluation matrix. -/
def m3InvTable : Matrix (Fin 4) (Fin 4) F4 :=
  !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]

/-- The four matrix-entry forms in `U_f` are independent. -/
lemma linearIndependent_entry_m3 : LinearIndependent F4 (entryForms F4 m3Alpha) := by
  apply linearIndependent_of_eval_leftInverse _ m3ImageX m3InvTable
  intro i j
  change (∑ k, m3InvTable i k * m3EvalMat k j) = if i = j then 1 else 0
  rw [m3EvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [m3InvTable, Fin.sum_univ_four]

/-- The image rank of mask `0x3` is four. -/
lemma rf_m3 : rf (coeffP4 m3Alpha) = 4 := by
  rw [rf_eq_finrank_Uf]
  exact finrank_Uf_eq_four _ linearIndependent_entry_m3

/-- The binary quartic mask `0x000003` becomes positive over `F₄`. -/
theorem isFZPD4_m3 : IsFZPD4 m3Alpha :=
  isFZPD4_of_blocks evalA_m3 m3ZeroBlocks_true m3TriBlocks_true rf_m3

end Zpd.FzpdM2.F4LiftCount
