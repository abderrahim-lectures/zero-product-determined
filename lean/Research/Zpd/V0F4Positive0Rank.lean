import Research.Zpd.V0F4Positive0Data

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.Bits4

namespace Zpd.FZPDM2.V0F4.StatusCert
open Zpd.FzpdM2.ExamplesF4Code
open Zpd.FzpdM2.ExamplesF4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The sparse terms evaluate to representative zero. -/
lemma evalA_pos0 (x : Fin 4 → M2 GF4c) : evalA pos0Terms x = eval4 pos0Alpha x := by
  rw [eval4, Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  have hd : decode (1 : C) = (1 : GF4c) := rfl
  norm_num [evalA, pos0Terms, pos0Alpha, List.foldr] <;> simp only [hd, one_smul, add_assoc]

/-- Four matrix-unit tuples certifying image rank four. -/
def pos0ImageX : Fin 4 → Fin 4 → M2 GF4c :=
  ![![mE11 GF4c,mE01 GF4c,mE00 GF4c,mE10 GF4c],
    ![mE10 GF4c,mE10 GF4c,mE01 GF4c,mE11 GF4c],
    ![mE11 GF4c,mE11 GF4c,mE00 GF4c,mE01 GF4c],
    ![mE01 GF4c,mE10 GF4c,mE00 GF4c,mE00 GF4c]]

/-- Evaluation matrix on the rank-certifying tuples. -/
noncomputable def pos0EvalMat : Matrix (Fin 4) (Fin 4) GF4c :=
  fun k r => entryForms GF4c pos0Alpha r (pos0ImageX k)

/-- The evaluation matrix is the anti-diagonal permutation matrix. -/
lemma pos0EvalMat_entries : pos0EvalMat =
    !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0] := by
  apply Matrix.ext
  intro k r
  fin_cases k <;> fin_cases r <;>
    simp only [pos0EvalMat, pos0ImageX, entryForms, eLM, evalMap_coeffP4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk, Fin.reduceEq,
      LinearMap.compMultilinearMap_apply, Zpd.M2Paper.entryCoord,
      LinearMap.coe_mk, AddHom.coe_mk]
  all_goals rw [Zpd.M2Deg4.evalP4, Zpd.M2Deg4.sum_fin24]
  all_goals norm_num [pos0Alpha, Zpd.M2Deg4.word4, Zpd.M2Deg4.w4,
    mE00, mE01, mE10, mE11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
    Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  all_goals rfl

/-- Left inverse of the evaluation matrix. -/
def pos0InvTable : Matrix (Fin 4) (Fin 4) GF4c :=
  !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]

/-- The four matrix-entry forms are independent. -/
lemma linearIndependent_entry_pos0 : LinearIndependent GF4c (entryForms GF4c pos0Alpha) := by
  apply linearIndependent_of_eval_leftInverse _ pos0ImageX pos0InvTable
  intro i j
  change (∑ k, pos0InvTable i k * pos0EvalMat k j) = if i = j then 1 else 0
  rw [pos0EvalMat_entries]
  fin_cases i <;> fin_cases j <;> norm_num [pos0InvTable, Fin.sum_univ_four]

/-- The image rank of representative zero is four. -/
lemma rf_pos0 : Zpd.FzpdM2.rf (coeffP4 pos0Alpha) = 4 := by
  rw [Zpd.FzpdM2.rf_eq_finrank_Uf]
  exact finrank_Uf_eq_four _ linearIndependent_entry_pos0

end Zpd.FZPDM2.V0F4.StatusCert
