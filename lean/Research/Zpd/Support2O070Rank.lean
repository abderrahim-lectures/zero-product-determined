import Research.Zpd.Support2O070Data

/-!
# Support-two orbit 70: image-rank witness

The candidate data came from an earlier unverified lead. Every fact used by
the semantic proof is checked again by the Lean kernel in small modules.
-/

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.SupportF3

open Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- Output coordinates used in the invertible evaluation minor. -/
def support2O070UfCoord : Fin 4 → Fin 4 := ![0, 1, 2, 3]

/-- Matrix-unit tuples on which the output minor is evaluated. -/
def support2O070UfPointIdx : Fin 4 → Fin 4 → Fin 4 := ![(show Fin 4 → Fin 4 from ![0, 0, 0, 2]), (show Fin 4 → Fin 4 from ![0, 0, 1, 0]), (show Fin 4 → Fin 4 from ![0, 0, 1, 2]), (show Fin 4 → Fin 4 from ![0, 1, 2, 0])]

/-- Decode the selected matrix-unit tuples. -/
def support2O070UfPoints (i : Fin 4) : Fin 4 → M2 F3 :=
  fun s => matOfVec (basisVec (support2O070UfPointIdx i s))

/-- Coded evaluation agrees with evaluation of the output forms. -/
lemma support2O070UfPoints_eval (i : Fin 4) (c : Fin 4) :
    ufBasis support2O070 c (support2O070UfPoints i) =
      (evalVec support2O070Coeff (fun s => basisVec (support2O070UfPointIdx i s)) c : F3) := by
  exact ufBasis_apply_coded support2O070Coeff support2O070Coeff_spec c _

/-- Left inverse of the selected output-evaluation minor. -/
def support2O070UfLeft : Matrix (Fin 4) (Fin 4) F3 := !![0, 0, 0, 2; 0, 2, 0, 0; 2, 0, 0, 0; 0, 0, 2, 2]

/-- Kernel and arithmetic check of the small left-inverse identity. -/
lemma support2O070UfLeft_check :
    support2O070UfLeft * evalMat (fun j => ufBasis support2O070 (support2O070UfCoord j)) support2O070UfPoints = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [support2O070UfLeft, evalMat, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals simp only [support2O070UfPoints_eval]
  all_goals norm_num [evalVec, termVec, wordVec, mmVec, addVec, smulVec,
      support2O070Coeff, Zpd.M2Deg4.w4, add3, mul3, basisVec, support2O070UfCoord,
      support2O070UfPointIdx, zeroVec] <;> reduce_mod_char! <;> ring

/-- The explicit witness gives the required lower bound on image rank. -/
def support2O070ImageRank : ImageRankWitness 4 support2O070 where
  coord := support2O070UfCoord
  points := support2O070UfPoints
  left := support2O070UfLeft
  pair := support2O070UfLeft_check

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.support2O070UfPoints_eval
#print axioms Zpd.FzpdM2.SupportF3.support2O070UfLeft_check
#print axioms Zpd.FzpdM2.SupportF3.support2O070ImageRank
