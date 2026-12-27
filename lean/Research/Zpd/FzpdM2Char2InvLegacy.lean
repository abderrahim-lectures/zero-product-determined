import Research.Zpd.FzpdM2Char2InvCoordinates

open scoped BigOperators
open Matrix Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Char2Invariant
open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData
variable {F : Type*} [Field F]

/-- The list-based triple used by the integer word tables is the clean
standard-basis triple used for the new coordinate expansion. -/
lemma basisTriple_eq_unitTriple (q : Fin 64) :
    basisTriple (F := F) q.val = unitTriple q := by
  funext s
  ext i j
  fin_cases q <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [basisTriple, unitTriple, castTriple, tripleUnit, matZ, unitMat,
      idx64, entryOfNat, fin4OfNat, finProdFinEquiv, Matrix.stdBasis_eq_single,
      Matrix.single_apply, Fin.divNat, Fin.modNat]

/-- Entry contractions on the clean triple agree with the integer tables. -/
lemma entryForm_unitTriple (wi : Fin 6) (r : Fin 4) (q : Fin 64) :
    entryForm wi r (unitTriple (F := F) q) =
      ((wordEvalL (perms3.getD wi.val (0, 1, 2)) (tripleUnit q.val)).getD r.val 0 : F) := by
  rw [← basisTriple_eq_unitTriple]
  exact entryForm_basisTriple wi r q.val

end Zpd.FzpdM2.Char2Invariant
