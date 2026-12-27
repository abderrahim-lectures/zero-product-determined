import Research.Zpd.FzpdM2Char2InvCertData

/-! Entrywise verification of the selected-to-RREF transform. -/

open scoped BigOperators
open Matrix Module

set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Char2Invariant

open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

/-- The recorded RREF rows are the transform times the selected actual rows,
checked one fixed entry at a time. -/
theorem uzRREF_eq_transform : uzA = uzTransformZ2 * uzSelectedZ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char2Invariant
