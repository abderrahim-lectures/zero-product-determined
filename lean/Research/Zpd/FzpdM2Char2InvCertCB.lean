import Research.Zpd.FzpdM2Char2InvCertData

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

/-- Left inverse identity for the 25-vector kernel basis. -/
theorem uzCert_CB : uzCert.C * uzCert.B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char2Invariant
