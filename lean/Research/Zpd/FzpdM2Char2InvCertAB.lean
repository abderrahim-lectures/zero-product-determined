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

/-- The 25 kernel-basis columns are annihilated by the universal-zero rows. -/
theorem uzCert_AB : uzA * uzCert.B = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char2Invariant
