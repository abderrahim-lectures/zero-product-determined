import Research.Zpd.FzpdM2Char2InvCertCB
import Research.Zpd.FzpdM2Char2InvCertAB
import Research.Zpd.FzpdM2Char2InvCertYA

/-! Entrywise verification of the characteristic-two kernel certificate. -/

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

/-- The three kernel-certificate identities, proved in separate bounded-memory
modules and assembled here. -/
theorem uzCert_check : uzCert.Check 39 64 25 uzA :=
  ⟨uzCert_CB, uzCert_AB, uzCert_YA⟩

end Zpd.FzpdM2.Char2Invariant
