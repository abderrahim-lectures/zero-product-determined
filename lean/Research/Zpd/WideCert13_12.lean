import Research.Zpd.WideSolver
import Research.Zpd.WideFactorData
import Research.Zpd.F2BatchData

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.F2NegCert

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.F2NegCert

/-- Checked supplied factors for `(a,b)=(13,12)`, all `d,r`. -/
theorem supplied_wide_13_12 :
    suppliedFactorCheckWideAtB laneCount 13 12 allCoefficients allSupports wideFactorTables = true := by
  exact of_decide_eq_true rfl

end Zpd.FZPDM2.F2NegCert
