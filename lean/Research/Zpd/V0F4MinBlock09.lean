import Research.Zpd.V0F4MinData

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The fast semantic-facing evaluator computes exactly the expected minima
for representatives 522 through 579. -/
theorem minBlock09_spec :
    repBlock09.map packedFastOrbitRawMin = minBlock09 := by
  exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.minBlock09_spec
