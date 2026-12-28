import Research.Zpd.F2V0FastSlice
import Research.Zpd.F2V0Neg0C3Data

set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.F2V0Negative.Neg0C3

/-- First-coordinate slice 3 of the projected zero certificate for 0xc3. -/
lemma restricted_check_3 : restrictedFastCheckSlice maskCode terms 3 = true := by
  rfl

#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.restricted_check_3

end Zpd.FzpdM2.F2V0Negative.Neg0C3
