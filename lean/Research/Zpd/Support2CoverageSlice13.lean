import Research.Zpd.Support2CoverageData

/-! Kernel check of support-two transforms with first position 13. -/

open Zpd Zpd.FzpdM2

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.SupportF3

/-- Check the valid transform rows whose first support position is 13. -/
lemma support2TransformCheck_13 : support2TransformCheck 13 = true := by
  rfl

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.support2TransformCheck_13
