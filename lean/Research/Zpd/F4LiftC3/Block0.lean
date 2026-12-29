import Research.Zpd.F4LiftC3Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 0. -/
lemma c3ZeroBlock0_true : ZeroBlock c3Terms c3Z 0 = true := by rfl

/-- Kernel verification of triangular block 0. -/
lemma c3TriBlock0_true : TriBlock c3Z c3Forms 0 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
