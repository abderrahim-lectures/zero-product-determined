import Research.Zpd.F4LiftC3Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 2. -/
lemma c3ZeroBlock2_true : ZeroBlock c3Terms c3Z 2 = true := by rfl

/-- Kernel verification of triangular block 2. -/
lemma c3TriBlock2_true : TriBlock c3Z c3Forms 2 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
