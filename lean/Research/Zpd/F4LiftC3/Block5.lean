import Research.Zpd.F4LiftC3Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 5. -/
lemma c3ZeroBlock5_true : ZeroBlock c3Terms c3Z 5 = true := by rfl

/-- Kernel verification of triangular block 5. -/
lemma c3TriBlock5_true : TriBlock c3Z c3Forms 5 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
