import Research.Zpd.F4LiftM3Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 2. -/
lemma m3ZeroBlock2_true : ZeroBlock m3Terms m3Z 2 = true := by rfl

/-- Kernel verification of triangular block 2. -/
lemma m3TriBlock2_true : TriBlock m3Z m3Forms 2 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
