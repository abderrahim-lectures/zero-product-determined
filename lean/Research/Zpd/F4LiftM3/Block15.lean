import Research.Zpd.F4LiftM3Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 15. -/
lemma m3ZeroBlock15_true : ZeroBlock m3Terms m3Z 15 = true := by rfl

/-- Kernel verification of triangular block 15. -/
lemma m3TriBlock15_true : TriBlock m3Z m3Forms 15 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
