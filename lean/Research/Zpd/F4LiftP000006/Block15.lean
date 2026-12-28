import Research.Zpd.F4LiftP000006Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 15. -/
lemma p000006ZeroBlock15_true : ZeroBlock p000006Terms p000006Z 15 = true := by rfl

/-- Kernel verification of triangular block 15. -/
lemma p000006TriBlock15_true : TriBlock p000006Z p000006Forms 15 = true := by rfl

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.p000006ZeroBlock15_true
#print axioms Zpd.FzpdM2.F4LiftCount.p000006TriBlock15_true
