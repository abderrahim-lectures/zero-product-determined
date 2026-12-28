import Research.Zpd.F4LiftP000006Defs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 11. -/
lemma p000006ZeroBlock11_true : ZeroBlock p000006Terms p000006Z 11 = true := by rfl

/-- Kernel verification of triangular block 11. -/
lemma p000006TriBlock11_true : TriBlock p000006Z p000006Forms 11 = true := by rfl

end Zpd.FzpdM2.F4LiftCount

#print axioms Zpd.FzpdM2.F4LiftCount.p000006ZeroBlock11_true
#print axioms Zpd.FzpdM2.F4LiftCount.p000006TriBlock11_true
