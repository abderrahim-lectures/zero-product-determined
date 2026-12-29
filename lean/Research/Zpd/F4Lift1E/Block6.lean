import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 6. -/
lemma oneEZeroBlock6_true : ZeroBlock oneETerms oneEZ 6 = true := by rfl

/-- Kernel verification of triangular block 6. -/
lemma oneETriBlock6_true : TriBlock oneEZ oneEForms 6 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
