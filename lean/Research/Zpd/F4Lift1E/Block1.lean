import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 1. -/
lemma oneEZeroBlock1_true : ZeroBlock oneETerms oneEZ 1 = true := by rfl

/-- Kernel verification of triangular block 1. -/
lemma oneETriBlock1_true : TriBlock oneEZ oneEForms 1 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
