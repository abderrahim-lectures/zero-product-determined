import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 2. -/
lemma oneEZeroBlock2_true : ZeroBlock oneETerms oneEZ 2 = true := by rfl

/-- Kernel verification of triangular block 2. -/
lemma oneETriBlock2_true : TriBlock oneEZ oneEForms 2 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
