import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 3. -/
lemma oneEZeroBlock3_true : ZeroBlock oneETerms oneEZ 3 = true := by rfl

/-- Kernel verification of triangular block 3. -/
lemma oneETriBlock3_true : TriBlock oneEZ oneEForms 3 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
