import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 5. -/
lemma oneEZeroBlock5_true : ZeroBlock oneETerms oneEZ 5 = true := by rfl

/-- Kernel verification of triangular block 5. -/
lemma oneETriBlock5_true : TriBlock oneEZ oneEForms 5 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
