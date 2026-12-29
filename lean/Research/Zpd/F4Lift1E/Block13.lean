import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 13. -/
lemma oneEZeroBlock13_true : ZeroBlock oneETerms oneEZ 13 = true := by rfl

/-- Kernel verification of triangular block 13. -/
lemma oneETriBlock13_true : TriBlock oneEZ oneEForms 13 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
