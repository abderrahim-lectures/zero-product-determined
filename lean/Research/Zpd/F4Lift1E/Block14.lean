import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 14. -/
lemma oneEZeroBlock14_true : ZeroBlock oneETerms oneEZ 14 = true := by rfl

/-- Kernel verification of triangular block 14. -/
lemma oneETriBlock14_true : TriBlock oneEZ oneEForms 14 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
