import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 9. -/
lemma oneEZeroBlock9_true : ZeroBlock oneETerms oneEZ 9 = true := by rfl

/-- Kernel verification of triangular block 9. -/
lemma oneETriBlock9_true : TriBlock oneEZ oneEForms 9 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
