import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 15. -/
lemma oneEZeroBlock15_true : ZeroBlock oneETerms oneEZ 15 = true := by rfl

/-- Kernel verification of triangular block 15. -/
lemma oneETriBlock15_true : TriBlock oneEZ oneEForms 15 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
