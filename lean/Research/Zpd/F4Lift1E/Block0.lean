import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 0. -/
lemma oneEZeroBlock0_true : ZeroBlock oneETerms oneEZ 0 = true := by rfl

/-- Kernel verification of triangular block 0. -/
lemma oneETriBlock0_true : TriBlock oneEZ oneEForms 0 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
