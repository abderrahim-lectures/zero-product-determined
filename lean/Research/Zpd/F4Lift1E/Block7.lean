import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 7. -/
lemma oneEZeroBlock7_true : ZeroBlock oneETerms oneEZ 7 = true := by rfl

/-- Kernel verification of triangular block 7. -/
lemma oneETriBlock7_true : TriBlock oneEZ oneEForms 7 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
