import Research.Zpd.F4Lift1EDefs

namespace Zpd.FzpdM2.F4LiftCount

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 11. -/
lemma oneEZeroBlock11_true : ZeroBlock oneETerms oneEZ 11 = true := by rfl

/-- Kernel verification of triangular block 11. -/
lemma oneETriBlock11_true : TriBlock oneEZ oneEForms 11 = true := by rfl

end Zpd.FzpdM2.F4LiftCount
