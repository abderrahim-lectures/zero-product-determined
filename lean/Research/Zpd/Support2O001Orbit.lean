import Research.Zpd.Support2O001Cert
import Research.Zpd.Support3NegativeOrbit

/-!
# Semantic transport of the first new support-two certificate

Scaling and every corrected word-group action preserve the proved positivity.
This covers the whole projective orbit of the representative; it does not yet
claim that every support-two form lies in this orbit.
-/

open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FzpdM2.SupportF3

/-- Positive transport of the checked representative under scaling and the
corrected relabelling/reversal action. -/
theorem isFZPD4_support2O001_transform (c : ZMod 3) (hc : c ≠ 0)
    (g : G4Paper) : IsFZPD4 (c • actG4Comp g support2O001) := by
  apply (isFZPD4_smul_iff hc _).mpr
  exact (isFZPD4_actG4Comp_iff g support2O001).mpr isFZPD4_support2O001

/-- Every corrected `G₄` transform of the checked representative is positive. -/
theorem isFZPD4_support2O001_act (g : G4Paper) :
    IsFZPD4 (actG4Comp g support2O001) := by
  exact (isFZPD4_actG4Comp_iff g support2O001).mpr isFZPD4_support2O001

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_support2O001_transform
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_support2O001_act
