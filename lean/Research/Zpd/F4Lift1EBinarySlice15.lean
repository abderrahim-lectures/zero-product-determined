import Research.Zpd.F4Lift1EBinaryCore

namespace Zpd.FZPDM2.F2NegCert

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

/-- Kernel verification of row factors at first-matrix code 15. -/
lemma table1E_factor_15 : packedCheckTSlice table1E.coeff table1E.supp table1E.factors 15 = true := by
  exact of_decide_eq_true rfl

end Zpd.FZPDM2.F2NegCert
