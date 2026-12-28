import Research.Zpd.F2NegTableData1Core

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits

namespace Zpd.FZPDM2.F2NegCert

/-- Kernel check of first-matrix slice 10 of the `0x6` certificate. -/
lemma table1_factor_10 : packedCheckTSlice table1.coeff table1.supp table1.factors 10 = true := by
  exact of_decide_eq_true rfl

#print axioms table1_factor_10

end Zpd.FZPDM2.F2NegCert
