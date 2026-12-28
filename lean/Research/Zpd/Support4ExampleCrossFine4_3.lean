import Research.Zpd.Support4ExampleCrossFineCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of residual test 4 on common block 3. -/
lemma commonCrossFine_4_3 : crossFineCheck common0123 residual0123 4 3 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonCrossFine_4_3

end Zpd.FzpdM2.Sparse4
