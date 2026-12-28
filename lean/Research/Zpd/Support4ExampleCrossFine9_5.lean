import Research.Zpd.Support4ExampleCrossFineCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of residual test 9 on common block 5. -/
lemma commonCrossFine_9_5 : crossFineCheck common0123 residual0123 9 5 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonCrossFine_9_5

end Zpd.FzpdM2.Sparse4
