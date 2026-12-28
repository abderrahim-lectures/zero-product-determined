import Research.Zpd.Support4ExampleCrossFineCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of residual test 10 on common block 1. -/
lemma commonCrossFine_10_1 : crossFineCheck common0123 residual0123 10 1 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonCrossFine_10_1

end Zpd.FzpdM2.Sparse4
