import Research.Zpd.Support4ExampleCommonZeroBlockCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of common-zero equations in 30-row block 3. -/
lemma commonZeroBlock_3 : commonZeroBlockCheck support0123 common0123 3 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonZeroBlock_3

end Zpd.FzpdM2.Sparse4
