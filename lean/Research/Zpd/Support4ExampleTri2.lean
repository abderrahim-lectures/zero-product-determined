import Research.Zpd.Support4ExampleData

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of all triangular entries whose row lies in block 2. -/
lemma commonTriBlock_2 : triBlockCheck common0123 2 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonTriBlock_2

end Zpd.FzpdM2.Sparse4
