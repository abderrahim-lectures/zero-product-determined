import Research.Zpd.Support4ExampleTriRowCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of the strict lower-triangular entries in row 231. -/
lemma commonTriRow_231 : triRowCheck common0123 231 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonTriRow_231

end Zpd.FzpdM2.Sparse4
