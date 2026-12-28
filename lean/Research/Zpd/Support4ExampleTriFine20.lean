import Research.Zpd.Support4ExampleTriFineCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of triangular entries in five-row block 20. -/
lemma commonTriFine_20 : triFineCheck common0123 20 = true := by
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.Sparse4.commonTriFine_20

end Zpd.FzpdM2.Sparse4
