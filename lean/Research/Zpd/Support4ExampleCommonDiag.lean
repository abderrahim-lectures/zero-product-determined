import Research.Zpd.Support4ExampleData

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- Checked common diagonal and its original-check conversion. -/
lemma commonDiagCheckFast_0123 : diagCheckFast common0123 = true := by
  exact of_decide_eq_true rfl

lemma commonDiagCheck_0123 : common0123.diagCheck = true := by
  exact diagCheck_of_fast commonDiagCheckFast_0123


#print axioms Zpd.FzpdM2.Sparse4.commonDiagCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.commonDiagCheck_0123

end Zpd.FzpdM2.Sparse4
