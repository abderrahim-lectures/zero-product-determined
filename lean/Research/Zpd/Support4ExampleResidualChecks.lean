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

/-- Checked residual zeros and their conversion. -/
lemma residualZeroCheckFast_0123 : zeroCheckFast residual0123 = true := by
  exact of_decide_eq_true rfl

lemma residualZeroCheck_0123 : residual0123.zeroCheck = true := by
  exact zeroCheck_of_fast residualZeroCheckFast_0123

/-- Checked residual diagonal and its conversion. -/
lemma residualDiagCheckFast_0123 : diagCheckFast residual0123 = true := by
  exact of_decide_eq_true rfl

lemma residualDiagCheck_0123 : residual0123.diagCheck = true := by
  exact diagCheck_of_fast residualDiagCheckFast_0123

/-- Checked residual triangularity and its conversion. -/
lemma residualTriCheckFast_0123 : triCheckFast residual0123 = true := by
  exact of_decide_eq_true rfl

lemma residualTriCheck_0123 : residual0123.triCheck = true := by
  exact triCheck_of_fast residualTriCheckFast_0123


#print axioms Zpd.FzpdM2.Sparse4.residualZeroCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.residualZeroCheck_0123
#print axioms Zpd.FzpdM2.Sparse4.residualDiagCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.residualDiagCheck_0123
#print axioms Zpd.FzpdM2.Sparse4.residualTriCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.residualTriCheck_0123

end Zpd.FzpdM2.Sparse4
