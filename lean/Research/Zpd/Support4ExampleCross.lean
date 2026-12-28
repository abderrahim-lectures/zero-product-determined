import Research.Zpd.Support4ExampleCrossRow0
import Research.Zpd.Support4ExampleCrossRow1
import Research.Zpd.Support4ExampleCrossRow2
import Research.Zpd.Support4ExampleCrossRow3
import Research.Zpd.Support4ExampleCrossRow4
import Research.Zpd.Support4ExampleCrossRow5
import Research.Zpd.Support4ExampleCrossRow6
import Research.Zpd.Support4ExampleCrossRow7
import Research.Zpd.Support4ExampleCrossRow8
import Research.Zpd.Support4ExampleCrossRow9
import Research.Zpd.Support4ExampleCrossRow10
import Research.Zpd.Support4ExampleCrossRow11

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Twelve checked cross rows cover the residual-on-common equations. -/
lemma crossCheckFast_0123 : crossCheckFast common0123 residual0123 = true := by
  apply crossCheckFast_of_crossRows
  intro i
  fin_cases i
  · exact commonCrossRow_0
  · exact commonCrossRow_1
  · exact commonCrossRow_2
  · exact commonCrossRow_3
  · exact commonCrossRow_4
  · exact commonCrossRow_5
  · exact commonCrossRow_6
  · exact commonCrossRow_7
  · exact commonCrossRow_8
  · exact commonCrossRow_9
  · exact commonCrossRow_10
  · exact commonCrossRow_11

/-- The fast cross check discharges the original certificate field. -/
lemma crossCheck_0123 : crossCheck common0123 residual0123 = true := by
  exact crossCheck_of_fast crossCheckFast_0123

#print axioms Zpd.FzpdM2.Sparse4.crossCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.crossCheck_0123

end Zpd.FzpdM2.Sparse4
