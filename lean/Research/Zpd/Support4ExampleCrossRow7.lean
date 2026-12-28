import Research.Zpd.Support4ExampleCrossFine7_0
import Research.Zpd.Support4ExampleCrossFine7_1
import Research.Zpd.Support4ExampleCrossFine7_2
import Research.Zpd.Support4ExampleCrossFine7_3
import Research.Zpd.Support4ExampleCrossFine7_4
import Research.Zpd.Support4ExampleCrossFine7_5
import Research.Zpd.Support4ExampleCrossFine7_6
import Research.Zpd.Support4ExampleCrossFine7_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 7. -/
lemma commonCrossRow_7 : crossRowCheck common0123 residual0123 7 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_7_0
  · exact commonCrossFine_7_1
  · exact commonCrossFine_7_2
  · exact commonCrossFine_7_3
  · exact commonCrossFine_7_4
  · exact commonCrossFine_7_5
  · exact commonCrossFine_7_6
  · exact commonCrossFine_7_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_7

end Zpd.FzpdM2.Sparse4
