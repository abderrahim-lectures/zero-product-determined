import Research.Zpd.Support4ExampleCrossFine3_0
import Research.Zpd.Support4ExampleCrossFine3_1
import Research.Zpd.Support4ExampleCrossFine3_2
import Research.Zpd.Support4ExampleCrossFine3_3
import Research.Zpd.Support4ExampleCrossFine3_4
import Research.Zpd.Support4ExampleCrossFine3_5
import Research.Zpd.Support4ExampleCrossFine3_6
import Research.Zpd.Support4ExampleCrossFine3_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 3. -/
lemma commonCrossRow_3 : crossRowCheck common0123 residual0123 3 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_3_0
  · exact commonCrossFine_3_1
  · exact commonCrossFine_3_2
  · exact commonCrossFine_3_3
  · exact commonCrossFine_3_4
  · exact commonCrossFine_3_5
  · exact commonCrossFine_3_6
  · exact commonCrossFine_3_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_3

end Zpd.FzpdM2.Sparse4
