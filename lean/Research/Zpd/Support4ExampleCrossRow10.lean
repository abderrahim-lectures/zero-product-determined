import Research.Zpd.Support4ExampleCrossFine10_0
import Research.Zpd.Support4ExampleCrossFine10_1
import Research.Zpd.Support4ExampleCrossFine10_2
import Research.Zpd.Support4ExampleCrossFine10_3
import Research.Zpd.Support4ExampleCrossFine10_4
import Research.Zpd.Support4ExampleCrossFine10_5
import Research.Zpd.Support4ExampleCrossFine10_6
import Research.Zpd.Support4ExampleCrossFine10_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 10. -/
lemma commonCrossRow_10 : crossRowCheck common0123 residual0123 10 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_10_0
  · exact commonCrossFine_10_1
  · exact commonCrossFine_10_2
  · exact commonCrossFine_10_3
  · exact commonCrossFine_10_4
  · exact commonCrossFine_10_5
  · exact commonCrossFine_10_6
  · exact commonCrossFine_10_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_10

end Zpd.FzpdM2.Sparse4
