import Research.Zpd.Support4ExampleCrossFine2_0
import Research.Zpd.Support4ExampleCrossFine2_1
import Research.Zpd.Support4ExampleCrossFine2_2
import Research.Zpd.Support4ExampleCrossFine2_3
import Research.Zpd.Support4ExampleCrossFine2_4
import Research.Zpd.Support4ExampleCrossFine2_5
import Research.Zpd.Support4ExampleCrossFine2_6
import Research.Zpd.Support4ExampleCrossFine2_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 2. -/
lemma commonCrossRow_2 : crossRowCheck common0123 residual0123 2 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_2_0
  · exact commonCrossFine_2_1
  · exact commonCrossFine_2_2
  · exact commonCrossFine_2_3
  · exact commonCrossFine_2_4
  · exact commonCrossFine_2_5
  · exact commonCrossFine_2_6
  · exact commonCrossFine_2_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_2

end Zpd.FzpdM2.Sparse4
