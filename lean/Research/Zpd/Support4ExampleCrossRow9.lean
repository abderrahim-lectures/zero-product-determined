import Research.Zpd.Support4ExampleCrossFine9_0
import Research.Zpd.Support4ExampleCrossFine9_1
import Research.Zpd.Support4ExampleCrossFine9_2
import Research.Zpd.Support4ExampleCrossFine9_3
import Research.Zpd.Support4ExampleCrossFine9_4
import Research.Zpd.Support4ExampleCrossFine9_5
import Research.Zpd.Support4ExampleCrossFine9_6
import Research.Zpd.Support4ExampleCrossFine9_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 9. -/
lemma commonCrossRow_9 : crossRowCheck common0123 residual0123 9 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_9_0
  · exact commonCrossFine_9_1
  · exact commonCrossFine_9_2
  · exact commonCrossFine_9_3
  · exact commonCrossFine_9_4
  · exact commonCrossFine_9_5
  · exact commonCrossFine_9_6
  · exact commonCrossFine_9_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_9

end Zpd.FzpdM2.Sparse4
