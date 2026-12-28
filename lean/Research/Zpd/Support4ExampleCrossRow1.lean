import Research.Zpd.Support4ExampleCrossFine1_0
import Research.Zpd.Support4ExampleCrossFine1_1
import Research.Zpd.Support4ExampleCrossFine1_2
import Research.Zpd.Support4ExampleCrossFine1_3
import Research.Zpd.Support4ExampleCrossFine1_4
import Research.Zpd.Support4ExampleCrossFine1_5
import Research.Zpd.Support4ExampleCrossFine1_6
import Research.Zpd.Support4ExampleCrossFine1_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 1. -/
lemma commonCrossRow_1 : crossRowCheck common0123 residual0123 1 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_1_0
  · exact commonCrossFine_1_1
  · exact commonCrossFine_1_2
  · exact commonCrossFine_1_3
  · exact commonCrossFine_1_4
  · exact commonCrossFine_1_5
  · exact commonCrossFine_1_6
  · exact commonCrossFine_1_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_1

end Zpd.FzpdM2.Sparse4
