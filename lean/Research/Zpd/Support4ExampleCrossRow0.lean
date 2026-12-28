import Research.Zpd.Support4ExampleCrossFine0_0
import Research.Zpd.Support4ExampleCrossFine0_1
import Research.Zpd.Support4ExampleCrossFine0_2
import Research.Zpd.Support4ExampleCrossFine0_3
import Research.Zpd.Support4ExampleCrossFine0_4
import Research.Zpd.Support4ExampleCrossFine0_5
import Research.Zpd.Support4ExampleCrossFine0_6
import Research.Zpd.Support4ExampleCrossFine0_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 0. -/
lemma commonCrossRow_0 : crossRowCheck common0123 residual0123 0 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_0_0
  · exact commonCrossFine_0_1
  · exact commonCrossFine_0_2
  · exact commonCrossFine_0_3
  · exact commonCrossFine_0_4
  · exact commonCrossFine_0_5
  · exact commonCrossFine_0_6
  · exact commonCrossFine_0_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_0

end Zpd.FzpdM2.Sparse4
