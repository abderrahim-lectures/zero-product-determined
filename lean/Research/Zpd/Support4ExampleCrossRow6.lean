import Research.Zpd.Support4ExampleCrossFine6_0
import Research.Zpd.Support4ExampleCrossFine6_1
import Research.Zpd.Support4ExampleCrossFine6_2
import Research.Zpd.Support4ExampleCrossFine6_3
import Research.Zpd.Support4ExampleCrossFine6_4
import Research.Zpd.Support4ExampleCrossFine6_5
import Research.Zpd.Support4ExampleCrossFine6_6
import Research.Zpd.Support4ExampleCrossFine6_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 6. -/
lemma commonCrossRow_6 : crossRowCheck common0123 residual0123 6 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_6_0
  · exact commonCrossFine_6_1
  · exact commonCrossFine_6_2
  · exact commonCrossFine_6_3
  · exact commonCrossFine_6_4
  · exact commonCrossFine_6_5
  · exact commonCrossFine_6_6
  · exact commonCrossFine_6_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_6

end Zpd.FzpdM2.Sparse4
