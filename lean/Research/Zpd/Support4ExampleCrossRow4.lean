import Research.Zpd.Support4ExampleCrossFine4_0
import Research.Zpd.Support4ExampleCrossFine4_1
import Research.Zpd.Support4ExampleCrossFine4_2
import Research.Zpd.Support4ExampleCrossFine4_3
import Research.Zpd.Support4ExampleCrossFine4_4
import Research.Zpd.Support4ExampleCrossFine4_5
import Research.Zpd.Support4ExampleCrossFine4_6
import Research.Zpd.Support4ExampleCrossFine4_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 4. -/
lemma commonCrossRow_4 : crossRowCheck common0123 residual0123 4 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_4_0
  · exact commonCrossFine_4_1
  · exact commonCrossFine_4_2
  · exact commonCrossFine_4_3
  · exact commonCrossFine_4_4
  · exact commonCrossFine_4_5
  · exact commonCrossFine_4_6
  · exact commonCrossFine_4_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_4

end Zpd.FzpdM2.Sparse4
