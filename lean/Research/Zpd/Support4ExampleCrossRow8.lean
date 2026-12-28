import Research.Zpd.Support4ExampleCrossFine8_0
import Research.Zpd.Support4ExampleCrossFine8_1
import Research.Zpd.Support4ExampleCrossFine8_2
import Research.Zpd.Support4ExampleCrossFine8_3
import Research.Zpd.Support4ExampleCrossFine8_4
import Research.Zpd.Support4ExampleCrossFine8_5
import Research.Zpd.Support4ExampleCrossFine8_6
import Research.Zpd.Support4ExampleCrossFine8_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 8. -/
lemma commonCrossRow_8 : crossRowCheck common0123 residual0123 8 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_8_0
  · exact commonCrossFine_8_1
  · exact commonCrossFine_8_2
  · exact commonCrossFine_8_3
  · exact commonCrossFine_8_4
  · exact commonCrossFine_8_5
  · exact commonCrossFine_8_6
  · exact commonCrossFine_8_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_8

end Zpd.FzpdM2.Sparse4
