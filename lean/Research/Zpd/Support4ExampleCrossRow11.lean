import Research.Zpd.Support4ExampleCrossFine11_0
import Research.Zpd.Support4ExampleCrossFine11_1
import Research.Zpd.Support4ExampleCrossFine11_2
import Research.Zpd.Support4ExampleCrossFine11_3
import Research.Zpd.Support4ExampleCrossFine11_4
import Research.Zpd.Support4ExampleCrossFine11_5
import Research.Zpd.Support4ExampleCrossFine11_6
import Research.Zpd.Support4ExampleCrossFine11_7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eight 30-point checks assemble cross row 11. -/
lemma commonCrossRow_11 : crossRowCheck common0123 residual0123 11 = true := by
  apply crossRowCheck_of_crossFineBlocks
  intro b
  fin_cases b
  · exact commonCrossFine_11_0
  · exact commonCrossFine_11_1
  · exact commonCrossFine_11_2
  · exact commonCrossFine_11_3
  · exact commonCrossFine_11_4
  · exact commonCrossFine_11_5
  · exact commonCrossFine_11_6
  · exact commonCrossFine_11_7

#print axioms Zpd.FzpdM2.Sparse4.commonCrossRow_11

end Zpd.FzpdM2.Sparse4
