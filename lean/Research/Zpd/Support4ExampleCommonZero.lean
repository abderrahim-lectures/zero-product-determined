import Research.Zpd.Support4ExampleCommonZeroBlock0
import Research.Zpd.Support4ExampleCommonZeroBlock1
import Research.Zpd.Support4ExampleCommonZeroBlock2
import Research.Zpd.Support4ExampleCommonZeroBlock3
import Research.Zpd.Support4ExampleCommonZeroBlock4
import Research.Zpd.Support4ExampleCommonZeroBlock5
import Research.Zpd.Support4ExampleCommonZeroBlock6
import Research.Zpd.Support4ExampleCommonZeroBlock7

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- All eight checked row blocks cover the common-zero certificate. -/
lemma commonZeroCheckFast_0123 : commonZeroCheckFast support0123 common0123 = true := by
  apply commonZeroCheckFast_of_commonZeroBlocks
  intro b
  fin_cases b
  · exact commonZeroBlock_0
  · exact commonZeroBlock_1
  · exact commonZeroBlock_2
  · exact commonZeroBlock_3
  · exact commonZeroBlock_4
  · exact commonZeroBlock_5
  · exact commonZeroBlock_6
  · exact commonZeroBlock_7

/-- The fast common-zero check discharges the original certificate field. -/
lemma commonZeroCheck_0123 : commonZeroCheck support0123 common0123 = true := by
  exact commonZeroCheck_of_fast commonZeroCheckFast_0123

#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.commonZeroCheck_0123

end Zpd.FzpdM2.Sparse4
