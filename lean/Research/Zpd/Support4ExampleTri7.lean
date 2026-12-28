import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriFine42
import Research.Zpd.Support4ExampleTriFine43
import Research.Zpd.Support4ExampleTriFine44
import Research.Zpd.Support4ExampleTriFine45
import Research.Zpd.Support4ExampleTriFine46
import Research.Zpd.Support4ExampleTriFine47

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Six checked fine blocks assemble 30-row block 7. -/
lemma commonTriBlock_7 : triBlockCheck common0123 7 = true := by
  apply triBlockCheck_of_triFineBlocks
  intro k
  fin_cases k
  · exact commonTriFine_42
  · exact commonTriFine_43
  · exact commonTriFine_44
  · exact commonTriFine_45
  · exact commonTriFine_46
  · exact commonTriFine_47

#print axioms Zpd.FzpdM2.Sparse4.commonTriBlock_7

end Zpd.FzpdM2.Sparse4
