import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriFine30
import Research.Zpd.Support4ExampleTriFine31
import Research.Zpd.Support4ExampleTriFine32
import Research.Zpd.Support4ExampleTriFine33
import Research.Zpd.Support4ExampleTriFine34
import Research.Zpd.Support4ExampleTriFine35

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Six checked fine blocks assemble 30-row block 5. -/
lemma commonTriBlock_5 : triBlockCheck common0123 5 = true := by
  apply triBlockCheck_of_triFineBlocks
  intro k
  fin_cases k
  · exact commonTriFine_30
  · exact commonTriFine_31
  · exact commonTriFine_32
  · exact commonTriFine_33
  · exact commonTriFine_34
  · exact commonTriFine_35

#print axioms Zpd.FzpdM2.Sparse4.commonTriBlock_5

end Zpd.FzpdM2.Sparse4
