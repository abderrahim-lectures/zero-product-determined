import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriFine24
import Research.Zpd.Support4ExampleTriFine25
import Research.Zpd.Support4ExampleTriFine26
import Research.Zpd.Support4ExampleTriFine27
import Research.Zpd.Support4ExampleTriFine28
import Research.Zpd.Support4ExampleTriFine29

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Six checked fine blocks assemble 30-row block 4. -/
lemma commonTriBlock_4 : triBlockCheck common0123 4 = true := by
  apply triBlockCheck_of_triFineBlocks
  intro k
  fin_cases k
  · exact commonTriFine_24
  · exact commonTriFine_25
  · exact commonTriFine_26
  · exact commonTriFine_27
  · exact commonTriFine_28
  · exact commonTriFine_29

#print axioms Zpd.FzpdM2.Sparse4.commonTriBlock_4

end Zpd.FzpdM2.Sparse4
