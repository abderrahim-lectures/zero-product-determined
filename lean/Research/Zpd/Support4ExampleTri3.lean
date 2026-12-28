import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriFine18
import Research.Zpd.Support4ExampleTriFine19
import Research.Zpd.Support4ExampleTriFine20
import Research.Zpd.Support4ExampleTriFine21
import Research.Zpd.Support4ExampleTriFine22
import Research.Zpd.Support4ExampleTriFine23

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Six checked fine blocks assemble 30-row block 3. -/
lemma commonTriBlock_3 : triBlockCheck common0123 3 = true := by
  apply triBlockCheck_of_triFineBlocks
  intro k
  fin_cases k
  · exact commonTriFine_18
  · exact commonTriFine_19
  · exact commonTriFine_20
  · exact commonTriFine_21
  · exact commonTriFine_22
  · exact commonTriFine_23

#print axioms Zpd.FzpdM2.Sparse4.commonTriBlock_3

end Zpd.FzpdM2.Sparse4
