import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriFine36
import Research.Zpd.Support4ExampleTriFine37
import Research.Zpd.Support4ExampleTriFine38
import Research.Zpd.Support4ExampleTriFine39
import Research.Zpd.Support4ExampleTriFine40
import Research.Zpd.Support4ExampleTriFine41

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Six checked fine blocks assemble 30-row block 6. -/
lemma commonTriBlock_6 : triBlockCheck common0123 6 = true := by
  apply triBlockCheck_of_triFineBlocks
  intro k
  fin_cases k
  · exact commonTriFine_36
  · exact commonTriFine_37
  · exact commonTriFine_38
  · exact commonTriFine_39
  · exact commonTriFine_40
  · exact commonTriFine_41

#print axioms Zpd.FzpdM2.Sparse4.commonTriBlock_6

end Zpd.FzpdM2.Sparse4
