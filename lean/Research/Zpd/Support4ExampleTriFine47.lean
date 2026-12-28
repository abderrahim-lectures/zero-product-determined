import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriRow235
import Research.Zpd.Support4ExampleTriRow236
import Research.Zpd.Support4ExampleTriRow237
import Research.Zpd.Support4ExampleTriRow238
import Research.Zpd.Support4ExampleTriRow239

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Five checked rows assemble fine block 47. -/
lemma commonTriFine_47 : triFineCheck common0123 47 = true := by
  apply triFineCheck_of_triRows
  intro k
  fin_cases k
  · exact commonTriRow_235
  · exact commonTriRow_236
  · exact commonTriRow_237
  · exact commonTriRow_238
  · exact commonTriRow_239

#print axioms Zpd.FzpdM2.Sparse4.commonTriFine_47

end Zpd.FzpdM2.Sparse4
