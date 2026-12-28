import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriRow230
import Research.Zpd.Support4ExampleTriRow231
import Research.Zpd.Support4ExampleTriRow232
import Research.Zpd.Support4ExampleTriRow233
import Research.Zpd.Support4ExampleTriRow234

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Five checked rows assemble fine block 46. -/
lemma commonTriFine_46 : triFineCheck common0123 46 = true := by
  apply triFineCheck_of_triRows
  intro k
  fin_cases k
  · exact commonTriRow_230
  · exact commonTriRow_231
  · exact commonTriRow_232
  · exact commonTriRow_233
  · exact commonTriRow_234

#print axioms Zpd.FzpdM2.Sparse4.commonTriFine_46

end Zpd.FzpdM2.Sparse4
