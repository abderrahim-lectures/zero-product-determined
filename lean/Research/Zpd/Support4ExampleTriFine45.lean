import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriRow225
import Research.Zpd.Support4ExampleTriRow226
import Research.Zpd.Support4ExampleTriRow227
import Research.Zpd.Support4ExampleTriRow228
import Research.Zpd.Support4ExampleTriRow229

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Five checked rows assemble fine block 45. -/
lemma commonTriFine_45 : triFineCheck common0123 45 = true := by
  apply triFineCheck_of_triRows
  intro k
  fin_cases k
  · exact commonTriRow_225
  · exact commonTriRow_226
  · exact commonTriRow_227
  · exact commonTriRow_228
  · exact commonTriRow_229

#print axioms Zpd.FzpdM2.Sparse4.commonTriFine_45

end Zpd.FzpdM2.Sparse4
