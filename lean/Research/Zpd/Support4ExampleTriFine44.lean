import Research.Zpd.Support4ExampleTriAssemblyCore
import Research.Zpd.Support4ExampleTriRow220
import Research.Zpd.Support4ExampleTriRow221
import Research.Zpd.Support4ExampleTriRow222
import Research.Zpd.Support4ExampleTriRow223
import Research.Zpd.Support4ExampleTriRow224

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Five checked rows assemble fine block 44. -/
lemma commonTriFine_44 : triFineCheck common0123 44 = true := by
  apply triFineCheck_of_triRows
  intro k
  fin_cases k
  · exact commonTriRow_220
  · exact commonTriRow_221
  · exact commonTriRow_222
  · exact commonTriRow_223
  · exact commonTriRow_224

#print axioms Zpd.FzpdM2.Sparse4.commonTriFine_44

end Zpd.FzpdM2.Sparse4
