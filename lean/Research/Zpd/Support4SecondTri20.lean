import Research.Zpd.Support4SecondCore
import Research.Zpd.Support4SecondTriRow220
import Research.Zpd.Support4SecondTriRow221
import Research.Zpd.Support4SecondTriRow222
import Research.Zpd.Support4SecondTriRow223
import Research.Zpd.Support4SecondTriRow224
import Research.Zpd.Support4SecondTriRow225
import Research.Zpd.Support4SecondTriRow226
import Research.Zpd.Support4SecondTriRow227
import Research.Zpd.Support4SecondTriRow228
import Research.Zpd.Support4SecondTriRow229
import Research.Zpd.Support4SecondTriRow230

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eleven single-row checks assemble fine triangular block 20. -/
theorem commonTriFine071623_20 : commonTriFine071623 (20 : Fin 22) = true := by
  apply commonTriFine071623_of_rows
  intro k
  fin_cases k
  · exact commonTriRow071623_220
  · exact commonTriRow071623_221
  · exact commonTriRow071623_222
  · exact commonTriRow071623_223
  · exact commonTriRow071623_224
  · exact commonTriRow071623_225
  · exact commonTriRow071623_226
  · exact commonTriRow071623_227
  · exact commonTriRow071623_228
  · exact commonTriRow071623_229
  · exact commonTriRow071623_230

end Zpd.FzpdM2.Sparse4
