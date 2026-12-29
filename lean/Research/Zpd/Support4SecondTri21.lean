import Research.Zpd.Support4SecondCore
import Research.Zpd.Support4SecondTriRow231
import Research.Zpd.Support4SecondTriRow232
import Research.Zpd.Support4SecondTriRow233
import Research.Zpd.Support4SecondTriRow234
import Research.Zpd.Support4SecondTriRow235
import Research.Zpd.Support4SecondTriRow236
import Research.Zpd.Support4SecondTriRow237
import Research.Zpd.Support4SecondTriRow238
import Research.Zpd.Support4SecondTriRow239
import Research.Zpd.Support4SecondTriRow240
import Research.Zpd.Support4SecondTriRow241

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eleven single-row checks assemble fine triangular block 21. -/
theorem commonTriFine071623_21 : commonTriFine071623 (21 : Fin 22) = true := by
  apply commonTriFine071623_of_rows
  intro k
  fin_cases k
  · exact commonTriRow071623_231
  · exact commonTriRow071623_232
  · exact commonTriRow071623_233
  · exact commonTriRow071623_234
  · exact commonTriRow071623_235
  · exact commonTriRow071623_236
  · exact commonTriRow071623_237
  · exact commonTriRow071623_238
  · exact commonTriRow071623_239
  · exact commonTriRow071623_240
  · exact commonTriRow071623_241

end Zpd.FzpdM2.Sparse4
