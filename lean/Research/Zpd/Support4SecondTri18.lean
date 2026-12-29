import Research.Zpd.Support4SecondCore
import Research.Zpd.Support4SecondTriRow198
import Research.Zpd.Support4SecondTriRow199
import Research.Zpd.Support4SecondTriRow200
import Research.Zpd.Support4SecondTriRow201
import Research.Zpd.Support4SecondTriRow202
import Research.Zpd.Support4SecondTriRow203
import Research.Zpd.Support4SecondTriRow204
import Research.Zpd.Support4SecondTriRow205
import Research.Zpd.Support4SecondTriRow206
import Research.Zpd.Support4SecondTriRow207
import Research.Zpd.Support4SecondTriRow208

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eleven single-row checks assemble fine triangular block 18. -/
theorem commonTriFine071623_18 : commonTriFine071623 (18 : Fin 22) = true := by
  apply commonTriFine071623_of_rows
  intro k
  fin_cases k
  · exact commonTriRow071623_198
  · exact commonTriRow071623_199
  · exact commonTriRow071623_200
  · exact commonTriRow071623_201
  · exact commonTriRow071623_202
  · exact commonTriRow071623_203
  · exact commonTriRow071623_204
  · exact commonTriRow071623_205
  · exact commonTriRow071623_206
  · exact commonTriRow071623_207
  · exact commonTriRow071623_208

end Zpd.FzpdM2.Sparse4
