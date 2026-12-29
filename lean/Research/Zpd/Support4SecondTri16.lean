import Research.Zpd.Support4SecondCore
import Research.Zpd.Support4SecondTriRow176
import Research.Zpd.Support4SecondTriRow177
import Research.Zpd.Support4SecondTriRow178
import Research.Zpd.Support4SecondTriRow179
import Research.Zpd.Support4SecondTriRow180
import Research.Zpd.Support4SecondTriRow181
import Research.Zpd.Support4SecondTriRow182
import Research.Zpd.Support4SecondTriRow183
import Research.Zpd.Support4SecondTriRow184
import Research.Zpd.Support4SecondTriRow185
import Research.Zpd.Support4SecondTriRow186

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eleven single-row checks assemble fine triangular block 16. -/
theorem commonTriFine071623_16 : commonTriFine071623 (16 : Fin 22) = true := by
  apply commonTriFine071623_of_rows
  intro k
  fin_cases k
  · exact commonTriRow071623_176
  · exact commonTriRow071623_177
  · exact commonTriRow071623_178
  · exact commonTriRow071623_179
  · exact commonTriRow071623_180
  · exact commonTriRow071623_181
  · exact commonTriRow071623_182
  · exact commonTriRow071623_183
  · exact commonTriRow071623_184
  · exact commonTriRow071623_185
  · exact commonTriRow071623_186

end Zpd.FzpdM2.Sparse4
