import Research.Zpd.Support4SecondCore
import Research.Zpd.Support4SecondTriRow187
import Research.Zpd.Support4SecondTriRow188
import Research.Zpd.Support4SecondTriRow189
import Research.Zpd.Support4SecondTriRow190
import Research.Zpd.Support4SecondTriRow191
import Research.Zpd.Support4SecondTriRow192
import Research.Zpd.Support4SecondTriRow193
import Research.Zpd.Support4SecondTriRow194
import Research.Zpd.Support4SecondTriRow195
import Research.Zpd.Support4SecondTriRow196
import Research.Zpd.Support4SecondTriRow197

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eleven single-row checks assemble fine triangular block 17. -/
theorem commonTriFine071623_17 : commonTriFine071623 (17 : Fin 22) = true := by
  apply commonTriFine071623_of_rows
  intro k
  fin_cases k
  · exact commonTriRow071623_187
  · exact commonTriRow071623_188
  · exact commonTriRow071623_189
  · exact commonTriRow071623_190
  · exact commonTriRow071623_191
  · exact commonTriRow071623_192
  · exact commonTriRow071623_193
  · exact commonTriRow071623_194
  · exact commonTriRow071623_195
  · exact commonTriRow071623_196
  · exact commonTriRow071623_197

end Zpd.FzpdM2.Sparse4
