import Research.Zpd.Support4SecondCore
import Research.Zpd.Support4SecondTriRow209
import Research.Zpd.Support4SecondTriRow210
import Research.Zpd.Support4SecondTriRow211
import Research.Zpd.Support4SecondTriRow212
import Research.Zpd.Support4SecondTriRow213
import Research.Zpd.Support4SecondTriRow214
import Research.Zpd.Support4SecondTriRow215
import Research.Zpd.Support4SecondTriRow216
import Research.Zpd.Support4SecondTriRow217
import Research.Zpd.Support4SecondTriRow218
import Research.Zpd.Support4SecondTriRow219

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Eleven single-row checks assemble fine triangular block 19. -/
theorem commonTriFine071623_19 : commonTriFine071623 (19 : Fin 22) = true := by
  apply commonTriFine071623_of_rows
  intro k
  fin_cases k
  · exact commonTriRow071623_209
  · exact commonTriRow071623_210
  · exact commonTriRow071623_211
  · exact commonTriRow071623_212
  · exact commonTriRow071623_213
  · exact commonTriRow071623_214
  · exact commonTriRow071623_215
  · exact commonTriRow071623_216
  · exact commonTriRow071623_217
  · exact commonTriRow071623_218
  · exact commonTriRow071623_219

end Zpd.FzpdM2.Sparse4
