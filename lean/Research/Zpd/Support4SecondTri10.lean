import Research.Zpd.Support4SecondCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of tri block 10 of the support-`{0,7,16,23}` certificate. -/
theorem commonTriFine071623_10 : commonTriFine071623 (10 : Fin 22) = true := by
  exact of_decide_eq_true rfl

end Zpd.FzpdM2.Sparse4
