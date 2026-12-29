import Research.Zpd.Support4SecondCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Kernel check of the strict triangular equations in common row 205. -/
theorem commonTriRow071623_205 : commonTriRow071623 (205 : Fin 242) = true := by
  exact of_decide_eq_true rfl

end Zpd.FzpdM2.Sparse4
