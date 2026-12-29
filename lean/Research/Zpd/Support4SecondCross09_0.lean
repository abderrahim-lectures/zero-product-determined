import Research.Zpd.Support4SecondCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- Residual test row 9 vanishes on common half 0 (121 points). -/
theorem residualCrossHalf071623_9_0 :
    residualCrossHalf071623 (9 : Fin 10) (0 : Fin 2) = true := by
  exact of_decide_eq_true rfl

end Zpd.FzpdM2.Sparse4
