import Research.Zpd.Support4SecondCore

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- The ten residual points are zeros of the all-ones quartic. -/
theorem residualZeroCheckFast071623 : zeroCheckFast residual071623 = true := by
  exact of_decide_eq_true rfl

/-- Every residual diagonal pairing is one. -/
theorem residualDiagCheckFast071623 : diagCheckFast residual071623 = true := by
  exact of_decide_eq_true rfl

/-- The residual block is strictly triangular. -/
theorem residualTriCheckFast071623 : triCheckFast residual071623 = true := by
  exact of_decide_eq_true rfl

end Zpd.FzpdM2.Sparse4
