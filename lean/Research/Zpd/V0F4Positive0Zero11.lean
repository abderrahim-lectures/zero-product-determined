import Research.Zpd.V0F4Positive0Data

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.Bits4

namespace Zpd.FZPDM2.V0F4.StatusCert
open Zpd.FzpdM2.ExamplesF4Code
open Zpd.FzpdM2.ExamplesF4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Independently kernel-checked zero slice 11 for representative zero. -/
lemma pos0ZeroBlock11_true : F4LiftCount.ZeroBlock pos0Terms pos0Zeros 11 = true := by
  exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4.StatusCert
