import Research.Zpd.V0F4MinBlock00
import Research.Zpd.V0F4MinBlock01
import Research.Zpd.V0F4MinBlock02
import Research.Zpd.V0F4MinBlock03
import Research.Zpd.V0F4MinBlock04
import Research.Zpd.V0F4MinBlock05
import Research.Zpd.V0F4MinBlock06
import Research.Zpd.V0F4MinBlock07
import Research.Zpd.V0F4MinBlock08
import Research.Zpd.V0F4MinBlock09
import Research.Zpd.V0F4MinBlock10
import Research.Zpd.V0F4MinBlock11

/-!
# Global minimum-code computation for the 691-point transversal -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The expected raw minima in their actual `WithTop Nat` type. -/
def minCodesTop : List (WithTop Nat) := minCodes.map WithTop.some

/-- The 691 fast raw minima are exactly the checked block data. -/
theorem v0f4RepCoords_map_fastRawMin :
    v0f4RepCoords.map packedFastOrbitRawMin = minCodesTop := by
  rw [← repBlocks_join]
  unfold minCodesTop minCodes repBlocks minBlocks
  simp only [List.flatten_cons, List.flatten_nil]
  conv_lhs => rw [List.map_append, minBlock00_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock01_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock02_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock03_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock04_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock05_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock06_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock07_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock08_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock09_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock10_spec]
  conv_rhs => rw [List.map_append]
  conv_lhs => rw [List.map_append, minBlock11_spec]
  conv_rhs => rw [List.map_append]
  rfl

/-- All 691 raw minimum codes are distinct. -/
theorem minCodes_nodup : minCodes.Nodup := by
  exact of_decide_eq_true rfl

/-- `WithTop.some` preserves duplicate-freeness by injectivity. -/
theorem minCodesTop_nodup : minCodesTop.Nodup := by
  exact minCodes_nodup.map (fun _ _ h => Option.some.inj h)

/-- Consequently the fast raw-minimum map over all representatives is
duplicate-free. -/
theorem v0f4RepCoords_fastRawMin_nodup :
    (v0f4RepCoords.map packedFastOrbitRawMin).Nodup := by
  rw [v0f4RepCoords_map_fastRawMin]
  exact minCodesTop_nodup

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4RepCoords_map_fastRawMin
#print axioms Zpd.FZPDM2.V0F4.minCodesTop
#print axioms Zpd.FZPDM2.V0F4.minCodes_nodup
#print axioms Zpd.FZPDM2.V0F4.minCodesTop_nodup
#print axioms Zpd.FZPDM2.V0F4.v0f4RepCoords_fastRawMin_nodup
