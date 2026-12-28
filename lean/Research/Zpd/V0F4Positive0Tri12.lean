import Research.Zpd.V0F4Positive0TriRow192
import Research.Zpd.V0F4Positive0TriRow193
import Research.Zpd.V0F4Positive0TriRow194
import Research.Zpd.V0F4Positive0TriRow195
import Research.Zpd.V0F4Positive0TriRow196
import Research.Zpd.V0F4Positive0TriRow197
import Research.Zpd.V0F4Positive0TriRow198
import Research.Zpd.V0F4Positive0TriRow199
import Research.Zpd.V0F4Positive0TriRow200
import Research.Zpd.V0F4Positive0TriRow201
import Research.Zpd.V0F4Positive0TriRow202
import Research.Zpd.V0F4Positive0TriRow203
import Research.Zpd.V0F4Positive0TriRow204
import Research.Zpd.V0F4Positive0TriRow205
import Research.Zpd.V0F4Positive0TriRow206
import Research.Zpd.V0F4Positive0TriRow207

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

/-- Reassemble triangular block 12 from independently checked rows. -/
lemma pos0TriBlock12_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 12 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow192_true
  · exact pos0TriRow193_true
  · exact pos0TriRow194_true
  · exact pos0TriRow195_true
  · exact pos0TriRow196_true
  · exact pos0TriRow197_true
  · exact pos0TriRow198_true
  · exact pos0TriRow199_true
  · exact pos0TriRow200_true
  · exact pos0TriRow201_true
  · exact pos0TriRow202_true
  · exact pos0TriRow203_true
  · exact pos0TriRow204_true
  · exact pos0TriRow205_true
  · exact pos0TriRow206_true
  · exact pos0TriRow207_true

end Zpd.FZPDM2.V0F4.StatusCert
