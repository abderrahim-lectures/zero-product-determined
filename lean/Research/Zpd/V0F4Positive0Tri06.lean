import Research.Zpd.V0F4Positive0TriRow096
import Research.Zpd.V0F4Positive0TriRow097
import Research.Zpd.V0F4Positive0TriRow098
import Research.Zpd.V0F4Positive0TriRow099
import Research.Zpd.V0F4Positive0TriRow100
import Research.Zpd.V0F4Positive0TriRow101
import Research.Zpd.V0F4Positive0TriRow102
import Research.Zpd.V0F4Positive0TriRow103
import Research.Zpd.V0F4Positive0TriRow104
import Research.Zpd.V0F4Positive0TriRow105
import Research.Zpd.V0F4Positive0TriRow106
import Research.Zpd.V0F4Positive0TriRow107
import Research.Zpd.V0F4Positive0TriRow108
import Research.Zpd.V0F4Positive0TriRow109
import Research.Zpd.V0F4Positive0TriRow110
import Research.Zpd.V0F4Positive0TriRow111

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

/-- Reassemble triangular block six from independently checked rows. -/
lemma pos0TriBlock06_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 6 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow096_true
  · exact pos0TriRow097_true
  · exact pos0TriRow098_true
  · exact pos0TriRow099_true
  · exact pos0TriRow100_true
  · exact pos0TriRow101_true
  · exact pos0TriRow102_true
  · exact pos0TriRow103_true
  · exact pos0TriRow104_true
  · exact pos0TriRow105_true
  · exact pos0TriRow106_true
  · exact pos0TriRow107_true
  · exact pos0TriRow108_true
  · exact pos0TriRow109_true
  · exact pos0TriRow110_true
  · exact pos0TriRow111_true

end Zpd.FZPDM2.V0F4.StatusCert
