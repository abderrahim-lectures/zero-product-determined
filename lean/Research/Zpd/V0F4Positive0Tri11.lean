import Research.Zpd.V0F4Positive0TriRow176
import Research.Zpd.V0F4Positive0TriRow177
import Research.Zpd.V0F4Positive0TriRow178
import Research.Zpd.V0F4Positive0TriRow179
import Research.Zpd.V0F4Positive0TriRow180
import Research.Zpd.V0F4Positive0TriRow181
import Research.Zpd.V0F4Positive0TriRow182
import Research.Zpd.V0F4Positive0TriRow183
import Research.Zpd.V0F4Positive0TriRow184
import Research.Zpd.V0F4Positive0TriRow185
import Research.Zpd.V0F4Positive0TriRow186
import Research.Zpd.V0F4Positive0TriRow187
import Research.Zpd.V0F4Positive0TriRow188
import Research.Zpd.V0F4Positive0TriRow189
import Research.Zpd.V0F4Positive0TriRow190
import Research.Zpd.V0F4Positive0TriRow191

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

/-- Reassemble triangular block 11 from independently checked rows. -/
lemma pos0TriBlock11_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 11 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow176_true
  · exact pos0TriRow177_true
  · exact pos0TriRow178_true
  · exact pos0TriRow179_true
  · exact pos0TriRow180_true
  · exact pos0TriRow181_true
  · exact pos0TriRow182_true
  · exact pos0TriRow183_true
  · exact pos0TriRow184_true
  · exact pos0TriRow185_true
  · exact pos0TriRow186_true
  · exact pos0TriRow187_true
  · exact pos0TriRow188_true
  · exact pos0TriRow189_true
  · exact pos0TriRow190_true
  · exact pos0TriRow191_true

end Zpd.FZPDM2.V0F4.StatusCert
