import Research.Zpd.V0F4Positive0TriRow128
import Research.Zpd.V0F4Positive0TriRow129
import Research.Zpd.V0F4Positive0TriRow130
import Research.Zpd.V0F4Positive0TriRow131
import Research.Zpd.V0F4Positive0TriRow132
import Research.Zpd.V0F4Positive0TriRow133
import Research.Zpd.V0F4Positive0TriRow134
import Research.Zpd.V0F4Positive0TriRow135
import Research.Zpd.V0F4Positive0TriRow136
import Research.Zpd.V0F4Positive0TriRow137
import Research.Zpd.V0F4Positive0TriRow138
import Research.Zpd.V0F4Positive0TriRow139
import Research.Zpd.V0F4Positive0TriRow140
import Research.Zpd.V0F4Positive0TriRow141
import Research.Zpd.V0F4Positive0TriRow142
import Research.Zpd.V0F4Positive0TriRow143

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

/-- Reassemble triangular block 8 from independently checked rows. -/
lemma pos0TriBlock08_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 8 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow128_true
  · exact pos0TriRow129_true
  · exact pos0TriRow130_true
  · exact pos0TriRow131_true
  · exact pos0TriRow132_true
  · exact pos0TriRow133_true
  · exact pos0TriRow134_true
  · exact pos0TriRow135_true
  · exact pos0TriRow136_true
  · exact pos0TriRow137_true
  · exact pos0TriRow138_true
  · exact pos0TriRow139_true
  · exact pos0TriRow140_true
  · exact pos0TriRow141_true
  · exact pos0TriRow142_true
  · exact pos0TriRow143_true

end Zpd.FZPDM2.V0F4.StatusCert
