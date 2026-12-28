import Research.Zpd.V0F4Positive0TriRow160
import Research.Zpd.V0F4Positive0TriRow161
import Research.Zpd.V0F4Positive0TriRow162
import Research.Zpd.V0F4Positive0TriRow163
import Research.Zpd.V0F4Positive0TriRow164
import Research.Zpd.V0F4Positive0TriRow165
import Research.Zpd.V0F4Positive0TriRow166
import Research.Zpd.V0F4Positive0TriRow167
import Research.Zpd.V0F4Positive0TriRow168
import Research.Zpd.V0F4Positive0TriRow169
import Research.Zpd.V0F4Positive0TriRow170
import Research.Zpd.V0F4Positive0TriRow171
import Research.Zpd.V0F4Positive0TriRow172
import Research.Zpd.V0F4Positive0TriRow173
import Research.Zpd.V0F4Positive0TriRow174
import Research.Zpd.V0F4Positive0TriRow175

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

/-- Reassemble triangular block 10 from independently checked rows. -/
lemma pos0TriBlock10_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 10 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow160_true
  · exact pos0TriRow161_true
  · exact pos0TriRow162_true
  · exact pos0TriRow163_true
  · exact pos0TriRow164_true
  · exact pos0TriRow165_true
  · exact pos0TriRow166_true
  · exact pos0TriRow167_true
  · exact pos0TriRow168_true
  · exact pos0TriRow169_true
  · exact pos0TriRow170_true
  · exact pos0TriRow171_true
  · exact pos0TriRow172_true
  · exact pos0TriRow173_true
  · exact pos0TriRow174_true
  · exact pos0TriRow175_true

end Zpd.FZPDM2.V0F4.StatusCert
