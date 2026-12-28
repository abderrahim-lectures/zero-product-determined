import Research.Zpd.V0F4Positive0TriRow208
import Research.Zpd.V0F4Positive0TriRow209
import Research.Zpd.V0F4Positive0TriRow210
import Research.Zpd.V0F4Positive0TriRow211
import Research.Zpd.V0F4Positive0TriRow212
import Research.Zpd.V0F4Positive0TriRow213
import Research.Zpd.V0F4Positive0TriRow214
import Research.Zpd.V0F4Positive0TriRow215
import Research.Zpd.V0F4Positive0TriRow216
import Research.Zpd.V0F4Positive0TriRow217
import Research.Zpd.V0F4Positive0TriRow218
import Research.Zpd.V0F4Positive0TriRow219
import Research.Zpd.V0F4Positive0TriRow220
import Research.Zpd.V0F4Positive0TriRow221
import Research.Zpd.V0F4Positive0TriRow222
import Research.Zpd.V0F4Positive0TriRow223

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

/-- Reassemble triangular block 13 from independently checked rows. -/
lemma pos0TriBlock13_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 13 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow208_true
  · exact pos0TriRow209_true
  · exact pos0TriRow210_true
  · exact pos0TriRow211_true
  · exact pos0TriRow212_true
  · exact pos0TriRow213_true
  · exact pos0TriRow214_true
  · exact pos0TriRow215_true
  · exact pos0TriRow216_true
  · exact pos0TriRow217_true
  · exact pos0TriRow218_true
  · exact pos0TriRow219_true
  · exact pos0TriRow220_true
  · exact pos0TriRow221_true
  · exact pos0TriRow222_true
  · exact pos0TriRow223_true

end Zpd.FZPDM2.V0F4.StatusCert
