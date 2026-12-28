import Research.Zpd.V0F4Positive0TriRow224
import Research.Zpd.V0F4Positive0TriRow225
import Research.Zpd.V0F4Positive0TriRow226
import Research.Zpd.V0F4Positive0TriRow227
import Research.Zpd.V0F4Positive0TriRow228
import Research.Zpd.V0F4Positive0TriRow229
import Research.Zpd.V0F4Positive0TriRow230
import Research.Zpd.V0F4Positive0TriRow231
import Research.Zpd.V0F4Positive0TriRow232
import Research.Zpd.V0F4Positive0TriRow233
import Research.Zpd.V0F4Positive0TriRow234
import Research.Zpd.V0F4Positive0TriRow235
import Research.Zpd.V0F4Positive0TriRow236
import Research.Zpd.V0F4Positive0TriRow237
import Research.Zpd.V0F4Positive0TriRow238
import Research.Zpd.V0F4Positive0TriRow239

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

/-- Reassemble triangular block 14 from independently checked rows. -/
lemma pos0TriBlock14_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 14 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow224_true
  · exact pos0TriRow225_true
  · exact pos0TriRow226_true
  · exact pos0TriRow227_true
  · exact pos0TriRow228_true
  · exact pos0TriRow229_true
  · exact pos0TriRow230_true
  · exact pos0TriRow231_true
  · exact pos0TriRow232_true
  · exact pos0TriRow233_true
  · exact pos0TriRow234_true
  · exact pos0TriRow235_true
  · exact pos0TriRow236_true
  · exact pos0TriRow237_true
  · exact pos0TriRow238_true
  · exact pos0TriRow239_true

end Zpd.FZPDM2.V0F4.StatusCert
