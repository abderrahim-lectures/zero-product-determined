import Research.Zpd.V0F4Positive0TriRow112
import Research.Zpd.V0F4Positive0TriRow113
import Research.Zpd.V0F4Positive0TriRow114
import Research.Zpd.V0F4Positive0TriRow115
import Research.Zpd.V0F4Positive0TriRow116
import Research.Zpd.V0F4Positive0TriRow117
import Research.Zpd.V0F4Positive0TriRow118
import Research.Zpd.V0F4Positive0TriRow119
import Research.Zpd.V0F4Positive0TriRow120
import Research.Zpd.V0F4Positive0TriRow121
import Research.Zpd.V0F4Positive0TriRow122
import Research.Zpd.V0F4Positive0TriRow123
import Research.Zpd.V0F4Positive0TriRow124
import Research.Zpd.V0F4Positive0TriRow125
import Research.Zpd.V0F4Positive0TriRow126
import Research.Zpd.V0F4Positive0TriRow127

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

/-- Reassemble triangular block 7 from independently checked rows. -/
lemma pos0TriBlock07_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 7 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow112_true
  · exact pos0TriRow113_true
  · exact pos0TriRow114_true
  · exact pos0TriRow115_true
  · exact pos0TriRow116_true
  · exact pos0TriRow117_true
  · exact pos0TriRow118_true
  · exact pos0TriRow119_true
  · exact pos0TriRow120_true
  · exact pos0TriRow121_true
  · exact pos0TriRow122_true
  · exact pos0TriRow123_true
  · exact pos0TriRow124_true
  · exact pos0TriRow125_true
  · exact pos0TriRow126_true
  · exact pos0TriRow127_true

end Zpd.FZPDM2.V0F4.StatusCert
