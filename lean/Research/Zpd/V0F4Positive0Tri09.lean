import Research.Zpd.V0F4Positive0TriRow144
import Research.Zpd.V0F4Positive0TriRow145
import Research.Zpd.V0F4Positive0TriRow146
import Research.Zpd.V0F4Positive0TriRow147
import Research.Zpd.V0F4Positive0TriRow148
import Research.Zpd.V0F4Positive0TriRow149
import Research.Zpd.V0F4Positive0TriRow150
import Research.Zpd.V0F4Positive0TriRow151
import Research.Zpd.V0F4Positive0TriRow152
import Research.Zpd.V0F4Positive0TriRow153
import Research.Zpd.V0F4Positive0TriRow154
import Research.Zpd.V0F4Positive0TriRow155
import Research.Zpd.V0F4Positive0TriRow156
import Research.Zpd.V0F4Positive0TriRow157
import Research.Zpd.V0F4Positive0TriRow158
import Research.Zpd.V0F4Positive0TriRow159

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

/-- Reassemble triangular block 9 from independently checked rows. -/
lemma pos0TriBlock09_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 9 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow144_true
  · exact pos0TriRow145_true
  · exact pos0TriRow146_true
  · exact pos0TriRow147_true
  · exact pos0TriRow148_true
  · exact pos0TriRow149_true
  · exact pos0TriRow150_true
  · exact pos0TriRow151_true
  · exact pos0TriRow152_true
  · exact pos0TriRow153_true
  · exact pos0TriRow154_true
  · exact pos0TriRow155_true
  · exact pos0TriRow156_true
  · exact pos0TriRow157_true
  · exact pos0TriRow158_true
  · exact pos0TriRow159_true

end Zpd.FZPDM2.V0F4.StatusCert
