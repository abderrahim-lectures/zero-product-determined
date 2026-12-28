import Research.Zpd.V0F4Positive0TriRow240
import Research.Zpd.V0F4Positive0TriRow241
import Research.Zpd.V0F4Positive0TriRow242
import Research.Zpd.V0F4Positive0TriRow243
import Research.Zpd.V0F4Positive0TriRow244
import Research.Zpd.V0F4Positive0TriRow245
import Research.Zpd.V0F4Positive0TriRow246
import Research.Zpd.V0F4Positive0TriRow247
import Research.Zpd.V0F4Positive0TriRow248
import Research.Zpd.V0F4Positive0TriRow249
import Research.Zpd.V0F4Positive0TriRow250
import Research.Zpd.V0F4Positive0TriRow251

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

/-- Reassemble triangular block 15 from independently checked rows. -/
lemma pos0TriBlock15_true : F4LiftCount.TriBlock pos0Zeros pos0Forms 15 = true := by
  unfold F4LiftCount.TriBlock
  apply allFin_intro
  intro k
  fin_cases k
  · exact pos0TriRow240_true
  · exact pos0TriRow241_true
  · exact pos0TriRow242_true
  · exact pos0TriRow243_true
  · exact pos0TriRow244_true
  · exact pos0TriRow245_true
  · exact pos0TriRow246_true
  · exact pos0TriRow247_true
  · exact pos0TriRow248_true
  · exact pos0TriRow249_true
  · exact pos0TriRow250_true
  · exact pos0TriRow251_true
  · rfl
  · rfl
  · rfl
  · rfl

end Zpd.FZPDM2.V0F4.StatusCert
