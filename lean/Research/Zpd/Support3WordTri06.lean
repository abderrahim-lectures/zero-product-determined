import Research.Zpd.Support3WordData

/-! One 16-row block of the single-word triangular dual certificate. -/

open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.SupportF3

open Zpd.FzpdM2.Sparse4

/-- Kernel check of triangular rows 96 through 111. -/
lemma singleWordCert_fastTriBlock06 :
    singleWordCert.fastTriBlockCheck 96 112 = true := by
  rfl

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.singleWordCert_fastTriBlock06
