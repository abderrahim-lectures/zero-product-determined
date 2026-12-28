import Research.Zpd.FzpdM2TraceZeroOrbitCore

/-! Canonical-form certificate for recorded negative-mask chunk 0. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZero

/-- Every mask in chunk 0 is the minimum of its proved affine orbit. -/
theorem negativeMasksChunk0_canonical_check :
    negativeMasksChunk0.all (fun m => decide (explicitCanonicalFast m = m)) = true := by
  rfl

end Zpd.FzpdM2.F2TraceZero
