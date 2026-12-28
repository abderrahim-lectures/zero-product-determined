import Research.Zpd.FzpdM2TraceZeroOrbitCore

/-! Duplicate-freeness of the raw recorded mask list. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZero

/-- The raw list has no duplicate numerals. -/
theorem negativeMasks_nodup_raw : negativeMasks.Nodup := by
  apply List.nodup_iff_length_dedup_eq.mpr
  rfl

end Zpd.FzpdM2.F2TraceZero
