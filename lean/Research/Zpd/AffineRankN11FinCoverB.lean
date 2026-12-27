import Research.Zpd.AffineRankN11FinData

/-!
# Pure-Init certificate for `lem_exceptions` (cover certificate B for the exceptional-pair rank bound)

This file holds part of the kernel-checked finite certificate for the
exceptional-pair count and span bounds used by `lem_exceptions`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
namespace N11Fin
theorem fastCheckBAll_true : fastCheckBAll = true := by rfl
end N11Fin
