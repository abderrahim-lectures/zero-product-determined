import Research.Zpd.AffineRankN11FinData

/-!
# Pure-Init certificate for `lem_exceptions` (second good-pair certificate)

This file holds part of the kernel-checked finite certificate for the
exceptional-pair count and span bounds used by `lem_exceptions`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
namespace N11Fin
theorem goodTwo_check :
    goodTwoData.all (fun p =>
      matEqB (xorSel p.2.1 knfbasis) p.1 && rankTwoWitnessB p.2.2.1 p.2.2.2 p.1) = true := by rfl

end N11Fin
