import Research.Zpd.AffineRankN11FinData

/-!
# Pure-Init certificate for `lem_exceptions` (extra certificate check)

This file holds part of the kernel-checked finite certificate for the
exceptional-pair count and span bounds used by `lem_exceptions`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
namespace N11Fin

def fastCheckExtraAll : Bool :=
  specialB.all (fun mu => specialA.all (fun nu =>
    match fastCertExtra mu nu with
    | some c => checkFastCover (fun M => vecMulNZ nu M || mulVecNZ M mu) c
    | none => true))

theorem fastCheckExtraAll_true : fastCheckExtraAll = true := by rfl

end N11Fin
