import Research.Zpd.AffineRankN11FinData

/-!
# Pure-Init certificate for `lem_exceptions` (exceptional-pair check)

This file holds part of the kernel-checked finite certificate for the
exceptional-pair count and span bounds used by `lem_exceptions`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
namespace N11Fin

/-- Exceptional-certificate checker using the stored rank-two row witnesses
instead of re-running the full `rankTwoRowsBool` search for every entry. -/
def checkFastExcW (mu nu : Nat) (c : FastExcCert) : Bool :=
  Nat.beq c.basis.length 31 && Nat.beq c.masks.length 31 && Nat.beq c.coeffs.length 31 &&
  allZipB (fun (m : Nat) (i : Fin 588) => Nat.beq m (goodTwoAt i).2.1) c.masks c.basis &&
  c.basis.all (fun i =>
    rankTwoWitnessB (goodTwoAt i).2.2.1 (goodTwoAt i).2.2.2 (goodTwoAt i).1 &&
      (vecMulNZ nu (goodTwoAt i).1 && mulVecNZ (goodTwoAt i).1 mu)) &&
  allZipB (fun t m =>
    Nat.beq (xorSelNatMask m c.masks) t)
    knfbasisMasks c.coeffs

def fastCheckExcAllW : Bool :=
  specialB.all (fun mu => specialA.all (fun nu =>
    match fastExcCertFn mu nu with
    | some e => checkFastExcW mu nu e
    | none => true))

theorem fastCheckExcAllW_true : fastCheckExcAllW = true := by rfl

end N11Fin
