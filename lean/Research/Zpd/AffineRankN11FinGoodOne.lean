import Research.Zpd.AffineRankN11FinData

/-!
# Pure-Init certificate for `lem_exceptions` (first good-pair certificate)

This file holds part of the kernel-checked finite certificate for the
exceptional-pair count and span bounds used by `lem_exceptions`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
namespace N11Fin
theorem goodOne_check :
    goodOneData.all (fun p =>
      matEqB (xorSel p.2.1 knfbasis) p.1 && rankOneWitnessB p.2.2 p.1) = true := by rfl

theorem l0basisMasks_check :
    allZipB (fun (p : Mat × Nat) (m : Nat) => Nat.beq m p.2 && matEqB (xorSel m knfbasis) p.1)
      l0basisData l0basisMasks = true := by rfl

theorem knfbasisMasks_check :
    Nat.beq knfbasisMasks.length knfbasis.length &&
    allZipB (fun (p : Mat) (m : Nat) => matEqB (xorSel m knfbasis) p)
      knfbasis knfbasisMasks = true := by rfl

end N11Fin
