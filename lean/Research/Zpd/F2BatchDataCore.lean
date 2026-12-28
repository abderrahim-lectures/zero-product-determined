import Research.Zpd.F2BatchSemantics

/-! Packed small independence data for a family of negative representatives. -/

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits

namespace Zpd.FZPDM2.F2NegCert

/-- Extract a four-bit matrix code from one lane. -/
def nibbleAt (x : Nat) (i : Nat) : Nat := (x >>> (4 * i)) &&& 15

/-- Assemble the canonical small independence test from packed matrix codes,
coefficient lanes, and sparse-support lanes. -/
def laneNegData (x : Fin 4 → Fin 4 → Nat) (y z : Fin 4 → Nat)
    (c : Fin 24 → Nat) (phi : Fin 256 → Nat) (i : Nat) : NegData :=
  { coeff := laneCoeff c i
    supp := laneSupp phi i
    X := fun k s => nibbleAt (x k s) i
    Y := fun s => nibbleAt (y s) i
    C := fun k => Nat.testBit (z k) i }

end Zpd.FZPDM2.F2NegCert
