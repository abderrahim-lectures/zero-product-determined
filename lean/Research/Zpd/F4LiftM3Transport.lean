import Research.Zpd.F4LiftM3
import Research.Zpd.F4LiftCount

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F4Arithmetic

namespace Zpd.FzpdM2.F4LiftCount

open ExamplesF4 ExamplesF4Code F4Arithmetic.F4

/-- The concrete model has characteristic two, checked by finite reduction. -/
local instance f4CharP : CharP F4 2 :=
  (CharP.charP_iff_prime_eq_zero (R := F4) Nat.prime_two).2 (of_decide_eq_true rfl)

/-- The binary representative of the mask `0x000003`. -/
def binaryM3 : P4c (ZMod 2) := ![1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

/-- The concrete `F₄` mask is the Boolean embedding of its binary representative. -/
lemma m3Alpha_eq_embed : m3Alpha = embedF2 (F := F4) binaryM3 := by
  funext j
  fin_cases j <;> rfl

/-- The embedded binary mask `0x000003` is positive over the ledger's
`GaloisField 2 2`.  This is one of the 35 rescued statuses used by the full
census; the binary-negative and exhaustive rescued-count inputs remain separate. -/
theorem isFZPD4_embed_binaryM3_galois :
    IsFZPD4 (embedF2 (F := GaloisField 2 2) binaryM3) := by
  let e := F4.ringEquivGaloisField
  have hpos : IsFZPD4 (mapP4c e m3Alpha) :=
    (isFZPD4_mapP4c_iff e m3Alpha).mpr isFZPD4_m3
  rw [m3Alpha_eq_embed, mapP4c_embedF2] at hpos
  exact hpos

end Zpd.FzpdM2.F4LiftCount
