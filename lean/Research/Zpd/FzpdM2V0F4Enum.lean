import Research.Zpd.FzpdM2V0F4Data

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The fixed-point matrix restricted to eight normalized `V₀` coordinates. -/
def fixedMatrixV0 (i : Fin 144) : Matrix (Fin 23) (Fin 8) GF4c :=
  fixedMatrix GF4c (hOf144 i) * v0BasisN

/-- The 144-entry enumeration of scaled symmetries is bijective. -/
lemma hOf144_bijective : Function.Bijective hOf144 := of_decide_eq_true rfl

/-- Package the enumeration as an equivalence; application remains `hOf144`. -/
noncomputable def h144Equiv : Fin 144 ≃ GF4cˣ × G4Paper :=
  Equiv.ofBijective hOf144 hOf144_bijective

end Zpd.FZPDM2.V0F4
