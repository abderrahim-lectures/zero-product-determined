import Research.Zpd.FzpdM2V0F3Data

/-!
# Enumeration of the 96 group elements

This module enumerates the scalar and signed-permutation group used by Burnside's lemma.
-/

open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F3

/-- The restriction of a fixed-point matrix to the eight scalar-blind coordinates. -/
def fixedMatrixV0 (i : Fin 96) : Matrix (Fin 23) (Fin 8) (ZMod 3) :=
  fixedMatrix (ZMod 3) (hOf96 i) * v0BasisN

/-- The 96-entry enumeration of scaled symmetries is bijective, checked by the kernel. -/
lemma hOf96_bijective : Function.Bijective hOf96 := of_decide_eq_true rfl

/-- Package the enumeration as an equivalence; application remains definitionally `hOf96`. -/
noncomputable def h96Equiv : Fin 96 ≃ (ZMod 3)ˣ × G4Paper :=
  Equiv.ofBijective hOf96 hOf96_bijective

end Zpd.FZPDM2.V0F3
