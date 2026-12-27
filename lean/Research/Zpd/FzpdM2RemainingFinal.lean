import Research.Zpd.FzpdM2FinalAssembly
import Research.Zpd.FzpdM2F3Final

/-!
# Remaining degree-three and degree-four items from `prop:char3-all`

This module exposes the unconditional top-level theorems obtained by applying
the `FzpdM2FinalAssembly` reductions to the canonical characteristic-three
census `Zpd.FzpdM2.Char3Cert.paper_prop_char3_all`.  It proves `prop:char3-all`
itself and the four items that had been waiting for it: `thm:uniform-deg3`
(corrected form), `thm:core-reduction`, `cor:deg4-regular-zero-positive`, and
`thm:small-fields-deg3`.
-/

namespace Zpd.FzpdM2.Final

universe u

open Zpd.FzpdM2

/-- `prop:char3-all` in its exact ledger formulation, over every
characteristic-three field. -/
theorem paper_prop_char3_all.{v} : Statement_char3_all.{v} :=
  Zpd.FzpdM2.Char3Cert.paper_prop_char3_all.{v}

/-- `thm:uniform-deg3` in corrected form, over every field. -/
theorem paper_thm_uniform_deg3 : Statement_uniform_deg3_fixed.{u} :=
  Zpd.FzpdM2.FinalAssembly.paper_uniform_deg3_of_char3 paper_prop_char3_all

/-- `thm:core-reduction`, unconditional from the proved degree-three classification. -/
theorem paper_thm_core_reduction : Statement_core_reduction.{u} :=
  Zpd.FzpdM2.FinalAssembly.paper_core_reduction_of_char3 paper_prop_char3_all

/-- `cor:deg4-regular-zero-positive` over algebraically closed fields. -/
theorem paper_cor_deg4_regular_zero_positive :
    Statement_deg4_regular_zero_positive.{u} :=
  Zpd.FzpdM2.FinalAssembly.paper_deg4_regular_zero_positive_of_char3 paper_prop_char3_all

/-- `thm:small-fields-deg3`: negative projective counts `0`, `2`, `0` over
`ZMod 3`, `GaloisField 2 2`, and `ZMod 5`. -/
theorem paper_thm_small_fields_deg3 : Statement_small_fields_deg3 :=
  Zpd.FzpdM2.FinalAssembly.paper_small_fields_deg3_of_char3 paper_prop_char3_all.{0}

#print axioms Zpd.FzpdM2.Final.paper_prop_char3_all
#print axioms Zpd.FzpdM2.Final.paper_thm_uniform_deg3
#print axioms Zpd.FzpdM2.Final.paper_thm_core_reduction
#print axioms Zpd.FzpdM2.Final.paper_cor_deg4_regular_zero_positive
#print axioms Zpd.FzpdM2.Final.paper_thm_small_fields_deg3

end Zpd.FzpdM2.Final
