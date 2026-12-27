import Research.Zpd.UniformDeg3Assembly
import Research.Zpd.FzpdM2F2CensusMainM10
import Research.Zpd.FzpdM2PositiveOdd
import Research.Zpd.FzpdM2Char2AllFinal
import Research.Zpd.TraceZeroChar2SliceFinal
import Research.Zpd.FzpdM2SliceChain
import Research.Zpd.FzpdM2RegularZeroPresentation
import Research.Zpd.FzpdM2SmallFieldsReduction

/-!
# Final degree-three and core assemblies from the characteristic-three input

Every input except `Statement_char3_all` is already proved canonically:
`thm:f2-deg3` (corrected), `prop:trace-zero-char2`, `cor:positive-odd` and
`prop:char2-all`.  This module records the resulting conditional assemblies
for `thm:uniform-deg3`, `thm:core-reduction`, `cor:deg4-regular-zero-positive`
and `thm:small-fields-deg3`.
-/

open Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.FinalAssembly

universe u

/-- `thm:uniform-deg3` (corrected form) from `prop:char3-all`. -/
theorem paper_uniform_deg3_of_char3 (hchar3 : Statement_char3_all.{u}) :
    Statement_uniform_deg3_fixed.{u} := by
  -- Discharge the four already proved component classifications.
  exact UniformAssembly.paper_uniform_deg3_of_components
    Zpd.FZPDM2.F2CensusM10.paper_f2_deg3_fixed
    Zpd.FzpdM2.TraceZeroChar2.paper_prop_trace_zero_char2
    Zpd.FzpdM2.PositiveOdd.paper_cor_positive_odd
    hchar3
    Zpd.FzpdM2.Char2All.paper_prop_char2_all

#print axioms Zpd.FzpdM2.FinalAssembly.paper_uniform_deg3_of_char3

/-- `thm:core-reduction` from `prop:char3-all`. -/
theorem paper_core_reduction_of_char3 (hchar3 : Statement_char3_all.{u}) :
    Statement_core_reduction.{u} := by
  -- Compose the uniform classification with the proved slice chain.
  exact Zpd.FzpdM2.paper_thm_core_reduction_of_uniform
    (paper_uniform_deg3_of_char3 hchar3)

#print axioms Zpd.FzpdM2.FinalAssembly.paper_core_reduction_of_char3

/-- `cor:deg4-regular-zero-positive` from `prop:char3-all`. -/
theorem paper_deg4_regular_zero_positive_of_char3
    (hchar3 : Statement_char3_all.{u}) :
    Statement_deg4_regular_zero_positive.{u} := by
  -- Combine the proved regular-zero theorem with the core reduction.
  exact Zpd.FzpdM2.RegularZero.regular_zero_positive_of_main_and_core
    Zpd.FzpdM2.RegularZero.paper_deg4_regular_zero
    (paper_core_reduction_of_char3 hchar3)

#print axioms Zpd.FzpdM2.FinalAssembly.paper_deg4_regular_zero_positive_of_char3

/-- `thm:small-fields-deg3` from `prop:char3-all` (over the concrete fields). -/
theorem paper_small_fields_deg3_of_char3 (hchar3 : Statement_char3_all.{0}) :
    Statement_small_fields_deg3 := by
  -- The trace-zero char-2 proposition is now unconditional.
  exact Zpd.FzpdM2.SmallFieldsDeg3.statement_small_fields_deg3_of_components
    Zpd.FzpdM2.TraceZeroChar2.paper_prop_trace_zero_char2.{0} hchar3

#print axioms Zpd.FzpdM2.FinalAssembly.paper_small_fields_deg3_of_char3

end Zpd.FzpdM2.FinalAssembly
