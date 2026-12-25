import Research.Zpd.FzpdM2SliceAgreement
import Research.Zpd.FzpdM2SlicePositivity
import Research.Zpd.FzpdM2CoreReduction
import Research.Zpd.FzpdM2Deg3Sum

/-!
# The degree-three-to-core reduction chain

This module packages the paper's reduction of the quartic core problem to the
degree-three classification.  Each implication is a theorem already proved in
its own module; here they are composed:

* `thm:uniform-deg3` (corrected `G_3` action) implies `lem:deg3-negative-sum`;
* `lem:deg3-negative-sum` implies `lem:slice-positivity`;
* `lem:slice-positivity` implies `lem:slice-agreement`;
* `lem:slice-agreement` implies `thm:core-reduction`.

The unconditional degree-three classification is the remaining input; this
module records the exact reduction and avoids re-proving any part of it.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

/-- `lem:slice-agreement` from `lem:slice-positivity`. -/
theorem paper_lem_slice_agreement_of_slice_positivity.{u}
    (hpos : Statement_slice_positivity.{u}) :
    Statement_slice_agreement.{u} := by
  intro F _ α hS φ hφ
  exact Zpd.FZPDM2.SliceAgreement.slice_agreement_of_positivity
    (fun β hβ i => (hpos F β hβ i).1) α hS φ hφ

/-- `lem:slice-positivity` from the corrected uniform degree-three
classification `Statement_uniform_deg3_fixed`. -/
theorem paper_lem_slice_positivity_of_uniform.{u}
    (huni : Statement_uniform_deg3_fixed.{u}) :
    Statement_slice_positivity.{u} :=
  paper_lem_slice_positivity_of_negative_sum
    (paper_lem_deg3_negative_sum_of_uniform huni)

/-- `thm:core-reduction` from the corrected uniform degree-three
classification `Statement_uniform_deg3_fixed`. -/
theorem paper_thm_core_reduction_of_uniform.{u}
    (huni : Statement_uniform_deg3_fixed.{u}) :
    Statement_core_reduction.{u} :=
  paper_thm_core_reduction
    (paper_lem_slice_agreement_of_slice_positivity
      (paper_lem_slice_positivity_of_uniform huni))

end Zpd.FzpdM2
