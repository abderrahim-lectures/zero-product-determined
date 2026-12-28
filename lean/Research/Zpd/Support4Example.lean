import Research.Zpd.Support4ExampleSmallChecks
import Research.Zpd.Support4ExampleTri0
import Research.Zpd.Support4ExampleTri1
import Research.Zpd.Support4ExampleTri2
import Research.Zpd.Support4ExampleTri3
import Research.Zpd.Support4ExampleTri4
import Research.Zpd.Support4ExampleTri5
import Research.Zpd.Support4ExampleTri6
import Research.Zpd.Support4ExampleTri7

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

/-- All eight independently checked blocks cover the triangular system. -/
lemma commonTriCheckFast_0123 : triCheckFast common0123 = true := by
  apply triCheckFast_of_triBlocks
  intro b
  fin_cases b
  · exact commonTriBlock_0
  · exact commonTriBlock_1
  · exact commonTriBlock_2
  · exact commonTriBlock_3
  · exact commonTriBlock_4
  · exact commonTriBlock_5
  · exact commonTriBlock_6
  · exact commonTriBlock_7

/-- The fast triangular check implies the original certificate field. -/
lemma commonTriCheck_0123 : common0123.triCheck = true := by
  exact triCheck_of_fast commonTriCheckFast_0123

/-- The 240+12 block certificate checks by kernel reduction. -/
theorem split252_alpha0123 : SupportSplit252CertifiedPositive alpha0123 := by
  refine ⟨240, 12, support0123, common0123, residual0123, support4_alpha0123,
    coeff_residual0123, commonZeroCheck_0123, commonDiagCheck_0123,
    commonTriCheck_0123, residualZeroCheck_0123, residualDiagCheck_0123,
    residualTriCheck_0123, crossCheck_0123, ?_⟩
  exact of_decide_eq_true rfl

/-- Semantic positivity of the concrete support-four form. -/
theorem isFZPD4_alpha0123 : IsFZPD4 alpha0123 := by
  exact isFZPD4_of_sum4_ne_of_supportSplit252CertifiedPositive
    sum4_alpha0123_ne split252_alpha0123

#print axioms Zpd.FzpdM2.Sparse4.commonTriCheckFast_0123
#print axioms Zpd.FzpdM2.Sparse4.commonTriCheck_0123
#print axioms Zpd.FzpdM2.Sparse4.split252_alpha0123
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_alpha0123

end Zpd.FzpdM2.Sparse4
