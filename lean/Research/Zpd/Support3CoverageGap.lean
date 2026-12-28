import Research.Zpd.Support3WordCert
import Research.Zpd.Support3NegativeOrbit

/-!
# The remaining support-three coverage gap

Positivity of support one removes that stratum from the possible negative
points.  Thus surjectivity of the known 24-point negative family is reduced to
coverage of negative points whose chosen representative has support two or
three.  This is a reduction only; neither that coverage nor the full numbered
theorem is asserted here.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.SupportF3

/-- Coverage is needed only for negative points of support two or three. -/
def SupportTwoThreeNegativeCoverage : Prop :=
  ∀ x : NegativeSupport3,
    2 ≤ supportSize4 (Classical.choose x.property) →
    ∃ i, negativePoint i = x

/-- The stated support-two/support-three coverage implies full negative-point coverage. -/
theorem negativePoint_surjective_of_supportTwoThreeCoverage
    (hcover : SupportTwoThreeNegativeCoverage) :
    Function.Surjective negativePoint := by
  intro x
  let α := Classical.choose x.property
  have hspec := Classical.choose_spec x.property
  by_cases hs2 : 2 ≤ supportSize4 α
  · exact hcover x hs2
  · have hs01 : supportSize4 α = 0 ∨ supportSize4 α = 1 := by omega
    rcases hs01 with hs0 | hs1
    · have hz : α = 0 := (supportSize4_eq_zero_iff α).mp hs0
      exact (hspec.1 hz).elim
    · have hpos : IsFZPD4 α := isFZPD4_of_supportSize4_eq_one α hs1
      exact (hspec.2.2.2 hpos).elim

/-- The full paper statement still requires exactly the displayed coverage input. -/
theorem paper_support3_f3_of_supportTwoThreeCoverage
    (hcover : SupportTwoThreeNegativeCoverage) : Statement_support3_f3 := by
  exact paper_support3_f3_of_coverage
    (negativePoint_surjective_of_supportTwoThreeCoverage hcover)

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.SupportTwoThreeNegativeCoverage
#print axioms Zpd.FzpdM2.SupportF3.negativePoint_surjective_of_supportTwoThreeCoverage
#print axioms Zpd.FzpdM2.SupportF3.paper_support3_f3_of_supportTwoThreeCoverage
