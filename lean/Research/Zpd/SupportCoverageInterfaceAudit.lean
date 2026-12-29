import Research.Zpd.Support3CoverageGap
import Research.Zpd.Support4ExampleOrbit
import Research.Zpd.FzpdM2SourceStatementAudit

/-!
# Exact residual interfaces for the small-support statements

The recorded support-three family has 24 distinct points.  Thus the printed
negative count implies its surjectivity, not merely the converse.  Similarly,
the canonical non-`V₀` support-four transversal and its one certified positive
orbit give an exact residual interface for the full support-four statement.
These are audit equivalences; no open coverage or numerical census is assumed.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.CoverageInterfaceAudit

open Zpd.FzpdM2.SupportF3
open Zpd.FzpdM2.Sparse4

/-- The full support-three statement is equivalent to exhaustiveness of the
proved 24-point negative family. -/
theorem statement_support3_f3_iff_negativePoint_surjective :
    Statement_support3_f3 ↔ Function.Surjective negativePoint := by
  constructor
  · intro h
    classical
    letI : Fintype NegativeSupport3 := Fintype.ofFinite NegativeSupport3
    have hcard : Fintype.card (Fin 24) = Fintype.card NegativeSupport3 := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact h.2.symm
    exact ((Fintype.bijective_iff_injective_and_card negativePoint).mpr
      ⟨negativePoint_injective, hcard⟩).2
  · exact paper_support3_f3_of_coverage

/-- Restricting coverage to support two and three loses no generality: the
already proved support-one positivity supplies the complementary direction. -/
theorem statement_support3_f3_iff_supportTwoThreeCoverage :
    Statement_support3_f3 ↔ SupportTwoThreeNegativeCoverage := by
  constructor
  · intro h x _hs
    exact statement_support3_f3_iff_negativePoint_surjective.mp h x
  · exact paper_support3_f3_of_supportTwoThreeCoverage

/-- The printed support-four statement is equivalent to semantic positivity
of the complete canonical non-`V₀` transversal. -/
theorem statement_support4_f3_iff_positiveList_canonicalReps :
    Statement_support4_f3 ↔ PositiveList canonicalReps := by
  exact Zpd.FzpdM2.SourceStatementAudit.statement_support4_f3_iff_negative_memV0.trans
    memV0_implication_iff_positiveList_canonicalReps

/-- Removing the already certified `alpha0123` orbit leaves an exact, not just
sufficient, residual premise for the full support-four statement. -/
theorem statement_support4_f3_iff_remainingPositiveOutside0123 :
    Statement_support4_f3 ↔ RemainingPositiveOutside0123 := by
  constructor
  · intro h x _hx
    have hpos : PositiveList canonicalReps :=
      statement_support4_f3_iff_positiveList_canonicalReps.mp h
    exact hpos (canonicalRep x) (mem_canonicalReps x)
  · exact statement_support4_f3_of_remainingPositiveOutside0123

#print axioms Zpd.FzpdM2.CoverageInterfaceAudit.statement_support3_f3_iff_negativePoint_surjective
#print axioms Zpd.FzpdM2.CoverageInterfaceAudit.statement_support3_f3_iff_supportTwoThreeCoverage
#print axioms Zpd.FzpdM2.CoverageInterfaceAudit.statement_support4_f3_iff_positiveList_canonicalReps
#print axioms Zpd.FzpdM2.CoverageInterfaceAudit.statement_support4_f3_iff_remainingPositiveOutside0123

end Zpd.FzpdM2.CoverageInterfaceAudit
