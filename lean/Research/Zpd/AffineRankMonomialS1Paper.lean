import Research.Zpd.PaperAffineRankMonomial
import Research.Zpd.AffineRankMonomialS1Reduction

/-!
# Paper-facing `s = 1` wrapper and final assembly with `s = 1, 2` discharged

This module re-exports Item 14 (`prop:monomial-s1`) over `F₂` and records the
final conditional forms of Items 17 and 18 with `prop:monomial-s2` and
`prop:monomial-s1` already proved.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdAffineRank
namespace Monomial

/-- Item 14 (`prop:monomial-s1`) over `F₂`. -/
theorem paper_prop_s1 : PaperPropS1Statement :=
  paperPropS1Statement_proved

/-- The fibre form of Item 14 over `F₂`. -/
theorem paper_prop_s1_fibre : FibreStratumExclusion 1 :=
  fibreStratumExclusion1_proved

/-- Item 17 with `prop:monomial-s1` and `prop:monomial-s2` discharged: it
remains conditional only on `prop:monomial-s0`. -/
theorem paper_f2_upper_of_s0 (h0 : PaperPropS0Statement) :
    PaperF2UpperStatement :=
  paper_f2_upper_of_strata_unconditional h0 paper_prop_s1 paper_prop_s2

/-- The final conditional assembly with `prop:monomial-s1` and
`prop:monomial-s2` discharged. -/
theorem paper_monomial_main_final_of_s0
    (hcodim : ∀ (K : Type u) [Field K], PaperCodim2Statement K)
    (h0 : PaperPropS0Statement) :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K :=
  paper_monomial_main_final hcodim h0 paper_prop_s1 paper_prop_s2

end Monomial
end ZpdAffineRank
