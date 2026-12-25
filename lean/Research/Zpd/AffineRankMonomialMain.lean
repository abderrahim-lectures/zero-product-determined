import Research.Zpd.PaperAffineRankMonomial
import Research.Zpd.AffineRankMonomialS1Paper
import Research.Zpd.AffineRankMonomialS0Final
import Research.Zpd.AffineRankMonomialGeneralField

/-!
# Complete paper-facing results for `papers/zpd-affine-rank-monomial.tex`

All three characteristic-two strata `s = 0, 1, 2` over `F₂` are proved, the
upper bound `41` holds over every characteristic-two field, and the main
theorems `m_{F₂}(A) = 40` and `m_K(A) = 41` for every other characteristic-two
field are assembled here.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

theorem paper_prop_s0 : PaperPropS0Statement := paper_prop_s0_proved

theorem paper_prop_s0_fibre : FibreStratumExclusion 0 :=
  paper_prop_s0_fibre_proved

theorem paper_f2_upper_proved : PaperF2UpperStatement :=
  paper_f2_upper_of_strata_unconditional paper_prop_s0 paper_prop_s1 paper_prop_s2

theorem paper_upper41_char2_proved (K : Type*) [Field K] [CharP K 2] :
    PaperUpper41Statement K :=
  paper_upper41_char2 K

theorem paper_codim2_char2_proved (K : Type*) [Field K] [CharP K 2] :
    PaperCodim2Statement K :=
  paper_codim2_char2 K

theorem mMonomial_F2_eq_40_proved : mMonomial F2 = 40 :=
  le_antisymm paper_f2_upper_proved (lem_lower_40_flat F2)

theorem paper_monomial_main_proved :
    mMonomial F2 = 40 ∧
      ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainAt K :=
  paper_monomial_main_of_bounds paper_f2_upper_proved
    (fun K _ _ => paper_upper41_char2 K)

theorem paper_monomial_main_iso_proved :
    ∀ (K : Type u) [Field K] [CharP K 2], PaperMonomialMainIsoAt K :=
  paper_monomial_main_iso_of_bounds paper_f2_upper_proved
    (fun K _ _ => paper_upper41_char2 K)

end Monomial
end ZpdAffineRank
