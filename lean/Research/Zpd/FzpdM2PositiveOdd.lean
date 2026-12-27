import Research.Zpd.FzpdM2Deg3
import Research.Zpd.FzpdM2TraceZeroOdd
import Research.Zpd.FzpdM2TheoremBFinal

/-!
# Positive degree-three forms outside characteristics two and three

This module assembles the three already verified ingredients of
`cor:positive-odd`: the image-rank dichotomy, positivity on the trace-zero
plane outside characteristic two, and the trace-pair consequence of Theorem B.
-/

namespace Zpd.FzpdM2.PositiveOdd

open Zpd.FzpdM2

universe u

variable {F : Type*} [Field F]

/-- Vanishing of the two cyclic coefficient sums gives the trace-zero
parametrization used by `Statement_trace_zero_odd`. -/
lemma memT_of_cyclic_sums_eq_zero {α : P3c F}
    (h : Cplus α = 0 ∧ Cminus α = 0) : MemT α := by
  refine ⟨α 0, α 1, α 2, α 3, ?_⟩
  exact Zpd.FZPDM2.PaperDeg3.eq_traceZeroAlpha_of_Cplus_Cminus_eq_zero α h.1 h.2

/-- Every nonzero degree-three form is `f`-ZPD over a field whose
characteristic is neither two nor three. -/
theorem paper_cor_positive_odd : Statement_positive_odd.{u} := by
  intro F _ hchar2 hchar3 α hα
  by_cases hT : Cplus α = 0 ∧ Cminus α = 0
  · -- Rank three: the form lies in the trace-zero plane.
    exact Zpd.FZPDM2.TraceZeroOdd.paper_prop_trace_zero_odd F hchar2 α
      (memT_of_cyclic_sums_eq_zero hT) hα
  · -- Rank four: Theorem B reduces positivity to a zero with nonzero trace
    -- pair, and the verified zero-trace-pair theorem supplies that zero.
    have hrank : rf3 α = 4 :=
      (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F α hα).2 hT
    exact (Zpd.FzpdM2.TheoremB.paper_theoremB_consequence F hchar2 hchar3 α hα
      hrank).2 (Zpd.FzpdM2.TheoremB.exists_good_zero hchar2 hα)

end Zpd.FzpdM2.PositiveOdd

#print axioms Zpd.FzpdM2.PositiveOdd.memT_of_cyclic_sums_eq_zero
#print axioms Zpd.FzpdM2.PositiveOdd.paper_cor_positive_odd
