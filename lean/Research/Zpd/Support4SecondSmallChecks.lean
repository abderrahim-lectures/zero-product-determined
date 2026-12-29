import Research.Zpd.Support4SecondData
import Research.Zpd.FzpdM2Sum4Audit

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- The displayed support is exactly the semantic support. -/
lemma support4_alpha071623 : support071623 = SupportF3.support4 alpha071623 := by
  apply Finset.ext
  intro j
  rw [SupportF3.mem_support4]
  fin_cases j <;> exact of_decide_eq_true rfl

/-- The residual coefficient codes decode to the semantic coefficients. -/
lemma coeff_residual071623 (j : Fin 24) :
    (residual071623.coeff j : F3) = alpha071623 j := by
  fin_cases j <;> rfl

/-- The second example has support size four. -/
lemma supportSize4_alpha071623 : supportSize4 alpha071623 = 4 := by
  rw [SupportF3.supportSize4_eq_card_support4, ← support4_alpha071623]
  exact of_decide_eq_true rfl

/-- Its coefficient sum is nonzero. -/
lemma sum4_alpha071623_ne : sum4 alpha071623 ≠ 0 := by
  exact of_decide_eq_true rfl

/-- Nonvanishing of the coefficient sum excludes scalar-blindness. -/
theorem not_memV0_alpha071623 : ¬ MemV0 F3 alpha071623 := by
  intro hV
  have hz := Sum4Audit.sum4_eq_zero_of_memV0 alpha071623 hV
  exact sum4_alpha071623_ne hz

end Zpd.FzpdM2.Sparse4
