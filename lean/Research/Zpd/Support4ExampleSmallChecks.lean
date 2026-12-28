import Research.Zpd.Support4ExampleCommonZero
import Research.Zpd.Support4ExampleCommonDiag
import Research.Zpd.Support4ExampleResidualChecks
import Research.Zpd.Support4ExampleCross

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Matrix Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.Bits4

namespace Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- The displayed support is exactly the semantic support. -/
lemma support4_alpha0123 : support0123 = SupportF3.support4 alpha0123 := by
  apply Finset.ext
  intro j
  rw [SupportF3.mem_support4]
  fin_cases j <;> exact of_decide_eq_true rfl

/-- The residual coefficient codes decode to the semantic coefficients. -/
lemma coeff_residual0123 (j : Fin 24) : (residual0123.coeff j : F3) = alpha0123 j := by
  fin_cases j <;> rfl

/-- The example has support size four. -/
lemma supportSize4_alpha0123 : supportSize4 alpha0123 = 4 := by
  rw [SupportF3.supportSize4_eq_card_support4, ← support4_alpha0123]
  exact of_decide_eq_true rfl

/-- Its coefficient sum is nonzero. -/
lemma sum4_alpha0123_ne : sum4 alpha0123 ≠ 0 := by
  exact of_decide_eq_true rfl


