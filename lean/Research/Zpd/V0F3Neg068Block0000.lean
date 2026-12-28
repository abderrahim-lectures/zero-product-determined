import Research.Zpd.V0F3Neg068Data

/-! One 14-case block of the sparse negativity certificate for canonical representative 68: the row-factor check for block (0, 0) passes by kernel computation. -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.V0Dim
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068

lemma factor_check_0_0 : ∀ (k : Fin 14),
    factorTensor81Bool ac tensor ts (factor 0 0 k) (wnorm 0) (wnorm 0) (wnorm k) = true :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068
