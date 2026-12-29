import Research.Zpd.V0F3Neg073
import Research.Zpd.V0F3Neg068Count
import Research.Zpd.V0F3NegativeOrbit
import Research.Zpd.FzpdM2V0F3Enum
import Research.Zpd.FzpdM2ExactCountCertificates

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3
open Zpd.FzpdM2.ExactCountCertificate

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

local notation "F3" => ZMod 3

/-- Representative 73 as a scalar-blind coefficient vector. -/
def v073 : V0Space F3 := ⟨α, alpha_memV0⟩

/-- Its corrected scalar-blind orbit is negative. -/
def negativeOrbit : {x : Quotient (g4OrbitSetoidV0Paper F3) //
    ∃ β : V0Space F3, Quotient.mk (g4OrbitSetoidV0Paper F3) β = x ∧
      ¬ IsFZPD4 (β : P4c F3)} :=
  ⟨Quotient.mk (g4OrbitSetoidV0Paper F3) v073, ⟨v073, rfl, rep73_negative⟩⟩

/-- A small non-line proof computed directly from the normalized vector. -/
lemma v073_nonline : (v073 : P4c F3) ∉ Submodule.span F3 {s4Coeff F3} :=
  OrbitCert.nonline_of_norm4_ne_zero (of_decide_eq_true rfl)

/-- A small non-line proof for canonical representative 68. -/
lemma v068_nonline :
    (Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 : P4c F3) ∉
      Submodule.span F3 {s4Coeff F3} :=
  OrbitCert.nonline_of_norm4_ne_zero (of_decide_eq_true rfl)

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
