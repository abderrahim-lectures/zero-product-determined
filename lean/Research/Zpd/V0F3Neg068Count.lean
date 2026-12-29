import Research.Zpd.V0F3Neg068
import Research.Zpd.FzpdM2ExactCountCertificates

open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExactCountCertificate

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068

local notation "F3" => ZMod 3

/-- Representative 68 as a scalar-blind coefficient vector. -/
def v068 : V0Space F3 := ⟨α, alpha_memV0⟩

/-- Its corrected scalar-blind orbit is negative. -/
def negativeOrbit : {x : Quotient (g4OrbitSetoidV0Paper F3) //
    ∃ α : V0Space F3, Quotient.mk (g4OrbitSetoidV0Paper F3) α = x ∧
      ¬ IsFZPD4 (α : P4c F3)} :=
  ⟨Quotient.mk (g4OrbitSetoidV0Paper F3) v068,
    ⟨v068, rfl, rep68_negative⟩⟩

/-- At least one corrected scalar-blind orbit over `ZMod 3` is negative. -/
theorem one_le_v0NegOrbitCountPaper : 1 ≤ v0NegOrbitCountPaper F3 := by
  have h := length_le_v0NegOrbitCountPaper_of_nodup [negativeOrbit]
    (List.nodup_singleton negativeOrbit)
  simpa only [List.length_singleton] using h

#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.one_le_v0NegOrbitCountPaper

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068
