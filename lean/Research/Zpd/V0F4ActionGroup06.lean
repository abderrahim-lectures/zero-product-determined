import Research.Zpd.V0F4ActionCheck06

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 72 through 83, indexed uniformly. -/
theorem v0f4ActionData_check_group06 (j : Fin 12) :
    v0f4ActionData ⟨72 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨72 + j.val, by omega⟩) := by
  have h072 := v0f4ActionData_check_072
  have h073 := v0f4ActionData_check_073
  have h074 := v0f4ActionData_check_074
  have h075 := v0f4ActionData_check_075
  have h076 := v0f4ActionData_check_076
  have h077 := v0f4ActionData_check_077
  have h078 := v0f4ActionData_check_078
  have h079 := v0f4ActionData_check_079
  have h080 := v0f4ActionData_check_080
  have h081 := v0f4ActionData_check_081
  have h082 := v0f4ActionData_check_082
  have h083 := v0f4ActionData_check_083
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group06
