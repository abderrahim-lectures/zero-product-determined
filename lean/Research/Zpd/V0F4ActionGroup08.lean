import Research.Zpd.V0F4ActionCheck08

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 96 through 107, indexed uniformly. -/
theorem v0f4ActionData_check_group08 (j : Fin 12) :
    v0f4ActionData ⟨96 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨96 + j.val, by omega⟩) := by
  have h096 := v0f4ActionData_check_096
  have h097 := v0f4ActionData_check_097
  have h098 := v0f4ActionData_check_098
  have h099 := v0f4ActionData_check_099
  have h100 := v0f4ActionData_check_100
  have h101 := v0f4ActionData_check_101
  have h102 := v0f4ActionData_check_102
  have h103 := v0f4ActionData_check_103
  have h104 := v0f4ActionData_check_104
  have h105 := v0f4ActionData_check_105
  have h106 := v0f4ActionData_check_106
  have h107 := v0f4ActionData_check_107
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group08
