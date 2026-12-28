import Research.Zpd.V0F4ActionCheck05

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 60 through 71, indexed uniformly. -/
theorem v0f4ActionData_check_group05 (j : Fin 12) :
    v0f4ActionData ⟨60 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨60 + j.val, by omega⟩) := by
  have h060 := v0f4ActionData_check_060
  have h061 := v0f4ActionData_check_061
  have h062 := v0f4ActionData_check_062
  have h063 := v0f4ActionData_check_063
  have h064 := v0f4ActionData_check_064
  have h065 := v0f4ActionData_check_065
  have h066 := v0f4ActionData_check_066
  have h067 := v0f4ActionData_check_067
  have h068 := v0f4ActionData_check_068
  have h069 := v0f4ActionData_check_069
  have h070 := v0f4ActionData_check_070
  have h071 := v0f4ActionData_check_071
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group05
