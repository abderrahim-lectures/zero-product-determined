import Research.Zpd.V0F4ActionCheck07

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 84 through 95, indexed uniformly. -/
theorem v0f4ActionData_check_group07 (j : Fin 12) :
    v0f4ActionData ⟨84 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨84 + j.val, by omega⟩) := by
  have h084 := v0f4ActionData_check_084
  have h085 := v0f4ActionData_check_085
  have h086 := v0f4ActionData_check_086
  have h087 := v0f4ActionData_check_087
  have h088 := v0f4ActionData_check_088
  have h089 := v0f4ActionData_check_089
  have h090 := v0f4ActionData_check_090
  have h091 := v0f4ActionData_check_091
  have h092 := v0f4ActionData_check_092
  have h093 := v0f4ActionData_check_093
  have h094 := v0f4ActionData_check_094
  have h095 := v0f4ActionData_check_095
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group07
