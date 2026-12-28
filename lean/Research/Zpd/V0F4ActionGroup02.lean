import Research.Zpd.V0F4ActionCheck02

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 24 through 35, indexed uniformly. -/
theorem v0f4ActionData_check_group02 (j : Fin 12) :
    v0f4ActionData ⟨24 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨24 + j.val, by omega⟩) := by
  have h024 := v0f4ActionData_check_024
  have h025 := v0f4ActionData_check_025
  have h026 := v0f4ActionData_check_026
  have h027 := v0f4ActionData_check_027
  have h028 := v0f4ActionData_check_028
  have h029 := v0f4ActionData_check_029
  have h030 := v0f4ActionData_check_030
  have h031 := v0f4ActionData_check_031
  have h032 := v0f4ActionData_check_032
  have h033 := v0f4ActionData_check_033
  have h034 := v0f4ActionData_check_034
  have h035 := v0f4ActionData_check_035
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group02
