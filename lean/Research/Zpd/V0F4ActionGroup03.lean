import Research.Zpd.V0F4ActionCheck03

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 36 through 47, indexed uniformly. -/
theorem v0f4ActionData_check_group03 (j : Fin 12) :
    v0f4ActionData ⟨36 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨36 + j.val, by omega⟩) := by
  have h036 := v0f4ActionData_check_036
  have h037 := v0f4ActionData_check_037
  have h038 := v0f4ActionData_check_038
  have h039 := v0f4ActionData_check_039
  have h040 := v0f4ActionData_check_040
  have h041 := v0f4ActionData_check_041
  have h042 := v0f4ActionData_check_042
  have h043 := v0f4ActionData_check_043
  have h044 := v0f4ActionData_check_044
  have h045 := v0f4ActionData_check_045
  have h046 := v0f4ActionData_check_046
  have h047 := v0f4ActionData_check_047
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group03
