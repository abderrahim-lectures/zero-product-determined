import Research.Zpd.V0F4ActionCheck11

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 132 through 143, indexed uniformly. -/
theorem v0f4ActionData_check_group11 (j : Fin 12) :
    v0f4ActionData ⟨132 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨132 + j.val, by omega⟩) := by
  have h132 := v0f4ActionData_check_132
  have h133 := v0f4ActionData_check_133
  have h134 := v0f4ActionData_check_134
  have h135 := v0f4ActionData_check_135
  have h136 := v0f4ActionData_check_136
  have h137 := v0f4ActionData_check_137
  have h138 := v0f4ActionData_check_138
  have h139 := v0f4ActionData_check_139
  have h140 := v0f4ActionData_check_140
  have h141 := v0f4ActionData_check_141
  have h142 := v0f4ActionData_check_142
  have h143 := v0f4ActionData_check_143
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group11
