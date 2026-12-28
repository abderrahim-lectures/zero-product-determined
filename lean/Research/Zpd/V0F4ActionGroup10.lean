import Research.Zpd.V0F4ActionCheck10

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 120 through 131, indexed uniformly. -/
theorem v0f4ActionData_check_group10 (j : Fin 12) :
    v0f4ActionData ⟨120 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨120 + j.val, by omega⟩) := by
  have h120 := v0f4ActionData_check_120
  have h121 := v0f4ActionData_check_121
  have h122 := v0f4ActionData_check_122
  have h123 := v0f4ActionData_check_123
  have h124 := v0f4ActionData_check_124
  have h125 := v0f4ActionData_check_125
  have h126 := v0f4ActionData_check_126
  have h127 := v0f4ActionData_check_127
  have h128 := v0f4ActionData_check_128
  have h129 := v0f4ActionData_check_129
  have h130 := v0f4ActionData_check_130
  have h131 := v0f4ActionData_check_131
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group10
