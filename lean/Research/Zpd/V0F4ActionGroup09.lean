import Research.Zpd.V0F4ActionCheck09

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 108 through 119, indexed uniformly. -/
theorem v0f4ActionData_check_group09 (j : Fin 12) :
    v0f4ActionData ⟨108 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨108 + j.val, by omega⟩) := by
  have h108 := v0f4ActionData_check_108
  have h109 := v0f4ActionData_check_109
  have h110 := v0f4ActionData_check_110
  have h111 := v0f4ActionData_check_111
  have h112 := v0f4ActionData_check_112
  have h113 := v0f4ActionData_check_113
  have h114 := v0f4ActionData_check_114
  have h115 := v0f4ActionData_check_115
  have h116 := v0f4ActionData_check_116
  have h117 := v0f4ActionData_check_117
  have h118 := v0f4ActionData_check_118
  have h119 := v0f4ActionData_check_119
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group09
