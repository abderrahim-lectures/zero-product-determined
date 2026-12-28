import Research.Zpd.V0F4ActionCheck01

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 12 through 23, indexed uniformly. -/
theorem v0f4ActionData_check_group01 (j : Fin 12) :
    v0f4ActionData ⟨12 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨12 + j.val, by omega⟩) := by
  have h012 := v0f4ActionData_check_012
  have h013 := v0f4ActionData_check_013
  have h014 := v0f4ActionData_check_014
  have h015 := v0f4ActionData_check_015
  have h016 := v0f4ActionData_check_016
  have h017 := v0f4ActionData_check_017
  have h018 := v0f4ActionData_check_018
  have h019 := v0f4ActionData_check_019
  have h020 := v0f4ActionData_check_020
  have h021 := v0f4ActionData_check_021
  have h022 := v0f4ActionData_check_022
  have h023 := v0f4ActionData_check_023
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group01
