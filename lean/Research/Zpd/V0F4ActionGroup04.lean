import Research.Zpd.V0F4ActionCheck04

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

namespace Zpd.FZPDM2.V0F4

/-- Semantic matrix checks 48 through 59, indexed uniformly. -/
theorem v0f4ActionData_check_group04 (j : Fin 12) :
    v0f4ActionData ⟨48 + j.val, by omega⟩ =
      coordActionMatrix (hOf144 ⟨48 + j.val, by omega⟩) := by
  have h048 := v0f4ActionData_check_048
  have h049 := v0f4ActionData_check_049
  have h050 := v0f4ActionData_check_050
  have h051 := v0f4ActionData_check_051
  have h052 := v0f4ActionData_check_052
  have h053 := v0f4ActionData_check_053
  have h054 := v0f4ActionData_check_054
  have h055 := v0f4ActionData_check_055
  have h056 := v0f4ActionData_check_056
  have h057 := v0f4ActionData_check_057
  have h058 := v0f4ActionData_check_058
  have h059 := v0f4ActionData_check_059
  fin_cases j <;> assumption

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_group04
