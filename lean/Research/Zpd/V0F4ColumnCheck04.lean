import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 48 are correct. -/
theorem packedColumnCodeData_check_048 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 48 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 48)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 49 are correct. -/
theorem packedColumnCodeData_check_049 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 49 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 49)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 50 are correct. -/
theorem packedColumnCodeData_check_050 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 50 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 50)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 51 are correct. -/
theorem packedColumnCodeData_check_051 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 51 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 51)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 52 are correct. -/
theorem packedColumnCodeData_check_052 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 52 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 52)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 53 are correct. -/
theorem packedColumnCodeData_check_053 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 53 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 53)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 54 are correct. -/
theorem packedColumnCodeData_check_054 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 54 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 54)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 55 are correct. -/
theorem packedColumnCodeData_check_055 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 55 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 55)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 56 are correct. -/
theorem packedColumnCodeData_check_056 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 56 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 56)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 57 are correct. -/
theorem packedColumnCodeData_check_057 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 57 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 57)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 58 are correct. -/
theorem packedColumnCodeData_check_058 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 58 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 58)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 59 are correct. -/
theorem packedColumnCodeData_check_059 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 59 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 59)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_048
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_049
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_050
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_051
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_052
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_053
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_054
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_055
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_056
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_057
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_058
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_059
