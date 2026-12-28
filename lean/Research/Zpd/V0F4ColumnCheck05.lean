import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 60 are correct. -/
theorem packedColumnCodeData_check_060 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 60 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 60)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 61 are correct. -/
theorem packedColumnCodeData_check_061 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 61 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 61)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 62 are correct. -/
theorem packedColumnCodeData_check_062 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 62 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 62)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 63 are correct. -/
theorem packedColumnCodeData_check_063 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 63 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 63)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 64 are correct. -/
theorem packedColumnCodeData_check_064 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 64 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 64)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 65 are correct. -/
theorem packedColumnCodeData_check_065 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 65 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 65)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 66 are correct. -/
theorem packedColumnCodeData_check_066 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 66 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 66)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 67 are correct. -/
theorem packedColumnCodeData_check_067 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 67 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 67)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 68 are correct. -/
theorem packedColumnCodeData_check_068 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 68 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 68)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 69 are correct. -/
theorem packedColumnCodeData_check_069 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 69 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 69)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 70 are correct. -/
theorem packedColumnCodeData_check_070 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 70 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 70)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 71 are correct. -/
theorem packedColumnCodeData_check_071 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 71 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 71)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_060
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_061
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_062
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_063
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_064
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_065
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_066
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_067
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_068
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_069
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_070
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_071
