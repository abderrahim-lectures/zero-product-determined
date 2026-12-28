import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 24 are correct. -/
theorem packedColumnCodeData_check_024 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 24 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 24)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 25 are correct. -/
theorem packedColumnCodeData_check_025 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 25 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 25)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 26 are correct. -/
theorem packedColumnCodeData_check_026 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 26 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 26)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 27 are correct. -/
theorem packedColumnCodeData_check_027 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 27 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 27)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 28 are correct. -/
theorem packedColumnCodeData_check_028 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 28 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 28)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 29 are correct. -/
theorem packedColumnCodeData_check_029 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 29 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 29)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 30 are correct. -/
theorem packedColumnCodeData_check_030 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 30 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 30)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 31 are correct. -/
theorem packedColumnCodeData_check_031 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 31 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 31)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 32 are correct. -/
theorem packedColumnCodeData_check_032 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 32 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 32)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 33 are correct. -/
theorem packedColumnCodeData_check_033 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 33 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 33)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 34 are correct. -/
theorem packedColumnCodeData_check_034 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 34 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 34)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 35 are correct. -/
theorem packedColumnCodeData_check_035 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 35 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 35)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_024
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_025
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_026
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_027
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_028
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_029
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_030
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_031
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_032
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_033
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_034
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_035
