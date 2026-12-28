import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 36 are correct. -/
theorem packedColumnCodeData_check_036 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 36 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 36)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 37 are correct. -/
theorem packedColumnCodeData_check_037 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 37 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 37)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 38 are correct. -/
theorem packedColumnCodeData_check_038 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 38 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 38)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 39 are correct. -/
theorem packedColumnCodeData_check_039 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 39 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 39)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 40 are correct. -/
theorem packedColumnCodeData_check_040 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 40 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 40)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 41 are correct. -/
theorem packedColumnCodeData_check_041 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 41 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 41)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 42 are correct. -/
theorem packedColumnCodeData_check_042 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 42 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 42)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 43 are correct. -/
theorem packedColumnCodeData_check_043 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 43 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 43)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 44 are correct. -/
theorem packedColumnCodeData_check_044 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 44 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 44)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 45 are correct. -/
theorem packedColumnCodeData_check_045 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 45 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 45)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 46 are correct. -/
theorem packedColumnCodeData_check_046 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 46 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 46)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 47 are correct. -/
theorem packedColumnCodeData_check_047 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 47 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 47)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_036
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_037
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_038
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_039
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_040
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_041
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_042
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_043
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_044
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_045
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_046
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_047
