import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 72 are correct. -/
theorem packedColumnCodeData_check_072 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 72 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 72)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 73 are correct. -/
theorem packedColumnCodeData_check_073 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 73 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 73)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 74 are correct. -/
theorem packedColumnCodeData_check_074 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 74 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 74)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 75 are correct. -/
theorem packedColumnCodeData_check_075 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 75 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 75)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 76 are correct. -/
theorem packedColumnCodeData_check_076 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 76 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 76)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 77 are correct. -/
theorem packedColumnCodeData_check_077 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 77 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 77)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 78 are correct. -/
theorem packedColumnCodeData_check_078 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 78 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 78)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 79 are correct. -/
theorem packedColumnCodeData_check_079 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 79 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 79)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 80 are correct. -/
theorem packedColumnCodeData_check_080 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 80 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 80)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 81 are correct. -/
theorem packedColumnCodeData_check_081 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 81 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 81)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 82 are correct. -/
theorem packedColumnCodeData_check_082 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 82 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 82)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 83 are correct. -/
theorem packedColumnCodeData_check_083 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 83 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 83)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_072
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_073
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_074
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_075
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_076
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_077
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_078
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_079
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_080
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_081
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_082
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_083
