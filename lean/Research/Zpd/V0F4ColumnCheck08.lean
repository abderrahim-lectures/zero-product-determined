import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 96 are correct. -/
theorem packedColumnCodeData_check_096 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 96 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 96)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 97 are correct. -/
theorem packedColumnCodeData_check_097 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 97 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 97)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 98 are correct. -/
theorem packedColumnCodeData_check_098 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 98 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 98)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 99 are correct. -/
theorem packedColumnCodeData_check_099 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 99 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 99)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 100 are correct. -/
theorem packedColumnCodeData_check_100 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 100 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 100)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 101 are correct. -/
theorem packedColumnCodeData_check_101 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 101 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 101)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 102 are correct. -/
theorem packedColumnCodeData_check_102 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 102 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 102)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 103 are correct. -/
theorem packedColumnCodeData_check_103 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 103 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 103)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 104 are correct. -/
theorem packedColumnCodeData_check_104 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 104 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 104)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 105 are correct. -/
theorem packedColumnCodeData_check_105 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 105 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 105)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 106 are correct. -/
theorem packedColumnCodeData_check_106 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 106 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 106)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 107 are correct. -/
theorem packedColumnCodeData_check_107 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 107 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 107)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_096
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_097
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_098
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_099
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_100
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_101
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_102
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_103
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_104
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_105
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_106
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_107
