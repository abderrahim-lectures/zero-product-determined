import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 132 are correct. -/
theorem packedColumnCodeData_check_132 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 132 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 132)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 133 are correct. -/
theorem packedColumnCodeData_check_133 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 133 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 133)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 134 are correct. -/
theorem packedColumnCodeData_check_134 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 134 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 134)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 135 are correct. -/
theorem packedColumnCodeData_check_135 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 135 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 135)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 136 are correct. -/
theorem packedColumnCodeData_check_136 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 136 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 136)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 137 are correct. -/
theorem packedColumnCodeData_check_137 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 137 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 137)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 138 are correct. -/
theorem packedColumnCodeData_check_138 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 138 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 138)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 139 are correct. -/
theorem packedColumnCodeData_check_139 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 139 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 139)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 140 are correct. -/
theorem packedColumnCodeData_check_140 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 140 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 140)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 141 are correct. -/
theorem packedColumnCodeData_check_141 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 141 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 141)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 142 are correct. -/
theorem packedColumnCodeData_check_142 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 142 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 142)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 143 are correct. -/
theorem packedColumnCodeData_check_143 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 143 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 143)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_132
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_133
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_134
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_135
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_136
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_137
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_138
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_139
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_140
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_141
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_142
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_143
