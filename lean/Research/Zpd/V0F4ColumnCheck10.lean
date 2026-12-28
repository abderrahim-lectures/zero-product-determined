import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 120 are correct. -/
theorem packedColumnCodeData_check_120 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 120 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 120)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 121 are correct. -/
theorem packedColumnCodeData_check_121 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 121 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 121)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 122 are correct. -/
theorem packedColumnCodeData_check_122 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 122 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 122)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 123 are correct. -/
theorem packedColumnCodeData_check_123 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 123 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 123)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 124 are correct. -/
theorem packedColumnCodeData_check_124 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 124 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 124)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 125 are correct. -/
theorem packedColumnCodeData_check_125 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 125 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 125)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 126 are correct. -/
theorem packedColumnCodeData_check_126 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 126 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 126)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 127 are correct. -/
theorem packedColumnCodeData_check_127 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 127 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 127)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 128 are correct. -/
theorem packedColumnCodeData_check_128 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 128 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 128)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 129 are correct. -/
theorem packedColumnCodeData_check_129 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 129 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 129)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 130 are correct. -/
theorem packedColumnCodeData_check_130 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 130 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 130)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 131 are correct. -/
theorem packedColumnCodeData_check_131 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 131 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 131)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_120
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_121
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_122
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_123
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_124
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_125
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_126
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_127
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_128
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_129
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_130
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_131
