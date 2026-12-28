import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 84 are correct. -/
theorem packedColumnCodeData_check_084 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 84 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 84)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 85 are correct. -/
theorem packedColumnCodeData_check_085 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 85 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 85)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 86 are correct. -/
theorem packedColumnCodeData_check_086 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 86 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 86)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 87 are correct. -/
theorem packedColumnCodeData_check_087 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 87 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 87)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 88 are correct. -/
theorem packedColumnCodeData_check_088 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 88 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 88)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 89 are correct. -/
theorem packedColumnCodeData_check_089 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 89 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 89)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 90 are correct. -/
theorem packedColumnCodeData_check_090 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 90 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 90)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 91 are correct. -/
theorem packedColumnCodeData_check_091 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 91 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 91)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 92 are correct. -/
theorem packedColumnCodeData_check_092 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 92 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 92)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 93 are correct. -/
theorem packedColumnCodeData_check_093 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 93 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 93)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 94 are correct. -/
theorem packedColumnCodeData_check_094 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 94 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 94)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 95 are correct. -/
theorem packedColumnCodeData_check_095 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 95 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 95)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_084
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_085
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_086
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_087
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_088
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_089
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_090
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_091
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_092
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_093
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_094
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_095
