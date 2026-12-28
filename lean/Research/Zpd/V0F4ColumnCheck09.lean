import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 108 are correct. -/
theorem packedColumnCodeData_check_108 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 108 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 108)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 109 are correct. -/
theorem packedColumnCodeData_check_109 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 109 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 109)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 110 are correct. -/
theorem packedColumnCodeData_check_110 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 110 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 110)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 111 are correct. -/
theorem packedColumnCodeData_check_111 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 111 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 111)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 112 are correct. -/
theorem packedColumnCodeData_check_112 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 112 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 112)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 113 are correct. -/
theorem packedColumnCodeData_check_113 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 113 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 113)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 114 are correct. -/
theorem packedColumnCodeData_check_114 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 114 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 114)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 115 are correct. -/
theorem packedColumnCodeData_check_115 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 115 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 115)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 116 are correct. -/
theorem packedColumnCodeData_check_116 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 116 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 116)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 117 are correct. -/
theorem packedColumnCodeData_check_117 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 117 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 117)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 118 are correct. -/
theorem packedColumnCodeData_check_118 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 118 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 118)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 119 are correct. -/
theorem packedColumnCodeData_check_119 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 119 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 119)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_108
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_109
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_110
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_111
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_112
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_113
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_114
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_115
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_116
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_117
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_118
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_119
