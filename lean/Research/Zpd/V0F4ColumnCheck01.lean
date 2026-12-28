import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 12 are correct. -/
theorem packedColumnCodeData_check_012 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 12 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 12)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 13 are correct. -/
theorem packedColumnCodeData_check_013 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 13 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 13)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 14 are correct. -/
theorem packedColumnCodeData_check_014 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 14 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 14)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 15 are correct. -/
theorem packedColumnCodeData_check_015 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 15 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 15)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 16 are correct. -/
theorem packedColumnCodeData_check_016 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 16 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 16)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 17 are correct. -/
theorem packedColumnCodeData_check_017 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 17 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 17)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 18 are correct. -/
theorem packedColumnCodeData_check_018 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 18 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 18)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 19 are correct. -/
theorem packedColumnCodeData_check_019 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 19 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 19)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 20 are correct. -/
theorem packedColumnCodeData_check_020 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 20 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 20)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 21 are correct. -/
theorem packedColumnCodeData_check_021 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 21 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 21)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 22 are correct. -/
theorem packedColumnCodeData_check_022 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 22 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 22)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 23 are correct. -/
theorem packedColumnCodeData_check_023 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 23 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 23)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_012
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_013
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_014
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_015
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_016
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_017
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_018
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_019
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_020
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_021
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_022
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_023
