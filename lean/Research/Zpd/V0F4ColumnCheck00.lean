import Research.Zpd.V0F4FastColumns

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The 16 numeric sparse-column codes for matrix 0 are correct. -/
theorem packedColumnCodeData_check_000 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 0 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 0)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 1 are correct. -/
theorem packedColumnCodeData_check_001 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 1 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 1)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 2 are correct. -/
theorem packedColumnCodeData_check_002 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 2 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 2)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 3 are correct. -/
theorem packedColumnCodeData_check_003 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 3 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 3)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 4 are correct. -/
theorem packedColumnCodeData_check_004 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 4 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 4)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 5 are correct. -/
theorem packedColumnCodeData_check_005 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 5 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 5)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 6 are correct. -/
theorem packedColumnCodeData_check_006 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 6 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 6)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 7 are correct. -/
theorem packedColumnCodeData_check_007 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 7 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 7)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 8 are correct. -/
theorem packedColumnCodeData_check_008 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 8 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 8)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 9 are correct. -/
theorem packedColumnCodeData_check_009 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 9 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 9)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 10 are correct. -/
theorem packedColumnCodeData_check_010 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 10 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 10)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

/-- The 16 numeric sparse-column codes for matrix 11 are correct. -/
theorem packedColumnCodeData_check_011 (j : Fin 8) (b : Bool) :
    packedColumnCodeData 11 j b =
      packedVecCode ((packedColumnsOfMatrix (v0f4ActionData 11)).col j b) := by
  fin_cases j <;> fin_cases b <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_000
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_001
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_002
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_003
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_004
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_005
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_006
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_007
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_008
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_009
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_010
#print axioms Zpd.FZPDM2.V0F4.packedColumnCodeData_check_011
