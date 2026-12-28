import Research.Zpd.V0F4FastAction

/-!
# Kernel checks for twelve normalized `V₀/F₄` action matrices

Each literal matrix is compared with the canonical semantic action through
`coordActionMatrix_mulVec_eq_fast`.  Only 64 small entries are checked per
matrix; the large canonical 23-coordinate evaluator is never evaluated.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.V0F4

/-- The literal matrix 24 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_024 :
    v0f4ActionData 24 = coordActionMatrix (hOf144 24) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 25 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_025 :
    v0f4ActionData 25 = coordActionMatrix (hOf144 25) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 26 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_026 :
    v0f4ActionData 26 = coordActionMatrix (hOf144 26) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 27 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_027 :
    v0f4ActionData 27 = coordActionMatrix (hOf144 27) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 28 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_028 :
    v0f4ActionData 28 = coordActionMatrix (hOf144 28) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 29 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_029 :
    v0f4ActionData 29 = coordActionMatrix (hOf144 29) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 30 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_030 :
    v0f4ActionData 30 = coordActionMatrix (hOf144 30) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 31 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_031 :
    v0f4ActionData 31 = coordActionMatrix (hOf144 31) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 32 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_032 :
    v0f4ActionData 32 = coordActionMatrix (hOf144 32) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 33 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_033 :
    v0f4ActionData 33 = coordActionMatrix (hOf144 33) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 34 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_034 :
    v0f4ActionData 34 = coordActionMatrix (hOf144 34) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 35 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_035 :
    v0f4ActionData 35 = coordActionMatrix (hOf144 35) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_024
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_025
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_026
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_027
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_028
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_029
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_030
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_031
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_032
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_033
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_034
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_035
