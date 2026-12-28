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

/-- The literal matrix 36 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_036 :
    v0f4ActionData 36 = coordActionMatrix (hOf144 36) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 37 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_037 :
    v0f4ActionData 37 = coordActionMatrix (hOf144 37) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 38 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_038 :
    v0f4ActionData 38 = coordActionMatrix (hOf144 38) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 39 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_039 :
    v0f4ActionData 39 = coordActionMatrix (hOf144 39) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 40 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_040 :
    v0f4ActionData 40 = coordActionMatrix (hOf144 40) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 41 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_041 :
    v0f4ActionData 41 = coordActionMatrix (hOf144 41) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 42 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_042 :
    v0f4ActionData 42 = coordActionMatrix (hOf144 42) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 43 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_043 :
    v0f4ActionData 43 = coordActionMatrix (hOf144 43) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 44 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_044 :
    v0f4ActionData 44 = coordActionMatrix (hOf144 44) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 45 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_045 :
    v0f4ActionData 45 = coordActionMatrix (hOf144 45) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 46 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_046 :
    v0f4ActionData 46 = coordActionMatrix (hOf144 46) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 47 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_047 :
    v0f4ActionData 47 = coordActionMatrix (hOf144 47) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_036
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_037
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_038
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_039
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_040
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_041
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_042
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_043
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_044
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_045
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_046
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_047
