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

/-- The literal matrix 48 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_048 :
    v0f4ActionData 48 = coordActionMatrix (hOf144 48) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 49 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_049 :
    v0f4ActionData 49 = coordActionMatrix (hOf144 49) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 50 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_050 :
    v0f4ActionData 50 = coordActionMatrix (hOf144 50) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 51 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_051 :
    v0f4ActionData 51 = coordActionMatrix (hOf144 51) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 52 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_052 :
    v0f4ActionData 52 = coordActionMatrix (hOf144 52) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 53 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_053 :
    v0f4ActionData 53 = coordActionMatrix (hOf144 53) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 54 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_054 :
    v0f4ActionData 54 = coordActionMatrix (hOf144 54) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 55 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_055 :
    v0f4ActionData 55 = coordActionMatrix (hOf144 55) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 56 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_056 :
    v0f4ActionData 56 = coordActionMatrix (hOf144 56) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 57 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_057 :
    v0f4ActionData 57 = coordActionMatrix (hOf144 57) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 58 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_058 :
    v0f4ActionData 58 = coordActionMatrix (hOf144 58) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 59 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_059 :
    v0f4ActionData 59 = coordActionMatrix (hOf144 59) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_048
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_049
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_050
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_051
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_052
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_053
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_054
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_055
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_056
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_057
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_058
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_059
