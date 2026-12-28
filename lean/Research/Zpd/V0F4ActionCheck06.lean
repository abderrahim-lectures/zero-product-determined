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

/-- The literal matrix 72 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_072 :
    v0f4ActionData 72 = coordActionMatrix (hOf144 72) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 73 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_073 :
    v0f4ActionData 73 = coordActionMatrix (hOf144 73) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 74 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_074 :
    v0f4ActionData 74 = coordActionMatrix (hOf144 74) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 75 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_075 :
    v0f4ActionData 75 = coordActionMatrix (hOf144 75) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 76 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_076 :
    v0f4ActionData 76 = coordActionMatrix (hOf144 76) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 77 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_077 :
    v0f4ActionData 77 = coordActionMatrix (hOf144 77) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 78 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_078 :
    v0f4ActionData 78 = coordActionMatrix (hOf144 78) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 79 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_079 :
    v0f4ActionData 79 = coordActionMatrix (hOf144 79) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 80 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_080 :
    v0f4ActionData 80 = coordActionMatrix (hOf144 80) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 81 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_081 :
    v0f4ActionData 81 = coordActionMatrix (hOf144 81) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 82 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_082 :
    v0f4ActionData 82 = coordActionMatrix (hOf144 82) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 83 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_083 :
    v0f4ActionData 83 = coordActionMatrix (hOf144 83) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_072
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_073
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_074
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_075
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_076
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_077
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_078
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_079
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_080
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_081
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_082
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_083
