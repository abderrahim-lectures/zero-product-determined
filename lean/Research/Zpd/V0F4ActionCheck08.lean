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

/-- The literal matrix 96 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_096 :
    v0f4ActionData 96 = coordActionMatrix (hOf144 96) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 97 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_097 :
    v0f4ActionData 97 = coordActionMatrix (hOf144 97) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 98 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_098 :
    v0f4ActionData 98 = coordActionMatrix (hOf144 98) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 99 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_099 :
    v0f4ActionData 99 = coordActionMatrix (hOf144 99) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 100 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_100 :
    v0f4ActionData 100 = coordActionMatrix (hOf144 100) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 101 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_101 :
    v0f4ActionData 101 = coordActionMatrix (hOf144 101) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 102 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_102 :
    v0f4ActionData 102 = coordActionMatrix (hOf144 102) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 103 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_103 :
    v0f4ActionData 103 = coordActionMatrix (hOf144 103) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 104 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_104 :
    v0f4ActionData 104 = coordActionMatrix (hOf144 104) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 105 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_105 :
    v0f4ActionData 105 = coordActionMatrix (hOf144 105) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 106 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_106 :
    v0f4ActionData 106 = coordActionMatrix (hOf144 106) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 107 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_107 :
    v0f4ActionData 107 = coordActionMatrix (hOf144 107) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_096
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_097
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_098
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_099
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_100
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_101
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_102
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_103
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_104
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_105
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_106
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_107
