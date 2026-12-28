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

/-- The literal matrix 120 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_120 :
    v0f4ActionData 120 = coordActionMatrix (hOf144 120) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 121 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_121 :
    v0f4ActionData 121 = coordActionMatrix (hOf144 121) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 122 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_122 :
    v0f4ActionData 122 = coordActionMatrix (hOf144 122) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 123 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_123 :
    v0f4ActionData 123 = coordActionMatrix (hOf144 123) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 124 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_124 :
    v0f4ActionData 124 = coordActionMatrix (hOf144 124) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 125 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_125 :
    v0f4ActionData 125 = coordActionMatrix (hOf144 125) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 126 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_126 :
    v0f4ActionData 126 = coordActionMatrix (hOf144 126) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 127 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_127 :
    v0f4ActionData 127 = coordActionMatrix (hOf144 127) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 128 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_128 :
    v0f4ActionData 128 = coordActionMatrix (hOf144 128) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 129 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_129 :
    v0f4ActionData 129 = coordActionMatrix (hOf144 129) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 130 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_130 :
    v0f4ActionData 130 = coordActionMatrix (hOf144 130) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 131 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_131 :
    v0f4ActionData 131 = coordActionMatrix (hOf144 131) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_120
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_121
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_122
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_123
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_124
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_125
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_126
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_127
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_128
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_129
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_130
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_131
