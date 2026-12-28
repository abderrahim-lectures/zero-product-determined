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

/-- The literal matrix 132 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_132 :
    v0f4ActionData 132 = coordActionMatrix (hOf144 132) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 133 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_133 :
    v0f4ActionData 133 = coordActionMatrix (hOf144 133) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 134 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_134 :
    v0f4ActionData 134 = coordActionMatrix (hOf144 134) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 135 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_135 :
    v0f4ActionData 135 = coordActionMatrix (hOf144 135) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 136 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_136 :
    v0f4ActionData 136 = coordActionMatrix (hOf144 136) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 137 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_137 :
    v0f4ActionData 137 = coordActionMatrix (hOf144 137) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 138 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_138 :
    v0f4ActionData 138 = coordActionMatrix (hOf144 138) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 139 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_139 :
    v0f4ActionData 139 = coordActionMatrix (hOf144 139) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 140 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_140 :
    v0f4ActionData 140 = coordActionMatrix (hOf144 140) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 141 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_141 :
    v0f4ActionData 141 = coordActionMatrix (hOf144 141) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 142 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_142 :
    v0f4ActionData 142 = coordActionMatrix (hOf144 142) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 143 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_143 :
    v0f4ActionData 143 = coordActionMatrix (hOf144 143) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_132
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_133
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_134
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_135
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_136
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_137
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_138
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_139
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_140
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_141
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_142
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_143
