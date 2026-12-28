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

/-- The literal matrix 84 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_084 :
    v0f4ActionData 84 = coordActionMatrix (hOf144 84) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 85 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_085 :
    v0f4ActionData 85 = coordActionMatrix (hOf144 85) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 86 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_086 :
    v0f4ActionData 86 = coordActionMatrix (hOf144 86) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 87 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_087 :
    v0f4ActionData 87 = coordActionMatrix (hOf144 87) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 88 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_088 :
    v0f4ActionData 88 = coordActionMatrix (hOf144 88) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 89 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_089 :
    v0f4ActionData 89 = coordActionMatrix (hOf144 89) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 90 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_090 :
    v0f4ActionData 90 = coordActionMatrix (hOf144 90) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 91 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_091 :
    v0f4ActionData 91 = coordActionMatrix (hOf144 91) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 92 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_092 :
    v0f4ActionData 92 = coordActionMatrix (hOf144 92) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 93 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_093 :
    v0f4ActionData 93 = coordActionMatrix (hOf144 93) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 94 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_094 :
    v0f4ActionData 94 = coordActionMatrix (hOf144 94) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 95 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_095 :
    v0f4ActionData 95 = coordActionMatrix (hOf144 95) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_084
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_085
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_086
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_087
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_088
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_089
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_090
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_091
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_092
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_093
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_094
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_095
