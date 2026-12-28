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

/-- The literal matrix 60 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_060 :
    v0f4ActionData 60 = coordActionMatrix (hOf144 60) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 61 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_061 :
    v0f4ActionData 61 = coordActionMatrix (hOf144 61) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 62 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_062 :
    v0f4ActionData 62 = coordActionMatrix (hOf144 62) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 63 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_063 :
    v0f4ActionData 63 = coordActionMatrix (hOf144 63) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 64 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_064 :
    v0f4ActionData 64 = coordActionMatrix (hOf144 64) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 65 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_065 :
    v0f4ActionData 65 = coordActionMatrix (hOf144 65) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 66 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_066 :
    v0f4ActionData 66 = coordActionMatrix (hOf144 66) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 67 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_067 :
    v0f4ActionData 67 = coordActionMatrix (hOf144 67) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 68 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_068 :
    v0f4ActionData 68 = coordActionMatrix (hOf144 68) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 69 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_069 :
    v0f4ActionData 69 = coordActionMatrix (hOf144 69) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 70 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_070 :
    v0f4ActionData 70 = coordActionMatrix (hOf144 70) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 71 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_071 :
    v0f4ActionData 71 = coordActionMatrix (hOf144 71) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_060
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_061
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_062
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_063
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_064
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_065
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_066
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_067
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_068
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_069
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_070
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_071
