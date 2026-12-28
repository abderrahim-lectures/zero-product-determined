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

/-- The literal matrix 108 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_108 :
    v0f4ActionData 108 = coordActionMatrix (hOf144 108) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 109 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_109 :
    v0f4ActionData 109 = coordActionMatrix (hOf144 109) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 110 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_110 :
    v0f4ActionData 110 = coordActionMatrix (hOf144 110) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 111 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_111 :
    v0f4ActionData 111 = coordActionMatrix (hOf144 111) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 112 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_112 :
    v0f4ActionData 112 = coordActionMatrix (hOf144 112) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 113 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_113 :
    v0f4ActionData 113 = coordActionMatrix (hOf144 113) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 114 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_114 :
    v0f4ActionData 114 = coordActionMatrix (hOf144 114) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 115 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_115 :
    v0f4ActionData 115 = coordActionMatrix (hOf144 115) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 116 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_116 :
    v0f4ActionData 116 = coordActionMatrix (hOf144 116) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 117 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_117 :
    v0f4ActionData 117 = coordActionMatrix (hOf144 117) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 118 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_118 :
    v0f4ActionData 118 = coordActionMatrix (hOf144 118) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 119 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_119 :
    v0f4ActionData 119 = coordActionMatrix (hOf144 119) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_108
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_109
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_110
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_111
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_112
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_113
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_114
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_115
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_116
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_117
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_118
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_119
