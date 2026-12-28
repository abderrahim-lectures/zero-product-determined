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

/-- The literal matrix 12 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_012 :
    v0f4ActionData 12 = coordActionMatrix (hOf144 12) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 13 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_013 :
    v0f4ActionData 13 = coordActionMatrix (hOf144 13) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 14 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_014 :
    v0f4ActionData 14 = coordActionMatrix (hOf144 14) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 15 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_015 :
    v0f4ActionData 15 = coordActionMatrix (hOf144 15) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 16 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_016 :
    v0f4ActionData 16 = coordActionMatrix (hOf144 16) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 17 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_017 :
    v0f4ActionData 17 = coordActionMatrix (hOf144 17) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 18 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_018 :
    v0f4ActionData 18 = coordActionMatrix (hOf144 18) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 19 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_019 :
    v0f4ActionData 19 = coordActionMatrix (hOf144 19) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 20 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_020 :
    v0f4ActionData 20 = coordActionMatrix (hOf144 20) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 21 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_021 :
    v0f4ActionData 21 = coordActionMatrix (hOf144 21) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 22 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_022 :
    v0f4ActionData 22 = coordActionMatrix (hOf144 22) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 23 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_023 :
    v0f4ActionData 23 = coordActionMatrix (hOf144 23) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_012
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_013
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_014
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_015
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_016
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_017
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_018
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_019
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_020
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_021
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_022
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_023
