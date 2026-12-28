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

/-- The literal matrix 0 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_000 :
    v0f4ActionData 0 = coordActionMatrix (hOf144 0) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 1 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_001 :
    v0f4ActionData 1 = coordActionMatrix (hOf144 1) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 2 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_002 :
    v0f4ActionData 2 = coordActionMatrix (hOf144 2) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 3 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_003 :
    v0f4ActionData 3 = coordActionMatrix (hOf144 3) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 4 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_004 :
    v0f4ActionData 4 = coordActionMatrix (hOf144 4) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 5 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_005 :
    v0f4ActionData 5 = coordActionMatrix (hOf144 5) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 6 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_006 :
    v0f4ActionData 6 = coordActionMatrix (hOf144 6) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 7 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_007 :
    v0f4ActionData 7 = coordActionMatrix (hOf144 7) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 8 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_008 :
    v0f4ActionData 8 = coordActionMatrix (hOf144 8) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 9 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_009 :
    v0f4ActionData 9 = coordActionMatrix (hOf144 9) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 10 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_010 :
    v0f4ActionData 10 = coordActionMatrix (hOf144 10) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

/-- The literal matrix 11 implements the canonical scaled word action. -/
theorem v0f4ActionData_check_011 :
    v0f4ActionData 11 = coordActionMatrix (hOf144 11) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [coordActionMatrix_mulVec_eq_fast]
  fin_cases j <;> funext r <;> fin_cases r <;> exact of_decide_eq_true rfl

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_000
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_001
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_002
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_003
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_004
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_005
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_006
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_007
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_008
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_009
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_010
#print axioms Zpd.FZPDM2.V0F4.v0f4ActionData_check_011
