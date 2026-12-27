import Research.Zpd.FzpdM2Char2InvCertData

open scoped BigOperators
open Matrix Module
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Char2Invariant
open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

/-- Complementary-projection identity in row 32. -/
theorem uzCert_YA_row_32 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 32 j = (uzCert.Y * uzA) 32 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 33. -/
theorem uzCert_YA_row_33 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 33 j = (uzCert.Y * uzA) 33 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 34. -/
theorem uzCert_YA_row_34 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 34 j = (uzCert.Y * uzA) 34 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 35. -/
theorem uzCert_YA_row_35 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 35 j = (uzCert.Y * uzA) 35 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 36. -/
theorem uzCert_YA_row_36 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 36 j = (uzCert.Y * uzA) 36 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 37. -/
theorem uzCert_YA_row_37 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 37 j = (uzCert.Y * uzA) 37 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 38. -/
theorem uzCert_YA_row_38 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 38 j = (uzCert.Y * uzA) 38 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 39. -/
theorem uzCert_YA_row_39 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 39 j = (uzCert.Y * uzA) 39 j := by
  fin_cases j <;> exact of_decide_eq_true rfl


end Zpd.FzpdM2.Char2Invariant
