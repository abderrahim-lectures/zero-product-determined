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

/-- Complementary-projection identity in row 40. -/
theorem uzCert_YA_row_40 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 40 j = (uzCert.Y * uzA) 40 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 41. -/
theorem uzCert_YA_row_41 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 41 j = (uzCert.Y * uzA) 41 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 42. -/
theorem uzCert_YA_row_42 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 42 j = (uzCert.Y * uzA) 42 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 43. -/
theorem uzCert_YA_row_43 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 43 j = (uzCert.Y * uzA) 43 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 44. -/
theorem uzCert_YA_row_44 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 44 j = (uzCert.Y * uzA) 44 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 45. -/
theorem uzCert_YA_row_45 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 45 j = (uzCert.Y * uzA) 45 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 46. -/
theorem uzCert_YA_row_46 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 46 j = (uzCert.Y * uzA) 46 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 47. -/
theorem uzCert_YA_row_47 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 47 j = (uzCert.Y * uzA) 47 j := by
  fin_cases j <;> exact of_decide_eq_true rfl


end Zpd.FzpdM2.Char2Invariant
