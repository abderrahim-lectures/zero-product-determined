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

/-- Complementary-projection identity in row 56. -/
theorem uzCert_YA_row_56 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 56 j = (uzCert.Y * uzA) 56 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 57. -/
theorem uzCert_YA_row_57 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 57 j = (uzCert.Y * uzA) 57 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 58. -/
theorem uzCert_YA_row_58 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 58 j = (uzCert.Y * uzA) 58 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 59. -/
theorem uzCert_YA_row_59 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 59 j = (uzCert.Y * uzA) 59 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 60. -/
theorem uzCert_YA_row_60 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 60 j = (uzCert.Y * uzA) 60 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 61. -/
theorem uzCert_YA_row_61 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 61 j = (uzCert.Y * uzA) 61 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 62. -/
theorem uzCert_YA_row_62 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 62 j = (uzCert.Y * uzA) 62 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 63. -/
theorem uzCert_YA_row_63 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 63 j = (uzCert.Y * uzA) 63 j := by
  fin_cases j <;> exact of_decide_eq_true rfl


end Zpd.FzpdM2.Char2Invariant
