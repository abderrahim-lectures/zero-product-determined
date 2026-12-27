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

/-- Complementary-projection identity in row 48. -/
theorem uzCert_YA_row_48 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 48 j = (uzCert.Y * uzA) 48 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 49. -/
theorem uzCert_YA_row_49 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 49 j = (uzCert.Y * uzA) 49 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 50. -/
theorem uzCert_YA_row_50 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 50 j = (uzCert.Y * uzA) 50 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 51. -/
theorem uzCert_YA_row_51 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 51 j = (uzCert.Y * uzA) 51 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 52. -/
theorem uzCert_YA_row_52 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 52 j = (uzCert.Y * uzA) 52 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 53. -/
theorem uzCert_YA_row_53 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 53 j = (uzCert.Y * uzA) 53 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 54. -/
theorem uzCert_YA_row_54 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 54 j = (uzCert.Y * uzA) 54 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 55. -/
theorem uzCert_YA_row_55 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 55 j = (uzCert.Y * uzA) 55 j := by
  fin_cases j <;> exact of_decide_eq_true rfl


end Zpd.FzpdM2.Char2Invariant
