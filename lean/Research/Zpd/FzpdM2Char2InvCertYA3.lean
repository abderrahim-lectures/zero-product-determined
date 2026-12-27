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

/-- Complementary-projection identity in row 24. -/
theorem uzCert_YA_row_24 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 24 j = (uzCert.Y * uzA) 24 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 25. -/
theorem uzCert_YA_row_25 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 25 j = (uzCert.Y * uzA) 25 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 26. -/
theorem uzCert_YA_row_26 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 26 j = (uzCert.Y * uzA) 26 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 27. -/
theorem uzCert_YA_row_27 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 27 j = (uzCert.Y * uzA) 27 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 28. -/
theorem uzCert_YA_row_28 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 28 j = (uzCert.Y * uzA) 28 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 29. -/
theorem uzCert_YA_row_29 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 29 j = (uzCert.Y * uzA) 29 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 30. -/
theorem uzCert_YA_row_30 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 30 j = (uzCert.Y * uzA) 30 j := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Complementary-projection identity in row 31. -/
theorem uzCert_YA_row_31 (j : Fin 64) :
    (1 - uzCert.B * uzCert.C : Matrix (Fin 64) (Fin 64) (ZMod 2)) 31 j = (uzCert.Y * uzA) 31 j := by
  fin_cases j <;> exact of_decide_eq_true rfl


end Zpd.FzpdM2.Char2Invariant
