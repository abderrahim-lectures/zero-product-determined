import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 42 of the evaluation matrix. -/
lemma matM_eq_semantic_row_42 (c : Fin 64) :
    polyEq (matM ⟨42, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzExtra 0 s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_42 (j : Fin 44) :
    polyEq (matN ⟨42, by norm_num⟩ j) (matM ⟨42, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 42 of the scaled left-inverse certificate. -/
lemma minor_cert_row_42 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨42, by norm_num⟩ j)
      (if (⟨42, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 43 of the evaluation matrix. -/
lemma matM_eq_semantic_row_43 (c : Fin 64) :
    polyEq (matM ⟨43, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzExtra 1 s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_43 (j : Fin 44) :
    polyEq (matN ⟨43, by norm_num⟩ j) (matM ⟨43, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 43 of the scaled left-inverse certificate. -/
lemma minor_cert_row_43 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨43, by norm_num⟩ j)
      (if (⟨43, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
