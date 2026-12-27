import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 6 of the evaluation matrix. -/
lemma matM_eq_semantic_row_6 (c : Fin 64) :
    polyEq (matM ⟨6, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨6, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_6 (j : Fin 44) :
    polyEq (matN ⟨6, by norm_num⟩ j) (matM ⟨6, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 6 of the scaled left-inverse certificate. -/
lemma minor_cert_row_6 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨6, by norm_num⟩ j)
      (if (⟨6, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 7 of the evaluation matrix. -/
lemma matM_eq_semantic_row_7 (c : Fin 64) :
    polyEq (matM ⟨7, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨7, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_7 (j : Fin 44) :
    polyEq (matN ⟨7, by norm_num⟩ j) (matM ⟨7, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 7 of the scaled left-inverse certificate. -/
lemma minor_cert_row_7 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨7, by norm_num⟩ j)
      (if (⟨7, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 8 of the evaluation matrix. -/
lemma matM_eq_semantic_row_8 (c : Fin 64) :
    polyEq (matM ⟨8, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨8, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_8 (j : Fin 44) :
    polyEq (matN ⟨8, by norm_num⟩ j) (matM ⟨8, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 8 of the scaled left-inverse certificate. -/
lemma minor_cert_row_8 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨8, by norm_num⟩ j)
      (if (⟨8, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 9 of the evaluation matrix. -/
lemma matM_eq_semantic_row_9 (c : Fin 64) :
    polyEq (matM ⟨9, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨9, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_9 (j : Fin 44) :
    polyEq (matN ⟨9, by norm_num⟩ j) (matM ⟨9, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 9 of the scaled left-inverse certificate. -/
lemma minor_cert_row_9 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨9, by norm_num⟩ j)
      (if (⟨9, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 10 of the evaluation matrix. -/
lemma matM_eq_semantic_row_10 (c : Fin 64) :
    polyEq (matM ⟨10, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨10, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_10 (j : Fin 44) :
    polyEq (matN ⟨10, by norm_num⟩ j) (matM ⟨10, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 10 of the scaled left-inverse certificate. -/
lemma minor_cert_row_10 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨10, by norm_num⟩ j)
      (if (⟨10, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 11 of the evaluation matrix. -/
lemma matM_eq_semantic_row_11 (c : Fin 64) :
    polyEq (matM ⟨11, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨11, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_11 (j : Fin 44) :
    polyEq (matN ⟨11, by norm_num⟩ j) (matM ⟨11, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 11 of the scaled left-inverse certificate. -/
lemma minor_cert_row_11 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨11, by norm_num⟩ j)
      (if (⟨11, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
