import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 12 of the evaluation matrix. -/
lemma matM_eq_semantic_row_12 (c : Fin 64) :
    polyEq (matM ⟨12, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨12, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_12 (j : Fin 44) :
    polyEq (matN ⟨12, by norm_num⟩ j) (matM ⟨12, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 12 of the scaled left-inverse certificate. -/
lemma minor_cert_row_12 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨12, by norm_num⟩ j)
      (if (⟨12, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 13 of the evaluation matrix. -/
lemma matM_eq_semantic_row_13 (c : Fin 64) :
    polyEq (matM ⟨13, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨13, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_13 (j : Fin 44) :
    polyEq (matN ⟨13, by norm_num⟩ j) (matM ⟨13, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 13 of the scaled left-inverse certificate. -/
lemma minor_cert_row_13 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨13, by norm_num⟩ j)
      (if (⟨13, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 14 of the evaluation matrix. -/
lemma matM_eq_semantic_row_14 (c : Fin 64) :
    polyEq (matM ⟨14, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨14, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_14 (j : Fin 44) :
    polyEq (matN ⟨14, by norm_num⟩ j) (matM ⟨14, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 14 of the scaled left-inverse certificate. -/
lemma minor_cert_row_14 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨14, by norm_num⟩ j)
      (if (⟨14, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 15 of the evaluation matrix. -/
lemma matM_eq_semantic_row_15 (c : Fin 64) :
    polyEq (matM ⟨15, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨15, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_15 (j : Fin 44) :
    polyEq (matN ⟨15, by norm_num⟩ j) (matM ⟨15, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 15 of the scaled left-inverse certificate. -/
lemma minor_cert_row_15 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨15, by norm_num⟩ j)
      (if (⟨15, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 16 of the evaluation matrix. -/
lemma matM_eq_semantic_row_16 (c : Fin 64) :
    polyEq (matM ⟨16, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨16, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_16 (j : Fin 44) :
    polyEq (matN ⟨16, by norm_num⟩ j) (matM ⟨16, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 16 of the scaled left-inverse certificate. -/
lemma minor_cert_row_16 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨16, by norm_num⟩ j)
      (if (⟨16, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 17 of the evaluation matrix. -/
lemma matM_eq_semantic_row_17 (c : Fin 64) :
    polyEq (matM ⟨17, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨17, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_17 (j : Fin 44) :
    polyEq (matN ⟨17, by norm_num⟩ j) (matM ⟨17, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 17 of the scaled left-inverse certificate. -/
lemma minor_cert_row_17 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨17, by norm_num⟩ j)
      (if (⟨17, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
