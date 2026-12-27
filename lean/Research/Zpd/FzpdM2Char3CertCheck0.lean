import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 0 of the evaluation matrix. -/
lemma matM_eq_semantic_row_0 (c : Fin 64) :
    polyEq (matM ⟨0, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨0, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_0 (j : Fin 44) :
    polyEq (matN ⟨0, by norm_num⟩ j) (matM ⟨0, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 0 of the scaled left-inverse certificate. -/
lemma minor_cert_row_0 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨0, by norm_num⟩ j)
      (if (⟨0, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 1 of the evaluation matrix. -/
lemma matM_eq_semantic_row_1 (c : Fin 64) :
    polyEq (matM ⟨1, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨1, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_1 (j : Fin 44) :
    polyEq (matN ⟨1, by norm_num⟩ j) (matM ⟨1, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 1 of the scaled left-inverse certificate. -/
lemma minor_cert_row_1 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨1, by norm_num⟩ j)
      (if (⟨1, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 2 of the evaluation matrix. -/
lemma matM_eq_semantic_row_2 (c : Fin 64) :
    polyEq (matM ⟨2, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨2, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_2 (j : Fin 44) :
    polyEq (matN ⟨2, by norm_num⟩ j) (matM ⟨2, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 2 of the scaled left-inverse certificate. -/
lemma minor_cert_row_2 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨2, by norm_num⟩ j)
      (if (⟨2, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 3 of the evaluation matrix. -/
lemma matM_eq_semantic_row_3 (c : Fin 64) :
    polyEq (matM ⟨3, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨3, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_3 (j : Fin 44) :
    polyEq (matN ⟨3, by norm_num⟩ j) (matM ⟨3, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 3 of the scaled left-inverse certificate. -/
lemma minor_cert_row_3 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨3, by norm_num⟩ j)
      (if (⟨3, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 4 of the evaluation matrix. -/
lemma matM_eq_semantic_row_4 (c : Fin 64) :
    polyEq (matM ⟨4, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨4, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_4 (j : Fin 44) :
    polyEq (matN ⟨4, by norm_num⟩ j) (matM ⟨4, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 4 of the scaled left-inverse certificate. -/
lemma minor_cert_row_4 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨4, by norm_num⟩ j)
      (if (⟨4, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 5 of the evaluation matrix. -/
lemma matM_eq_semantic_row_5 (c : Fin 64) :
    polyEq (matM ⟨5, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨5, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_5 (j : Fin 44) :
    polyEq (matN ⟨5, by norm_num⟩ j) (matM ⟨5, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 5 of the scaled left-inverse certificate. -/
lemma minor_cert_row_5 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨5, by norm_num⟩ j)
      (if (⟨5, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
