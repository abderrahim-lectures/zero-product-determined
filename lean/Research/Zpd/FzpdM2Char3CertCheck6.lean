import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 36 of the evaluation matrix. -/
lemma matM_eq_semantic_row_36 (c : Fin 64) :
    polyEq (matM ⟨36, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨36, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_36 (j : Fin 44) :
    polyEq (matN ⟨36, by norm_num⟩ j) (matM ⟨36, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 36 of the scaled left-inverse certificate. -/
lemma minor_cert_row_36 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨36, by norm_num⟩ j)
      (if (⟨36, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 37 of the evaluation matrix. -/
lemma matM_eq_semantic_row_37 (c : Fin 64) :
    polyEq (matM ⟨37, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨37, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_37 (j : Fin 44) :
    polyEq (matN ⟨37, by norm_num⟩ j) (matM ⟨37, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 37 of the scaled left-inverse certificate. -/
lemma minor_cert_row_37 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨37, by norm_num⟩ j)
      (if (⟨37, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 38 of the evaluation matrix. -/
lemma matM_eq_semantic_row_38 (c : Fin 64) :
    polyEq (matM ⟨38, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨38, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_38 (j : Fin 44) :
    polyEq (matN ⟨38, by norm_num⟩ j) (matM ⟨38, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 38 of the scaled left-inverse certificate. -/
lemma minor_cert_row_38 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨38, by norm_num⟩ j)
      (if (⟨38, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 39 of the evaluation matrix. -/
lemma matM_eq_semantic_row_39 (c : Fin 64) :
    polyEq (matM ⟨39, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨39, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_39 (j : Fin 44) :
    polyEq (matN ⟨39, by norm_num⟩ j) (matM ⟨39, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 39 of the scaled left-inverse certificate. -/
lemma minor_cert_row_39 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨39, by norm_num⟩ j)
      (if (⟨39, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 40 of the evaluation matrix. -/
lemma matM_eq_semantic_row_40 (c : Fin 64) :
    polyEq (matM ⟨40, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨40, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_40 (j : Fin 44) :
    polyEq (matN ⟨40, by norm_num⟩ j) (matM ⟨40, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 40 of the scaled left-inverse certificate. -/
lemma minor_cert_row_40 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨40, by norm_num⟩ j)
      (if (⟨40, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 41 of the evaluation matrix. -/
lemma matM_eq_semantic_row_41 (c : Fin 64) :
    polyEq (matM ⟨41, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨41, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_41 (j : Fin 44) :
    polyEq (matN ⟨41, by norm_num⟩ j) (matM ⟨41, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 41 of the scaled left-inverse certificate. -/
lemma minor_cert_row_41 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨41, by norm_num⟩ j)
      (if (⟨41, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
