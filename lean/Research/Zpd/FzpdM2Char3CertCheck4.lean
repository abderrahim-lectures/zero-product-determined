import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 24 of the evaluation matrix. -/
lemma matM_eq_semantic_row_24 (c : Fin 64) :
    polyEq (matM ⟨24, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨24, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_24 (j : Fin 44) :
    polyEq (matN ⟨24, by norm_num⟩ j) (matM ⟨24, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 24 of the scaled left-inverse certificate. -/
lemma minor_cert_row_24 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨24, by norm_num⟩ j)
      (if (⟨24, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 25 of the evaluation matrix. -/
lemma matM_eq_semantic_row_25 (c : Fin 64) :
    polyEq (matM ⟨25, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨25, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_25 (j : Fin 44) :
    polyEq (matN ⟨25, by norm_num⟩ j) (matM ⟨25, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 25 of the scaled left-inverse certificate. -/
lemma minor_cert_row_25 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨25, by norm_num⟩ j)
      (if (⟨25, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 26 of the evaluation matrix. -/
lemma matM_eq_semantic_row_26 (c : Fin 64) :
    polyEq (matM ⟨26, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨26, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_26 (j : Fin 44) :
    polyEq (matN ⟨26, by norm_num⟩ j) (matM ⟨26, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 26 of the scaled left-inverse certificate. -/
lemma minor_cert_row_26 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨26, by norm_num⟩ j)
      (if (⟨26, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 27 of the evaluation matrix. -/
lemma matM_eq_semantic_row_27 (c : Fin 64) :
    polyEq (matM ⟨27, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨27, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_27 (j : Fin 44) :
    polyEq (matN ⟨27, by norm_num⟩ j) (matM ⟨27, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 27 of the scaled left-inverse certificate. -/
lemma minor_cert_row_27 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨27, by norm_num⟩ j)
      (if (⟨27, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 28 of the evaluation matrix. -/
lemma matM_eq_semantic_row_28 (c : Fin 64) :
    polyEq (matM ⟨28, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨28, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_28 (j : Fin 44) :
    polyEq (matN ⟨28, by norm_num⟩ j) (matM ⟨28, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 28 of the scaled left-inverse certificate. -/
lemma minor_cert_row_28 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨28, by norm_num⟩ j)
      (if (⟨28, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 29 of the evaluation matrix. -/
lemma matM_eq_semantic_row_29 (c : Fin 64) :
    polyEq (matM ⟨29, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨29, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_29 (j : Fin 44) :
    polyEq (matN ⟨29, by norm_num⟩ j) (matM ⟨29, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 29 of the scaled left-inverse certificate. -/
lemma minor_cert_row_29 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨29, by norm_num⟩ j)
      (if (⟨29, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
