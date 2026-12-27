import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 18 of the evaluation matrix. -/
lemma matM_eq_semantic_row_18 (c : Fin 64) :
    polyEq (matM ⟨18, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨18, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_18 (j : Fin 44) :
    polyEq (matN ⟨18, by norm_num⟩ j) (matM ⟨18, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 18 of the scaled left-inverse certificate. -/
lemma minor_cert_row_18 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨18, by norm_num⟩ j)
      (if (⟨18, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 19 of the evaluation matrix. -/
lemma matM_eq_semantic_row_19 (c : Fin 64) :
    polyEq (matM ⟨19, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨19, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_19 (j : Fin 44) :
    polyEq (matN ⟨19, by norm_num⟩ j) (matM ⟨19, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 19 of the scaled left-inverse certificate. -/
lemma minor_cert_row_19 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨19, by norm_num⟩ j)
      (if (⟨19, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 20 of the evaluation matrix. -/
lemma matM_eq_semantic_row_20 (c : Fin 64) :
    polyEq (matM ⟨20, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨20, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_20 (j : Fin 44) :
    polyEq (matN ⟨20, by norm_num⟩ j) (matM ⟨20, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 20 of the scaled left-inverse certificate. -/
lemma minor_cert_row_20 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨20, by norm_num⟩ j)
      (if (⟨20, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 21 of the evaluation matrix. -/
lemma matM_eq_semantic_row_21 (c : Fin 64) :
    polyEq (matM ⟨21, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨21, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_21 (j : Fin 44) :
    polyEq (matN ⟨21, by norm_num⟩ j) (matM ⟨21, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 21 of the scaled left-inverse certificate. -/
lemma minor_cert_row_21 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨21, by norm_num⟩ j)
      (if (⟨21, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 22 of the evaluation matrix. -/
lemma matM_eq_semantic_row_22 (c : Fin 64) :
    polyEq (matM ⟨22, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨22, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_22 (j : Fin 44) :
    polyEq (matN ⟨22, by norm_num⟩ j) (matM ⟨22, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 22 of the scaled left-inverse certificate. -/
lemma minor_cert_row_22 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨22, by norm_num⟩ j)
      (if (⟨22, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 23 of the evaluation matrix. -/
lemma matM_eq_semantic_row_23 (c : Fin 64) :
    polyEq (matM ⟨23, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨23, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_23 (j : Fin 44) :
    polyEq (matN ⟨23, by norm_num⟩ j) (matM ⟨23, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 23 of the scaled left-inverse certificate. -/
lemma minor_cert_row_23 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨23, by norm_num⟩ j)
      (if (⟨23, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
