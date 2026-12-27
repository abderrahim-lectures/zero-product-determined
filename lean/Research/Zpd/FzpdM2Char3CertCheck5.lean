import Research.Zpd.FzpdM2Char3CertDefs

open scoped BigOperators
open Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.Char3Cert

/-- Semantic identification of row 30 of the evaluation matrix. -/
lemma matM_eq_semantic_row_30 (c : Fin 64) :
    polyEq (matM ⟨30, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨30, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_30 (j : Fin 44) :
    polyEq (matN ⟨30, by norm_num⟩ j) (matM ⟨30, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 30 of the scaled left-inverse certificate. -/
lemma minor_cert_row_30 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨30, by norm_num⟩ j)
      (if (⟨30, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 31 of the evaluation matrix. -/
lemma matM_eq_semantic_row_31 (c : Fin 64) :
    polyEq (matM ⟨31, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨31, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_31 (j : Fin 44) :
    polyEq (matN ⟨31, by norm_num⟩ j) (matM ⟨31, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 31 of the scaled left-inverse certificate. -/
lemma minor_cert_row_31 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨31, by norm_num⟩ j)
      (if (⟨31, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 32 of the evaluation matrix. -/
lemma matM_eq_semantic_row_32 (c : Fin 64) :
    polyEq (matM ⟨32, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨32, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_32 (j : Fin 44) :
    polyEq (matN ⟨32, by norm_num⟩ j) (matM ⟨32, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 32 of the scaled left-inverse certificate. -/
lemma minor_cert_row_32 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨32, by norm_num⟩ j)
      (if (⟨32, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 33 of the evaluation matrix. -/
lemma matM_eq_semantic_row_33 (c : Fin 64) :
    polyEq (matM ⟨33, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨33, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_33 (j : Fin 44) :
    polyEq (matN ⟨33, by norm_num⟩ j) (matM ⟨33, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 33 of the scaled left-inverse certificate. -/
lemma minor_cert_row_33 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨33, by norm_num⟩ j)
      (if (⟨33, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 34 of the evaluation matrix. -/
lemma matM_eq_semantic_row_34 (c : Fin 64) :
    polyEq (matM ⟨34, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨34, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_34 (j : Fin 44) :
    polyEq (matN ⟨34, by norm_num⟩ j) (matM ⟨34, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 34 of the scaled left-inverse certificate. -/
lemma minor_cert_row_34 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨34, by norm_num⟩ j)
      (if (⟨34, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Semantic identification of row 35 of the evaluation matrix. -/
lemma matM_eq_semantic_row_35 (c : Fin 64) :
    polyEq (matM ⟨35, by norm_num⟩ c) (tensorEntry (fun s _ => matEntry (uzTriple ⟨35, by norm_num⟩ s) (entryIndex c s)) c) = true := by
  fin_cases c <;> exact of_decide_eq_true rfl

/-- The stored square matrix selects `colIndex` from the raw evaluation rows. -/
lemma matN_eq_select_row_35 (j : Fin 44) :
    polyEq (matN ⟨35, by norm_num⟩ j) (matM ⟨35, by norm_num⟩ (colIndex j)) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Row 35 of the scaled left-inverse certificate. -/
lemma minor_cert_row_35 (j : Fin 44) :
    polyEq ((matMulCP matL matN) ⟨35, by norm_num⟩ j)
      (if (⟨35, by norm_num⟩ : Fin 44) = j then q else 0) = true := by
  fin_cases j <;> exact of_decide_eq_true rfl

end Zpd.FzpdM2.Char3Cert
