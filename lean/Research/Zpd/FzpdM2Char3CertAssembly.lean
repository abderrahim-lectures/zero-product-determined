import Research.Zpd.FzpdM2Char3CertCheck0
import Research.Zpd.FzpdM2Char3CertCheck1
import Research.Zpd.FzpdM2Char3CertCheck2
import Research.Zpd.FzpdM2Char3CertCheck3
import Research.Zpd.FzpdM2Char3CertCheck4
import Research.Zpd.FzpdM2Char3CertCheck5
import Research.Zpd.FzpdM2Char3CertCheck6
import Research.Zpd.FzpdM2Char3CertCheck7

/-!
# Assembled characteristic-three rank-44 certificate

This module collects the independently checked rows.  It contains no additional
finite computation and therefore serves as a compact audit entry point.
-/

open scoped BigOperators
open Matrix
namespace Zpd.FzpdM2.Char3Cert

/-- Every base universal-zero row has the advertised pure-tensor semantics. -/
lemma matM_eq_semantic_base (r : Fin 42) (c : Fin 64) :
    polyEq (matM (Fin.castLE (by norm_num) r) c)
      (tensorEntry (fun s e => matEntry (uzTriple r s) (entryIndex c s)) c) = true := by
  fin_cases r
  · exact matM_eq_semantic_row_0 c
  · exact matM_eq_semantic_row_1 c
  · exact matM_eq_semantic_row_2 c
  · exact matM_eq_semantic_row_3 c
  · exact matM_eq_semantic_row_4 c
  · exact matM_eq_semantic_row_5 c
  · exact matM_eq_semantic_row_6 c
  · exact matM_eq_semantic_row_7 c
  · exact matM_eq_semantic_row_8 c
  · exact matM_eq_semantic_row_9 c
  · exact matM_eq_semantic_row_10 c
  · exact matM_eq_semantic_row_11 c
  · exact matM_eq_semantic_row_12 c
  · exact matM_eq_semantic_row_13 c
  · exact matM_eq_semantic_row_14 c
  · exact matM_eq_semantic_row_15 c
  · exact matM_eq_semantic_row_16 c
  · exact matM_eq_semantic_row_17 c
  · exact matM_eq_semantic_row_18 c
  · exact matM_eq_semantic_row_19 c
  · exact matM_eq_semantic_row_20 c
  · exact matM_eq_semantic_row_21 c
  · exact matM_eq_semantic_row_22 c
  · exact matM_eq_semantic_row_23 c
  · exact matM_eq_semantic_row_24 c
  · exact matM_eq_semantic_row_25 c
  · exact matM_eq_semantic_row_26 c
  · exact matM_eq_semantic_row_27 c
  · exact matM_eq_semantic_row_28 c
  · exact matM_eq_semantic_row_29 c
  · exact matM_eq_semantic_row_30 c
  · exact matM_eq_semantic_row_31 c
  · exact matM_eq_semantic_row_32 c
  · exact matM_eq_semantic_row_33 c
  · exact matM_eq_semantic_row_34 c
  · exact matM_eq_semantic_row_35 c
  · exact matM_eq_semantic_row_36 c
  · exact matM_eq_semantic_row_37 c
  · exact matM_eq_semantic_row_38 c
  · exact matM_eq_semantic_row_39 c
  · exact matM_eq_semantic_row_40 c
  · exact matM_eq_semantic_row_41 c

/-- The first shear-conjugated row has its advertised pure-tensor semantics. -/
lemma matM_eq_semantic_extra0 (c : Fin 64) :
    polyEq (matM 42 c)
      (tensorEntry (fun s e => matEntry (uzExtra 0 s) (entryIndex c s)) c) = true :=
  matM_eq_semantic_row_42 c

/-- The second shear-conjugated row has its advertised pure-tensor semantics. -/
lemma matM_eq_semantic_extra1 (c : Fin 64) :
    polyEq (matM 43 c)
      (tensorEntry (fun s e => matEntry (uzExtra 1 s) (entryIndex c s)) c) = true :=
  matM_eq_semantic_row_43 c

/-- Every stored square-matrix entry is the selected raw tensor coordinate. -/
lemma matN_eq_select (i j : Fin 44) :
    polyEq (matN i j) (matM i (colIndex j)) = true := by
  fin_cases i
  · exact matN_eq_select_row_0 j
  · exact matN_eq_select_row_1 j
  · exact matN_eq_select_row_2 j
  · exact matN_eq_select_row_3 j
  · exact matN_eq_select_row_4 j
  · exact matN_eq_select_row_5 j
  · exact matN_eq_select_row_6 j
  · exact matN_eq_select_row_7 j
  · exact matN_eq_select_row_8 j
  · exact matN_eq_select_row_9 j
  · exact matN_eq_select_row_10 j
  · exact matN_eq_select_row_11 j
  · exact matN_eq_select_row_12 j
  · exact matN_eq_select_row_13 j
  · exact matN_eq_select_row_14 j
  · exact matN_eq_select_row_15 j
  · exact matN_eq_select_row_16 j
  · exact matN_eq_select_row_17 j
  · exact matN_eq_select_row_18 j
  · exact matN_eq_select_row_19 j
  · exact matN_eq_select_row_20 j
  · exact matN_eq_select_row_21 j
  · exact matN_eq_select_row_22 j
  · exact matN_eq_select_row_23 j
  · exact matN_eq_select_row_24 j
  · exact matN_eq_select_row_25 j
  · exact matN_eq_select_row_26 j
  · exact matN_eq_select_row_27 j
  · exact matN_eq_select_row_28 j
  · exact matN_eq_select_row_29 j
  · exact matN_eq_select_row_30 j
  · exact matN_eq_select_row_31 j
  · exact matN_eq_select_row_32 j
  · exact matN_eq_select_row_33 j
  · exact matN_eq_select_row_34 j
  · exact matN_eq_select_row_35 j
  · exact matN_eq_select_row_36 j
  · exact matN_eq_select_row_37 j
  · exact matN_eq_select_row_38 j
  · exact matN_eq_select_row_39 j
  · exact matN_eq_select_row_40 j
  · exact matN_eq_select_row_41 j
  · exact matN_eq_select_row_42 j
  · exact matN_eq_select_row_43 j

/-- The full scaled left-inverse identity `matL * matN = (t³-t) • I₄₄`,
represented pointwise with trailing-zero-insensitive polynomial equality. -/
lemma minor_cert (i j : Fin 44) :
    polyEq ((matMulCP matL matN) i j) (if i = j then q else 0) = true := by
  fin_cases i
  · exact minor_cert_row_0 j
  · exact minor_cert_row_1 j
  · exact minor_cert_row_2 j
  · exact minor_cert_row_3 j
  · exact minor_cert_row_4 j
  · exact minor_cert_row_5 j
  · exact minor_cert_row_6 j
  · exact minor_cert_row_7 j
  · exact minor_cert_row_8 j
  · exact minor_cert_row_9 j
  · exact minor_cert_row_10 j
  · exact minor_cert_row_11 j
  · exact minor_cert_row_12 j
  · exact minor_cert_row_13 j
  · exact minor_cert_row_14 j
  · exact minor_cert_row_15 j
  · exact minor_cert_row_16 j
  · exact minor_cert_row_17 j
  · exact minor_cert_row_18 j
  · exact minor_cert_row_19 j
  · exact minor_cert_row_20 j
  · exact minor_cert_row_21 j
  · exact minor_cert_row_22 j
  · exact minor_cert_row_23 j
  · exact minor_cert_row_24 j
  · exact minor_cert_row_25 j
  · exact minor_cert_row_26 j
  · exact minor_cert_row_27 j
  · exact minor_cert_row_28 j
  · exact minor_cert_row_29 j
  · exact minor_cert_row_30 j
  · exact minor_cert_row_31 j
  · exact minor_cert_row_32 j
  · exact minor_cert_row_33 j
  · exact minor_cert_row_34 j
  · exact minor_cert_row_35 j
  · exact minor_cert_row_36 j
  · exact minor_cert_row_37 j
  · exact minor_cert_row_38 j
  · exact minor_cert_row_39 j
  · exact minor_cert_row_40 j
  · exact minor_cert_row_41 j
  · exact minor_cert_row_42 j
  · exact minor_cert_row_43 j

end Zpd.FzpdM2.Char3Cert

#print axioms Zpd.FzpdM2.Char3Cert.matM_eq_semantic_base
#print axioms Zpd.FzpdM2.Char3Cert.matM_eq_semantic_extra0
#print axioms Zpd.FzpdM2.Char3Cert.matM_eq_semantic_extra1
#print axioms Zpd.FzpdM2.Char3Cert.matN_eq_select
#print axioms Zpd.FzpdM2.Char3Cert.minor_cert
