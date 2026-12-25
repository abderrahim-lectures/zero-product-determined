import Research.Zpd.AffineRankN11S2Algebra
import Research.Zpd.AffineRankN11S2PairCoverProof

/-!
# Finite `s = 2` exclusion from the seven pair-cover certificates

This module instantiates the seven slice certificates of
`AffineRankN11S2PairCoverData` and applies the semantic proof
`S2PairCover.no_pairSpaceCover_of_inThree` to discharge
`S2PairSpaceExclusion`, the finite input of the `s = 2` algebraic reduction.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace N11

open S2PairCover
open N11PairCover

/-- Certificate for the slice `coeff = 1` (c₁₄). -/
def sliceCert1 : SliceCert where
  coeff := slice1Coeff
  codes := slice1Codes
  colMasks := slice1ColMasks
  rowMasks := slice1RowMasks
  certs := slice1Certs
  certs_codes := slice1Certs_codes
  data_ok := slice1Data_ok
  masks_ok := slice1MaskTables_ok
  col_ok := slice1Col_ok
  row_ok := slice1Row_ok
  joint_ok := slice1Joint_ok

/-- Certificate for the slice `coeff = 2` (c₃₄). -/
def sliceCert2 : SliceCert where
  coeff := slice0Coeff
  codes := slice0Codes
  colMasks := slice0ColMasks
  rowMasks := slice0RowMasks
  certs := slice0Certs
  certs_codes := slice0Certs_codes
  data_ok := slice0Data_ok
  masks_ok := slice0MaskTables_ok
  col_ok := slice0Col_ok
  row_ok := slice0Row_ok
  joint_ok := slice0Joint_ok

/-- Certificate for the slice `coeff = 3` (c₁₄ + c₃₄). -/
def sliceCert3 : SliceCert where
  coeff := slice2Coeff
  codes := slice2Codes
  colMasks := slice2ColMasks
  rowMasks := slice2RowMasks
  certs := slice2Certs
  certs_codes := slice2Certs_codes
  data_ok := slice2Data_ok
  masks_ok := slice2MaskTables_ok
  col_ok := slice2Col_ok
  row_ok := slice2Row_ok
  joint_ok := slice2Joint_ok

/-- Certificate for the slice `coeff = 4` (c₄₅). -/
def sliceCert4 : SliceCert where
  coeff := slice3Coeff
  codes := slice3Codes
  colMasks := slice3ColMasks
  rowMasks := slice3RowMasks
  certs := slice3Certs
  certs_codes := slice3Certs_codes
  data_ok := slice3Data_ok
  masks_ok := slice3MaskTables_ok
  col_ok := slice3Col_ok
  row_ok := slice3Row_ok
  joint_ok := slice3Joint_ok

/-- Certificate for the slice `coeff = 5` (c₁₄ + c₄₅). -/
def sliceCert5 : SliceCert where
  coeff := slice5Coeff
  codes := slice5Codes
  colMasks := slice5ColMasks
  rowMasks := slice5RowMasks
  certs := slice5Certs
  certs_codes := slice5Certs_codes
  data_ok := slice5Data_ok
  masks_ok := slice5MaskTables_ok
  col_ok := slice5Col_ok
  row_ok := slice5Row_ok
  joint_ok := slice5Joint_ok

/-- Certificate for the slice `coeff = 6` (c₃₄ + c₄₅). -/
def sliceCert6 : SliceCert where
  coeff := slice4Coeff
  codes := slice4Codes
  colMasks := slice4ColMasks
  rowMasks := slice4RowMasks
  certs := slice4Certs
  certs_codes := slice4Certs_codes
  data_ok := slice4Data_ok
  masks_ok := slice4MaskTables_ok
  col_ok := slice4Col_ok
  row_ok := slice4Row_ok
  joint_ok := slice4Joint_ok

/-- Certificate for the slice `coeff = 7` (c₁₄ + c₃₄ + c₄₅). -/
def sliceCert7 : SliceCert where
  coeff := slice6Coeff
  codes := slice6Codes
  colMasks := slice6ColMasks
  rowMasks := slice6RowMasks
  certs := slice6Certs
  certs_codes := slice6Certs_codes
  data_ok := slice6Data_ok
  masks_ok := slice6MaskTables_ok
  col_ok := slice6Col_ok
  row_ok := slice6Row_ok
  joint_ok := slice6Joint_ok

/-- The family of seven certificates indexed by the nonzero three-bit code. -/
def sliceCertFor : Nat → SliceCert
  | 1 => sliceCert1
  | 2 => sliceCert2
  | 3 => sliceCert3
  | 4 => sliceCert4
  | 5 => sliceCert5
  | 6 => sliceCert6
  | 7 => sliceCert7
  | _ => sliceCert2

/-- Each nonzero code in `{1,…,7}` matches its slice coefficient. -/
lemma sliceCertFor_coeff (k : Nat) (hk0 : k ≠ 0) (hk8 : k < 8) :
    (sliceCertFor k).coeff = k := by
  interval_cases k <;> first | rfl | exact (hk0 rfl).elim

/-- The finite pair-space exclusion is proved unconditionally by the seven
certificates. -/
theorem s2PairSpaceExclusion_proved : S2PairSpaceExclusion := by
  rintro φ hφne hInN ⟨Q, hQ, hcover⟩
  have hInThree : InThree φ := hInN
  have hcoverC : PairSpaceCoversC Q φ := hcover
  exact no_pairSpaceCover_of_inThree sliceCertFor sliceCertFor_coeff
    φ hInThree hφne Q hQ hcoverC

/-- Paper Proposition `prop:no-s2` follows from the exception table. -/
theorem prop_no_s2_of_lem_exceptions (hexc : lem_exceptions) : prop_no_s2 :=
  prop_no_s2_of_finiteInputs hexc s2PairSpaceExclusion_proved

end N11
end ZpdAffineRank
