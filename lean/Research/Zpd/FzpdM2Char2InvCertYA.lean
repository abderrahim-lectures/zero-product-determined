import Research.Zpd.FzpdM2Char2InvCertYA0
import Research.Zpd.FzpdM2Char2InvCertYA1
import Research.Zpd.FzpdM2Char2InvCertYA2
import Research.Zpd.FzpdM2Char2InvCertYA3
import Research.Zpd.FzpdM2Char2InvCertYA4
import Research.Zpd.FzpdM2Char2InvCertYA5
import Research.Zpd.FzpdM2Char2InvCertYA6
import Research.Zpd.FzpdM2Char2InvCertYA7

open scoped BigOperators
open Matrix Module
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Char2Invariant
open Zpd Zpd.FzpdM2 Zpd.FzpdM2.WordSpace Zpd.FzpdM2.WordSpaceData

/-- The complementary projection factors through the universal-zero rows. -/
theorem uzCert_YA : 1 - uzCert.B * uzCert.C = uzCert.Y * uzA := by
  ext i j
  fin_cases i
  · exact uzCert_YA_row_0 j
  · exact uzCert_YA_row_1 j
  · exact uzCert_YA_row_2 j
  · exact uzCert_YA_row_3 j
  · exact uzCert_YA_row_4 j
  · exact uzCert_YA_row_5 j
  · exact uzCert_YA_row_6 j
  · exact uzCert_YA_row_7 j
  · exact uzCert_YA_row_8 j
  · exact uzCert_YA_row_9 j
  · exact uzCert_YA_row_10 j
  · exact uzCert_YA_row_11 j
  · exact uzCert_YA_row_12 j
  · exact uzCert_YA_row_13 j
  · exact uzCert_YA_row_14 j
  · exact uzCert_YA_row_15 j
  · exact uzCert_YA_row_16 j
  · exact uzCert_YA_row_17 j
  · exact uzCert_YA_row_18 j
  · exact uzCert_YA_row_19 j
  · exact uzCert_YA_row_20 j
  · exact uzCert_YA_row_21 j
  · exact uzCert_YA_row_22 j
  · exact uzCert_YA_row_23 j
  · exact uzCert_YA_row_24 j
  · exact uzCert_YA_row_25 j
  · exact uzCert_YA_row_26 j
  · exact uzCert_YA_row_27 j
  · exact uzCert_YA_row_28 j
  · exact uzCert_YA_row_29 j
  · exact uzCert_YA_row_30 j
  · exact uzCert_YA_row_31 j
  · exact uzCert_YA_row_32 j
  · exact uzCert_YA_row_33 j
  · exact uzCert_YA_row_34 j
  · exact uzCert_YA_row_35 j
  · exact uzCert_YA_row_36 j
  · exact uzCert_YA_row_37 j
  · exact uzCert_YA_row_38 j
  · exact uzCert_YA_row_39 j
  · exact uzCert_YA_row_40 j
  · exact uzCert_YA_row_41 j
  · exact uzCert_YA_row_42 j
  · exact uzCert_YA_row_43 j
  · exact uzCert_YA_row_44 j
  · exact uzCert_YA_row_45 j
  · exact uzCert_YA_row_46 j
  · exact uzCert_YA_row_47 j
  · exact uzCert_YA_row_48 j
  · exact uzCert_YA_row_49 j
  · exact uzCert_YA_row_50 j
  · exact uzCert_YA_row_51 j
  · exact uzCert_YA_row_52 j
  · exact uzCert_YA_row_53 j
  · exact uzCert_YA_row_54 j
  · exact uzCert_YA_row_55 j
  · exact uzCert_YA_row_56 j
  · exact uzCert_YA_row_57 j
  · exact uzCert_YA_row_58 j
  · exact uzCert_YA_row_59 j
  · exact uzCert_YA_row_60 j
  · exact uzCert_YA_row_61 j
  · exact uzCert_YA_row_62 j
  · exact uzCert_YA_row_63 j

end Zpd.FzpdM2.Char2Invariant
