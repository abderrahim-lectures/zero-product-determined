import Research.Zpd.F2NegTableData1Slice0
import Research.Zpd.F2NegTableData1Slice1
import Research.Zpd.F2NegTableData1Slice2
import Research.Zpd.F2NegTableData1Slice3
import Research.Zpd.F2NegTableData1Slice4
import Research.Zpd.F2NegTableData1Slice5
import Research.Zpd.F2NegTableData1Slice6
import Research.Zpd.F2NegTableData1Slice7
import Research.Zpd.F2NegTableData1Slice8
import Research.Zpd.F2NegTableData1Slice9
import Research.Zpd.F2NegTableData1Slice10
import Research.Zpd.F2NegTableData1Slice11
import Research.Zpd.F2NegTableData1Slice12
import Research.Zpd.F2NegTableData1Slice13
import Research.Zpd.F2NegTableData1Slice14
import Research.Zpd.F2NegTableData1Slice15
import Research.Zpd.FzpdM2TraceZeroMasks

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits

namespace Zpd.FZPDM2.F2NegCert

/-- All sixteen first-matrix slices imply the original packed check. -/
lemma table1_factor : packedCheckT table1.coeff table1.supp table1.factors = true := by
  apply packedCheckT_of_slices
  intro a
  fin_cases a
  · exact table1_factor_0
  · exact table1_factor_1
  · exact table1_factor_2
  · exact table1_factor_3
  · exact table1_factor_4
  · exact table1_factor_5
  · exact table1_factor_6
  · exact table1_factor_7
  · exact table1_factor_8
  · exact table1_factor_9
  · exact table1_factor_10
  · exact table1_factor_11
  · exact table1_factor_12
  · exact table1_factor_13
  · exact table1_factor_14
  · exact table1_factor_15

/-- The four output rows are independent and the witness separates the fifth. -/
lemma table1_test : testCheck table1.toNegData = true := by
  exact of_decide_eq_true rfl

/-- The explicit coefficient decoder for mask `0x6` is not f-ZPD. -/
theorem table1_negative : ¬ IsFZPD4 (coeffOfBits4 (F := ZMod 2) table1.coeff) :=
  not_isFZPD4_of_tableChecks table1 table1_factor table1_test

/-- The canonical trace-mask decoder agrees with `table1.coeff`. -/
lemma mask6_eq_table1 : Zpd.FzpdM2.F2TraceZero.maskCoeff 0x6 =
    coeffOfBits4 (F := ZMod 2) table1.coeff := by
  rw [Zpd.FzpdM2.F2TraceZero.maskCoeff_eq_coeffOfBits4]
  funext j
  fin_cases j <;> rfl

/-- Representative negativity for the recorded mask `0x6`. -/
theorem mask6_negative : ¬ IsFZPD4 (Zpd.FzpdM2.F2TraceZero.maskCoeff 0x6) := by
  rw [mask6_eq_table1]
  exact table1_negative

#print axioms table1_factor
#print axioms table1_test
#print axioms table1_negative
#print axioms mask6_eq_table1
#print axioms mask6_negative

end Zpd.FZPDM2.F2NegCert
