import Research.Zpd.F4Lift1EBinarySlice0
import Research.Zpd.F4Lift1EBinarySlice1
import Research.Zpd.F4Lift1EBinarySlice2
import Research.Zpd.F4Lift1EBinarySlice3
import Research.Zpd.F4Lift1EBinarySlice4
import Research.Zpd.F4Lift1EBinarySlice5
import Research.Zpd.F4Lift1EBinarySlice6
import Research.Zpd.F4Lift1EBinarySlice7
import Research.Zpd.F4Lift1EBinarySlice8
import Research.Zpd.F4Lift1EBinarySlice9
import Research.Zpd.F4Lift1EBinarySlice10
import Research.Zpd.F4Lift1EBinarySlice11
import Research.Zpd.F4Lift1EBinarySlice12
import Research.Zpd.F4Lift1EBinarySlice13
import Research.Zpd.F4Lift1EBinarySlice14
import Research.Zpd.F4Lift1EBinarySlice15

set_option maxHeartbeats 800000
set_option maxRecDepth 1000000

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits

namespace Zpd.FZPDM2.F2NegCert

/-- The sixteen checked slices recombine into the complete row-factor proof. -/
lemma table1E_factor : packedCheckT table1E.coeff table1E.supp table1E.factors = true := by
  apply packedCheckT_of_slices
  intro a
  fin_cases a
  · exact table1E_factor_0
  · exact table1E_factor_1
  · exact table1E_factor_2
  · exact table1E_factor_3
  · exact table1E_factor_4
  · exact table1E_factor_5
  · exact table1E_factor_6
  · exact table1E_factor_7
  · exact table1E_factor_8
  · exact table1E_factor_9
  · exact table1E_factor_10
  · exact table1E_factor_11
  · exact table1E_factor_12
  · exact table1E_factor_13
  · exact table1E_factor_14
  · exact table1E_factor_15

/-- The four output rows are independent and the witness separates the fifth. -/
lemma table1E_test : testCheck table1E.toNegData = true := by
  exact of_decide_eq_true rfl

/-- The explicit coefficient decoder for mask `0x1e` is not f-ZPD. -/
theorem table1E_negative : ¬ IsFZPD4 (coeffOfBits4 (F := ZMod 2) table1E.coeff) :=
  not_isFZPD4_of_tableChecks table1E table1E_factor table1E_test

/-- The canonical trace-mask decoder agrees with `table1E.coeff`. -/
lemma mask1E_eq_table1E : Zpd.FzpdM2.F2TraceZero.maskCoeff 0x1e =
    coeffOfBits4 (F := ZMod 2) table1E.coeff := by
  rw [Zpd.FzpdM2.F2TraceZero.maskCoeff_eq_coeffOfBits4]
  funext j
  fin_cases j <;> rfl

/-- Representative negativity for the recorded mask `0x1e`. -/
theorem mask1E_negative : ¬ IsFZPD4 (Zpd.FzpdM2.F2TraceZero.maskCoeff 0x1e) := by
  rw [mask1E_eq_table1E]
  exact table1E_negative

end Zpd.FZPDM2.F2NegCert
