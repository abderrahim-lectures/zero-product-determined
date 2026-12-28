import Research.Zpd.F2V0Neg0C3Slice0
import Research.Zpd.F2V0Neg0C3Slice1
import Research.Zpd.F2V0Neg0C3Slice2
import Research.Zpd.F2V0Neg0C3Slice3
import Research.Zpd.F2V0Neg0C3Slice4
import Research.Zpd.F2V0Neg0C3Slice5
import Research.Zpd.F2V0Neg0C3Slice6
import Research.Zpd.F2V0Neg0C3Slice7
import Research.Zpd.F2V0Neg0C3Data

/-! Sliced projected-zero separator for binary scalar-blind mask `0xc3`. -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F2V0Negative

namespace Zpd.FzpdM2.F2V0Negative.Neg0C3

set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

/-- Every projected zero tuple is checked by total packed arithmetic. -/
lemma restricted_check : restrictedFastCheck maskCode terms = true := by
  apply restrictedFastCheck_of_slices
  intro i
  fin_cases i
  · exact restricted_check_0
  · exact restricted_check_1
  · exact restricted_check_2
  · exact restricted_check_3
  · exact restricted_check_4
  · exact restricted_check_5
  · exact restricted_check_6
  · exact restricted_check_7

/-- The sparse functional is zero-preserving on every input, not just projected ones. -/
lemma terms_zero (x : Fin 4 → M2 (ZMod 2))
    (hx : eval4 (F2TraceZero.maskCoeff 0xc3) x = 0) : wForm terms x = 0 :=
  zeroPreserving_of_restrictedFastCheck mask_memV0 maskCode_cast terms restricted_check x hx

/-- The separator kills all four output-coordinate forms. -/
lemma separator_output (r : Fin 4) :
    ∑ q, separator q * ufBasis (F2TraceZero.maskCoeff 0xc3) r (monomialPoint q) = 0 := by
  simp only [ufBasis_monomial maskCode_cast, separator, evalUCode]
  fin_cases r <;> rfl

/-- The separator does not kill the sparse functional. -/
lemma separator_witness :
    ∑ q, separator q * wForm terms (monomialPoint q) ≠ 0 := by
  simp only [wForm_monomial, separator, evalPhiCode]
  exact of_decide_eq_true rfl

/-- Mask `0xc3` is not `f`-zpd. -/
theorem mask_negative : ¬ IsFZPD4 (F2TraceZero.maskCoeff 0xc3) :=
  not_isFZPD4_of_zeroPreserving_separator terms_zero monomialPoint separator
    separator_output separator_witness

#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.restricted_check
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.separator_output
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.separator_witness
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.mask_negative

end Zpd.FzpdM2.F2V0Negative.Neg0C3
