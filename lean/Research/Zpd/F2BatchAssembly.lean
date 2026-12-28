import Research.Zpd.F2BatchWideSemantics
import Research.Zpd.F2BatchSmallChecks
import Research.Zpd.FzpdM2TraceZeroOrbitDistinct

/-!
# Exact residual interface for the recorded binary negative masks

The computational row-factor premise is kept explicit.  Every other input is
proved: coefficient decoding, sparse-support independence tests, the semantic
zero-preservation bridge, and the previously canonical orbit-distinctness.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2.F2NegCert
open Zpd.FzpdM2.F2TraceZero

/-- Every packed coefficient vector is bounded by the lane width. -/
theorem allCoefficients_bound : ∀ j, allCoefficients j < 2 ^ laneCount := by
  intro j
  fin_cases j <;> exact of_decide_eq_true rfl

/-- The coefficient decoder of one packed lane is the recorded binary mask. -/
theorem allData_coeff_semantic (i : Fin laneCount) :
    coeffOfBits4 (F := ZMod 2) (allData i.val).coeff = maskCoeff (recordedMask i) := by
  rw [maskCoeff_eq_coeffOfBits4]
  apply congrArg (coeffOfBits4 (F := ZMod 2))
  change laneCoeff allCoefficients i.val = fun j => (recordedMask i).testBit j.val
  exact laneCoefficients_spec i

/-- Once the single parallel row-factor computation is supplied, every
recorded representative is negative.  This premise is not asserted here. -/
theorem all_recorded_negative_of_wideFactor
    (hfactor : batchFactorCheckWide laneCount allCoefficients allSupports = true) :
    ∀ i : Fin laneCount, ¬ IsFZPD4 (maskCoeff (recordedMask i)) := by
  intro i
  have hn : ¬ IsFZPD4 (coeffOfBits4 (F := ZMod 2) (allData i.val).coeff) :=
    not_isFZPD4_of_batchWideChecks (allData i.val) laneCount allCoefficients
      allCoefficients_bound allSupports i.val i.isLt rfl rfl hfactor (allData_test_spec i)
  rw [allData_coeff_semantic] at hn
  exact hn

/-- The same single computation gives the representative-negativity premise
used by the canonical trace-zero count bridge. -/
theorem negativeMasks_negative_of_wideFactor
    (hfactor : batchFactorCheckWide laneCount allCoefficients allSupports = true) :
    ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m) := by
  intro m hm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  exact all_recorded_negative_of_wideFactor hfactor i

/-- Exact residual reduction: only the wide row-factor equality and the binary
negative-orbit count remain.  Neither numerical premise is hidden or asserted. -/
theorem statement_f2_trace_zero_of_wideFactor_and_count
    (hfactor : batchFactorCheckWide laneCount allCoefficients allSupports = true)
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467) : Statement_f2_trace_zero := by
  exact statement_f2_trace_zero_of_count_467_of_negative
    (negativeMasks_negative_of_wideFactor hfactor) hcount

#print axioms allCoefficients_bound
#print axioms allData_coeff_semantic
#print axioms all_recorded_negative_of_wideFactor
#print axioms negativeMasks_negative_of_wideFactor
#print axioms statement_f2_trace_zero_of_wideFactor_and_count

end Zpd.FZPDM2.F2NegCert
