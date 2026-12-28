import Research.Zpd.F2BatchData

/-! Cheap coding and independence checks for the complete packed family. -/

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FZPDM2.F2NegCert
open Zpd.FzpdM2.F2TraceZero

/-- The recorded mask at a finite lane index. -/
def recordedMask (i : Fin laneCount) : Nat := negativeMasks.get i

/-- Every lane decodes to the corresponding canonical mask. -/
theorem allCoefficients_check :
    allFin laneCount (fun i => decide (laneCoeff allCoefficients i.val =
      fun j => (recordedMask i).testBit j.val)) = true := by
  exact of_decide_eq_true rfl

/-- Pointwise form of the coefficient coding certificate. -/
theorem laneCoefficients_spec (i : Fin laneCount) :
    laneCoeff allCoefficients i.val = fun j => (recordedMask i).testBit j.val := by
  exact of_decide_eq_true (allFin_spec allCoefficients_check i)

/-- All 467 small independence/evaluation-relation tests. -/
theorem allData_test : allFin laneCount (fun i => testCheck (allData i.val)) = true := by
  exact of_decide_eq_true rfl

/-- Pointwise form of the small independence/evaluation certificate. -/
theorem allData_test_spec (i : Fin laneCount) : testCheck (allData i.val) = true := by
  exact allFin_spec allData_test i

#print axioms recordedMask
#print axioms allCoefficients_check
#print axioms laneCoefficients_spec
#print axioms allData_test
#print axioms allData_test_spec

end Zpd.FZPDM2.F2NegCert
