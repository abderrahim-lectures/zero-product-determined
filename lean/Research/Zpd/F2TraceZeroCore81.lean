import Research.Zpd.F2TraceZeroCore81Assembly
import Research.Zpd.F2TraceZeroCore
import Research.Zpd.FzpdM2ExactCountCertificates

/-! Positivity of one odd-sum binary quartic from its 81-zero core certificate. -/
open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZeroCore

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.F2TraceZero
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- The concrete mask has Hamming weight 13. -/
theorem certMaskWeight : maskWeight certMask = 13 := by
  rfl

/-- The concrete form lies in the nonzero-sum stratum. -/
theorem sum4_certAlpha_ne : sum4 certAlpha ≠ 0 := by
  change sum4 (maskCoeff certMask) ≠ 0
  rw [sum4_maskCoeff, certMaskWeight]
  exact of_decide_eq_true rfl

/-- The 81 independently checked zeros prove binary f-ZPD positivity. -/
theorem isFZPD4_certAlpha : IsFZPD4 certAlpha := by
  exact isFZPD4_of_sum4_ne_of_completion sum4_certAlpha_ne certCompletion

/-- Exact mask-level form of the concrete positivity result. -/
theorem isFZPD4_mask3595ab : IsFZPD4 (maskCoeff 0x3595ab) := by
  exact isFZPD4_certAlpha

/-- Exact mask-level form of the nonzero coefficient sum. -/
theorem sum4_mask3595ab_ne : sum4 (maskCoeff 0x3595ab) ≠ 0 := by
  exact sum4_certAlpha_ne

/-- Positivity transports along the whole corrected `G₄` orbit. -/
theorem isFZPD4_of_certAlpha_eqvGen {β : P4c F2}
    (h : Relation.EqvGen (g4StepPaper F2) certAlpha β) : IsFZPD4 β := by
  exact (Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGen h).mpr
    isFZPD4_certAlpha

/-- Positivity transports to every characteristic-two field. -/
theorem isFZPD4_embedF2_certAlpha.{u} (F : Type u) [Field F] [CharP F 2] :
    IsFZPD4 (embedF2 (F := F) certAlpha) := by
  exact isFZPD4_embedF2_of_sum4_ne_of_completion sum4_certAlpha_ne certCompletion F

#print axioms Zpd.FzpdM2.F2TraceZeroCore.certMaskWeight
#print axioms Zpd.FzpdM2.F2TraceZeroCore.sum4_certAlpha_ne
#print axioms Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_certAlpha
#print axioms Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_mask3595ab
#print axioms Zpd.FzpdM2.F2TraceZeroCore.sum4_mask3595ab_ne
#print axioms Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_of_certAlpha_eqvGen
#print axioms Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_embedF2_certAlpha

end Zpd.FzpdM2.F2TraceZeroCore
