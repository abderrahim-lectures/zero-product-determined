import Research.Zpd.F2CoreCompletionEquivalence
import Research.Zpd.F2UniversalCoreMask7
import Research.Zpd.F2TraceZeroCore81

/-!
# Orbit transport of odd-sum core completions

The core reduction and positivity invariance transport a completion along the
whole corrected `G₄` relation.  The preceding semantic-to-explicit extraction
then returns an actual `CoreCompletion`, including for reversal and the
`s₄` shift.  The two existing sliced certificates supply concrete instances.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

namespace Zpd.FzpdM2.F2CoreTransport

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.F2UniversalCore
open Zpd.FzpdM2.F2TraceZeroCore

local notation "F2" => ZMod 2

/-- An odd-sum 81-row completion transports along every corrected `G₄` orbit. -/
theorem nonempty_coreCompletion_of_eqvGen {α β : P4c F2}
    (h : Relation.EqvGen (g4StepPaper F2) α β)
    (hS : sum4 α ≠ 0) (hC : Nonempty (CoreCompletion α)) :
    Nonempty (CoreCompletion β) := by
  have hSβ : sum4 β ≠ 0 := by
    intro hzero
    apply hS
    exact (Zpd.FzpdM2.ExactCountCertificate.sum4_eq_zero_iff_of_eqvGen h).mp hzero
  obtain ⟨C⟩ := hC
  have hposα : IsFZPD4 α := isFZPD4_of_sum4_ne_of_completion hS C
  have hposβ : IsFZPD4 β :=
    (Zpd.FzpdM2.ExactCountCertificate.isFZPD4_iff_of_eqvGen h).mpr hposα
  apply nonempty_coreCompletion_of_core
  exact (Zpd.FzpdM2.Final.paper_thm_core_reduction (F := F2) β hSβ).mp hposβ

/-- Odd-sum completions on orbit representatives prove the full completion family. -/
theorem oddSumCoreCertificates_of_orbit_representatives
    (h : ∀ α : P4c F2, sum4 α ≠ 0 →
      ∃ β : P4c F2, sum4 β ≠ 0 ∧ Nonempty (CoreCompletion β) ∧
        Relation.EqvGen (g4StepPaper F2) β α) :
    OddSumCoreCertificates := by
  intro α hS
  obtain ⟨β, hSβ, hC, hrel⟩ := h α hS
  exact nonempty_coreCompletion_of_eqvGen hrel hSβ hC

/-- The source trace-zero statement is equivalent to its explicit completion family. -/
theorem statement_f2_trace_zero_iff_oddSumCoreCertificates :
    Statement_f2_trace_zero ↔ OddSumCoreCertificates := by
  constructor
  · intro h
    apply oddSumCoreCertificates_iff_positive.mpr
    intro α hS
    by_contra hneg
    exact hS (h α hneg)
  · exact statement_f2_trace_zero_of_oddSumCoreCertificates

/-- The existing mask-`0x7` completion transports to every member of its orbit. -/
theorem nonempty_coreCompletion_mask7_eqvGen {β : P4c F2}
    (h : Relation.EqvGen (g4StepPaper F2) (F2TraceZero.maskCoeff 0x7) β) :
    Nonempty (CoreCompletion β) := by
  exact nonempty_coreCompletion_of_eqvGen h
    Zpd.FzpdM2.F2UniversalCore.Mask7.sum4_mask7_ne
    ⟨Zpd.FzpdM2.F2UniversalCore.Mask7.coreCompletion⟩

/-- The existing weight-13 completion transports to every member of its orbit. -/
theorem nonempty_coreCompletion_certAlpha_eqvGen {β : P4c F2}
    (h : Relation.EqvGen (g4StepPaper F2) certAlpha β) :
    Nonempty (CoreCompletion β) := by
  exact nonempty_coreCompletion_of_eqvGen h sum4_certAlpha_ne ⟨certCompletion⟩

/-- The weight-13 mask itself has an explicit completion, without an orbit premise. -/
theorem nonempty_coreCompletion_mask3595ab :
    Nonempty (CoreCompletion (F2TraceZero.maskCoeff 0x3595ab)) := by
  exact ⟨certCompletion⟩

end Zpd.FzpdM2.F2CoreTransport
