import Research.Zpd.F2TraceZeroCore
import Research.Zpd.FzpdM2Sum4Audit
import Research.Zpd.F4LiftRescuedTransport

/-!
# Exact interface audit for binary trace-zero and its extension

The printed corollary `cor:f2-trace-extension` is not a weaker numerical gap
than `thm:f2-trace-zero`: specializing its universally quantified field to
`ZMod 2` recovers the binary theorem.  Both statements are also equivalent to
positivity, and to the core condition, on the nonzero-coefficient-sum stratum.
The `OddSumCoreCertificates` interface is a sufficient certificate route to
this same gap; no count or hidden existence premise occurs in these
equivalences.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.TraceInterfaceAudit

open Zpd Zpd.FzpdM2

local notation "F2" => ZMod 2

/-- Boolean embedding of binary coefficients into `ZMod 2` is the identity. -/
lemma embedF2_zmod2 (α : P4c F2) : embedF2 (F := F2) α = α := by
  funext j
  change (if α j = 0 then 0 else 1) = α j
  rcases zmod2_eq_zero_or_one (α j) with hj | hj
  · rw [hj]
    rfl
  · rw [hj]
    have hne : (1 : F2) ≠ 0 := one_ne_zero
    simp only [hne, ite_false]

/-- The extension statement specialized to a universe-lifted binary field,
then transported along `ULift.ringEquiv`, proves the source trace-zero
statement. -/
theorem statement_f2_trace_zero_of_f2_trace_extension.{u}
    (h : Statement_f2_trace_extension.{u}) : Statement_f2_trace_zero := by
  intro α hneg
  by_contra hS
  apply hneg
  have hposU : IsFZPD4 (embedF2 (F := ULift.{u} F2) α) :=
    h α hS (ULift.{u} F2)
  have hpos : IsFZPD4 (embedF2 (F := F2) α) :=
    (Zpd.FzpdM2.F4LiftCount.isFZPD4_embedF2_iff_of_ringEquiv
      (ULift.ringEquiv : ULift.{u} F2 ≃+* F2) α).mp hposU
  rw [embedF2_zmod2] at hpos
  exact hpos

/-- Trace-zero is literally positivity on the nonzero-sum binary stratum. -/
theorem statement_f2_trace_zero_iff_positive_oddSum :
    Statement_f2_trace_zero ↔
      ∀ α : P4c F2, sum4 α ≠ 0 → IsFZPD4 α := by
  constructor
  · intro h α hS
    by_contra hneg
    exact hS (h α hneg)
  · intro h α hneg
    by_contra hS
    exact hneg (h α hS)

/-- The source extension and trace-zero statements have exactly the same
unproved mathematical content in every field universe. -/
theorem statement_f2_trace_extension_iff_f2_trace_zero.{u} :
    Statement_f2_trace_extension.{u} ↔ Statement_f2_trace_zero := by
  constructor
  · exact statement_f2_trace_zero_of_f2_trace_extension
  · exact paper_cor_f2_trace_extension_of_f2_trace_zero

/-- The extension statement is equivalently odd-sum binary positivity. -/
theorem statement_f2_trace_extension_iff_positive_oddSum.{u} :
    Statement_f2_trace_extension.{u} ↔
      ∀ α : P4c F2, sum4 α ≠ 0 → IsFZPD4 α := by
  exact statement_f2_trace_extension_iff_f2_trace_zero.trans
    statement_f2_trace_zero_iff_positive_oddSum

/-- The extension statement has the same minimal core-condition interface as
trace-zero; no 81-row completion is needed to state this equivalence. -/
theorem statement_f2_trace_extension_iff_core.{u} :
    Statement_f2_trace_extension.{u} ↔
      ∀ α : P4c F2, sum4 α ≠ 0 → CoreLemma4 α := by
  exact statement_f2_trace_extension_iff_f2_trace_zero.trans
    Zpd.FzpdM2.Sum4Audit.statement_f2_trace_zero_iff_core

/-- Independently checked 81-row completions supply the odd-sum positivity
interface above, without any binary negative-orbit count. -/
theorem positive_oddSum_of_oddSumCoreCertificates
    (h : Zpd.FzpdM2.F2TraceZeroCore.OddSumCoreCertificates) :
    ∀ α : P4c F2, sum4 α ≠ 0 → IsFZPD4 α := by
  intro α hS
  obtain ⟨C⟩ := h α hS
  exact Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_of_sum4_ne_of_completion hS C

#print axioms Zpd.FzpdM2.TraceInterfaceAudit.embedF2_zmod2
#print axioms Zpd.FzpdM2.TraceInterfaceAudit.statement_f2_trace_zero_of_f2_trace_extension
#print axioms Zpd.FzpdM2.TraceInterfaceAudit.statement_f2_trace_zero_iff_positive_oddSum
#print axioms Zpd.FzpdM2.TraceInterfaceAudit.statement_f2_trace_extension_iff_f2_trace_zero
#print axioms Zpd.FzpdM2.TraceInterfaceAudit.statement_f2_trace_extension_iff_positive_oddSum
#print axioms Zpd.FzpdM2.TraceInterfaceAudit.statement_f2_trace_extension_iff_core
#print axioms Zpd.FzpdM2.TraceInterfaceAudit.positive_oddSum_of_oddSumCoreCertificates

end Zpd.FzpdM2.TraceInterfaceAudit
