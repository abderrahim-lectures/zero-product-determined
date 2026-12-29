import Research.Zpd.F2UniversalCoreCompletion
import Research.Zpd.FzpdM2RemainingFinal
import Research.Zpd.FzpdM2TraceExtension

/-!
# Trace-zero from independently checked odd-sum core certificates

For a nonzero coefficient sum, the proved core reduction turns an 81-zero
`CoreCompletion` into positivity.  Thus trace-zero needs only one such
certificate for each odd-sum binary form; neither the 467 negative masks nor
an exact negative-orbit count occurs in this interface.
-/

open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZeroCore

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- An independently checked core completion proves positivity on the
nonzero-sum stratum. -/
theorem isFZPD4_of_sum4_ne_of_completion {α : P4c F2}
    (hS : sum4 α ≠ 0) (C : CoreCompletion α) : IsFZPD4 α := by
  have hcore : CoreLemma4 α := coreLemma4_of_completion α C
  exact (Zpd.FzpdM2.Final.paper_thm_core_reduction (F := F2) α hS).mpr hcore

/-- A core completion also gives positivity after base change to every
characteristic-two field. -/
theorem isFZPD4_embedF2_of_sum4_ne_of_completion.{u} {α : P4c F2}
    (hS : sum4 α ≠ 0) (C : CoreCompletion α)
    (F : Type u) [Field F] [CharP F 2] : IsFZPD4 (embedF2 (F := F) α) := by
  have hpos : IsFZPD4 α := isFZPD4_of_sum4_ne_of_completion hS C
  have hgen : IsFZPDGen (coeffP4 α) :=
    (isFZPD4_iff_isFZPDGen_coeffP4 α).mp hpos
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hmono : IsFZPDGen
      (fun σ : Equiv.Perm (Fin 4) => algebraMap (ZMod 2) F (coeffP4 α σ)) :=
    Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof
      (ZMod 2) F 4 (coeffP4 α) hgen
  have hcoeff : (fun σ : Equiv.Perm (Fin 4) =>
      algebraMap (ZMod 2) F (coeffP4 α σ)) = coeffP4 (embedF2 (F := F) α) := by
    funext σ
    exact algebraMap_coeffP4_eq_embedF2 (F := F) α σ
  rw [hcoeff] at hmono
  exact (isFZPD4_iff_isFZPDGen_coeffP4 (embedF2 (F := F) α)).mpr hmono

/-- The exact semantic certificate family needed for `thm:f2-trace-zero`.
Each certificate may be generated and kernel-checked independently. -/
def OddSumCoreCertificates : Prop :=
  ∀ α : P4c F2, sum4 α ≠ 0 → Nonempty (CoreCompletion α)

/-- Odd-sum core certificates prove the exact source trace-zero statement. -/
theorem statement_f2_trace_zero_of_oddSumCoreCertificates
    (h : OddSumCoreCertificates) : Statement_f2_trace_zero := by
  intro α hneg
  by_contra hS
  apply hneg
  obtain ⟨C⟩ := h α hS
  exact isFZPD4_of_sum4_ne_of_completion hS C

/-- The same certificate family also proves the characteristic-two extension. -/
theorem statement_f2_trace_extension_of_oddSumCoreCertificates.{u}
    (h : OddSumCoreCertificates) : Statement_f2_trace_extension.{u} := by
  exact Zpd.FzpdM2.paper_cor_f2_trace_extension_of_f2_trace_zero
    (statement_f2_trace_zero_of_oddSumCoreCertificates h)

#print axioms Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_of_sum4_ne_of_completion
#print axioms Zpd.FzpdM2.F2TraceZeroCore.isFZPD4_embedF2_of_sum4_ne_of_completion
#print axioms Zpd.FzpdM2.F2TraceZeroCore.OddSumCoreCertificates
#print axioms Zpd.FzpdM2.F2TraceZeroCore.statement_f2_trace_zero_of_oddSumCoreCertificates
#print axioms Zpd.FzpdM2.F2TraceZeroCore.statement_f2_trace_extension_of_oddSumCoreCertificates

end Zpd.FzpdM2.F2TraceZeroCore
