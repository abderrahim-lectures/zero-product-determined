import Research.Zpd.FzpdM2TraceZeroOrbitCore
import Research.Zpd.FzpdM2TraceZeroOrbitRaw
import Research.Zpd.FzpdM2TraceZeroOrbitChunk0
import Research.Zpd.FzpdM2TraceZeroOrbitChunk1
import Research.Zpd.FzpdM2TraceZeroOrbitChunk2
import Research.Zpd.FzpdM2TraceZeroOrbitChunk3
import Research.Zpd.FzpdM2TraceZeroOrbitChunk4
import Research.Zpd.FzpdM2TraceZeroOrbitChunk5
import Research.Zpd.FzpdM2TraceZeroOrbitChunk6
import Research.Zpd.FzpdM2TraceZeroOrbitChunk7
import Research.Zpd.FzpdM2TraceZeroOrbitChunk8
import Research.Zpd.FzpdM2TraceZeroOrbitChunk9

/-!
# The recorded binary masks have pairwise distinct corrected orbits

This assembly turns the ten computational certificates into the exact
`hnodup` premise of `FzpdM2TraceZeroCountBridge`.  The outstanding inputs are
therefore only negativity of the representatives and the exact negative
count, not orbit-distinctness.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZero

open Zpd.FzpdM2

/-- All 467 recorded masks are fixed by the fast canonical-form computation. -/
theorem negativeMasks_canonical_check_fast :
    negativeMasks.all (fun m => decide (explicitCanonicalFast m = m)) = true := by
  simp only [negativeMasks, List.all_append]
  rw [negativeMasksChunk0_canonical_check,
    negativeMasksChunk1_canonical_check,
    negativeMasksChunk2_canonical_check,
    negativeMasksChunk3_canonical_check,
    negativeMasksChunk4_canonical_check,
    negativeMasksChunk5_canonical_check,
    negativeMasksChunk6_canonical_check,
    negativeMasksChunk7_canonical_check,
    negativeMasksChunk8_canonical_check,
    negativeMasksChunk9_canonical_check, Bool.and_true]
  rfl

/-- Every recorded mask is its own explicit affine-orbit minimum. -/
theorem negativeMasks_explicitCanonicalFast {m : Nat} (hm : m ∈ negativeMasks) :
    explicitCanonicalFast m = m := by
  have hdec : decide (explicitCanonicalFast m = m) = true :=
    List.all_eq_true.mp negativeMasks_canonical_check_fast m hm
  exact of_decide_eq_true hdec

/-- The semantic canonical form of every recorded representative is itself. -/
theorem negativeMasks_canonicalMask {m : Nat} (hm : m ∈ negativeMasks) :
    canonicalMask (maskCoeff m) = m := by
  calc
    canonicalMask (maskCoeff m) = explicitCanonical m := canonicalMask_maskCoeff m
    _ = explicitCanonicalFast m := (explicitCanonicalFast_eq m).symm
    _ = m := negativeMasks_explicitCanonicalFast hm

/-- The exact quotient-`Nodup` premise required by the count bridge. -/
theorem negativeMasks_quotient_nodup :
    (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup := by
  apply negativeMasks_nodup_raw.map_on
  intro m hm n hn hquot
  have hc := canonicalMask_eq_of_quotient_eq hquot
  rw [negativeMasks_canonicalMask hm, negativeMasks_canonicalMask hn] at hc
  exact hc

/-- `thm:f2-trace-zero` now needs only representative negativity and the exact
binary negative count; orbit-distinctness is proved above. -/
theorem statement_f2_trace_zero_of_count_467_of_negative
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467) :
    Statement_f2_trace_zero := by
  exact statement_f2_trace_zero_of_count_467 hneg negativeMasks_quotient_nodup hcount

/-- The trace-extension corollary has the same two remaining inputs. -/
theorem statement_f2_trace_extension_of_count_467_of_negative.{u}
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467) :
    Statement_f2_trace_extension.{u} := by
  exact statement_f2_trace_extension_of_count_467 hneg negativeMasks_quotient_nodup hcount

end Zpd.FzpdM2.F2TraceZero
