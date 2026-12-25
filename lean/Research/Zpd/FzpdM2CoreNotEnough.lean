import Research.Zpd.FzpdM2CoreLem
import Research.Zpd.FzpdM2CoreWitness

/-!
# Proposition `prop:core-not-enough`

This wrapper combines the two compiled halves of the proof for the explicit
binary quartic form `coreNotEnoughCoeff (ZMod 2)`:

* `FzpdM2CoreLem` proves the core condition `CoreLemma4`;
* `FzpdM2CoreWitness` proves that the coefficient sum vanishes and constructs
  a zero-preserving functional `coreWitness` that does not factor through the
  form.

Together they establish `Statement_core_not_enough`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

/-- `prop:core-not-enough`: a binary quartic form with zero coefficient sum
and full core span can still fail to be `f`-zpd. -/
theorem paper_prop_core_not_enough : Statement_core_not_enough := by
  refine ⟨Zpd.FzpdM2.CoreNotEnoughProto2.sum4_core,
    Zpd.FzpdM2.CoreNotEnough.coreLemma4_coreNotEnough,
    Zpd.FzpdM2.CoreNotEnoughProto2.core_not_isFZPD4⟩

end Zpd.FzpdM2
