import Research.Zpd.Support4Example
import Research.Zpd.FzpdM2Sum4Audit

/-!
# The support-`{0,1,2,3}` canonical orbit

The checked positive example has nonzero coefficient sum, hence lies outside
`V₀`.  Corrected-orbit invariance transports its positivity to the chosen
`Quotient.out` representative of the same restricted orbit.  Thus one entry of
`Support4CanonicalOrbit.canonicalReps` is discharged unconditionally.  The
final conditional theorem records the exact remaining gap: positivity on every
other restricted orbit.  It does not assert the full support-four statement.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open scoped BigOperators
open Zpd Zpd.FzpdM2

namespace Zpd.FzpdM2.Sparse4

local notation "F3" => ZMod 3

/-- The checked support-four example is not scalar-blind. -/
theorem not_memV0_alpha0123 : ¬ MemV0 F3 alpha0123 := by
  intro hV
  have hz := Sum4Audit.sum4_eq_zero_of_memV0 alpha0123 hV
  exact sum4_alpha0123_ne hz

/-- The example as a point of the restricted non-`V₀` support-four stratum. -/
def alpha0123NonV0 : NonV0Support4 :=
  ⟨alpha0123, supportSize4_alpha0123, not_memV0_alpha0123⟩

/-- Its restricted corrected-orbit index. -/
def alpha0123Orbit : NonV0Orbit :=
  Quotient.mk nonV0Setoid alpha0123NonV0

/-- Positivity of the canonical representative of the example's orbit. -/
theorem isFZPD4_canonicalRep_alpha0123Orbit :
    IsFZPD4 (canonicalRep alpha0123Orbit) := by
  have hrel := paperRelation_canonicalRep alpha0123NonV0
  exact (ExactCountCertificate.isFZPD4_iff_of_eqvGen hrel).mpr isFZPD4_alpha0123

/-- The exact remaining semantic input after the checked orbit is removed. -/
def RemainingPositiveOutside0123 : Prop :=
  ∀ x : NonV0Orbit, x ≠ alpha0123Orbit → IsFZPD4 (canonicalRep x)

/-- If every other canonical representative is positive, the full paper
statement follows.  The premise is explicit and is not proved here. -/
theorem statement_support4_f3_of_remainingPositiveOutside0123
    (hpos : RemainingPositiveOutside0123) : Statement_support4_f3 := by
  apply statement_support4_f3_of_positiveList_canonicalReps
  intro β hβ
  rw [canonicalReps, List.mem_map] at hβ
  obtain ⟨x, _hx, rfl⟩ := hβ
  by_cases hx : x = alpha0123Orbit
  · subst x
    exact isFZPD4_canonicalRep_alpha0123Orbit
  · exact hpos x hx

#print axioms Zpd.FzpdM2.Sparse4.not_memV0_alpha0123
#print axioms Zpd.FzpdM2.Sparse4.alpha0123NonV0
#print axioms Zpd.FzpdM2.Sparse4.alpha0123Orbit
#print axioms Zpd.FzpdM2.Sparse4.isFZPD4_canonicalRep_alpha0123Orbit
#print axioms Zpd.FzpdM2.Sparse4.RemainingPositiveOutside0123
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_remainingPositiveOutside0123

end Zpd.FzpdM2.Sparse4
