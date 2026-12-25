import Research.Zpd.FzpdM2OrbitGF4

/-!
# Proposition `prop:orbit-deg3`

The Burnside-style computation in `FzpdM2OrbitGF4` (with
`FzpdM2OrbitInfrastructure`, `FzpdM2OrbitBridge`, `FzpdM2OrbitFormula` and
`FzpdM2OrbitPrimeCounts`) yields the four corrected projective `G_3`-orbit
counts for `F₂`, `F₃`, `F₄` and `F₅`.  This wrapper assembles the exact ledger
statement `Statement_orbit_deg3_fixed`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2

/-- `prop:orbit-deg3` with the corrected `G_3` action and projective counts:
`12`, `51`, `145`, `388` orbits over `F₂`, `F₃`, `F₄`, `F₅`. -/
theorem paper_prop_orbit_deg3 : Statement_orbit_deg3_fixed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Zpd.FZPDM2.OrbitDeg3.count_zmod2
  · exact Zpd.FZPDM2.OrbitDeg3.count_zmod3
  · exact Zpd.FZPDM2.OrbitDeg3.count_gf4
  · exact Zpd.FZPDM2.OrbitDeg3.count_zmod5

end Zpd.FzpdM2
