import Research.Zpd.AffineRankMonomialS0MaskFinal
import Research.Zpd.AffineRankMonomialS0BridgeExplicit

/-!
# Closed `s = 0` stratum over `F₂`

Combines the LRAT-checked mask-level theorem (`S0Mask.mask_exists_not_true`)
with the explicit 155-subspace dual bridge (`S0Bridge`) to obtain
`NoAffinePlaneCover`, `KSpaceExclusion0`, `StratumExclusion 0` and
`PaperPropS0Statement`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ZpdAffineRank
namespace Monomial

open ZpdAffineRank.Monomial.S0Finite

/-- The mask-level theorem in the shape expected by the bridge. -/
theorem maskTheorem_proved : S0Bridge.MaskTheorem := by
  intro a b c d halt hblt hclt hdlt ha0 hb0 hc0 hd0 hsum
  obtain ⟨i, hi, h1, h2, h3, h4⟩ :=
    S0Mask.mask_exists_not_true a b c d ha0 halt hb0 hblt hc0 hclt hd0 hdlt hsum
  exact ⟨i, hi, h1, h2, h3, h4⟩

theorem noAffinePlaneCover_proved : NoAffinePlaneCover :=
  S0Bridge.noAffinePlaneCover_of_maskTheorem maskTheorem_proved

theorem noAffinePlaneCoverStatement_proved : NoAffinePlaneCoverStatement :=
  S0Bridge.noAffinePlaneCoverStatement_of_maskTheorem maskTheorem_proved

theorem kspaceExclusion0_proved : KSpaceExclusion0 :=
  S0Bridge.kspaceExclusion0_of_maskTheorem maskTheorem_proved

theorem stratumExclusion_zero_proved : StratumExclusion 0 :=
  stratumExclusion_zero_of_kspaceExclusion0 kspaceExclusion0_proved

theorem paper_prop_s0_proved : PaperPropS0Statement :=
  S0Bridge.paper_prop_s0_of_maskTheorem maskTheorem_proved

theorem paper_prop_s0_fibre_proved : FibreStratumExclusion 0 :=
  (stratumExclusion_iff_fibre 0).mp stratumExclusion_zero_proved

end Monomial
end ZpdAffineRank
