import Research.Zpd.V0F3Neg000Count
import Research.Zpd.V0F3Neg023Count

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3
open Zpd.FzpdM2.ExactCountCertificate

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023

local notation "F3" => ZMod 3

/-- No scaled word symmetry sends normalized representative 0 to representative 23. -/
lemma normalized_ne_023_000 (i : Fin 96) :
    hOf96 i • normX Cert000.v000 Cert000.v000_nonline ≠ normX v023 v023_nonline := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- The corrected scalar-blind orbits of representatives 23 and 0 are distinct. -/
lemma quotient_ne_023_000 :
    Quotient.mk (g4OrbitSetoidV0Paper F3) v023 ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3) Cert000.v000 := by
  intro hq
  have hrel : Relation.EqvGen (g4StepV0Paper F3) v023 Cert000.v000 := by
    change (g4OrbitSetoidV0Paper F3).r _ _
    exact Quotient.exact hq
  have horbit := eqvGen_orbit hrel v023_nonline Cert000.v000_nonline
  rcases MulAction.mem_orbit_iff.mp horbit with ⟨h, hh⟩
  rcases h96Equiv.surjective h with ⟨i, hi⟩
  rw [← hi] at hh
  exact normalized_ne_023_000 i hh

/-- The negative orbit of representative 23 differs from that of representative 0. -/
lemma negativeOrbit_ne_023_000 : negativeOrbit ≠ Cert000.negativeOrbit := by
  intro h
  exact quotient_ne_023_000 (congrArg Subtype.val h)

/-- The three certified negative corrected orbits form a duplicate-free list. -/
lemma negativeOrbitsThree_nodup :
    [negativeOrbit, Cert000.negativeOrbit, Cert068.negativeOrbit].Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    rcases List.mem_cons.mp hm with h0 | h68
    · exact negativeOrbit_ne_023_000 h0
    · exact negativeOrbit_ne (List.mem_singleton.mp h68)
  · apply List.nodup_cons.mpr
    constructor
    · intro hm
      exact Cert000.negativeOrbit_ne (List.mem_singleton.mp hm)
    · exact List.nodup_singleton _

/-- At least three corrected scalar-blind orbits over `ZMod 3` are negative. -/
theorem three_le_v0NegOrbitCountPaper : 3 ≤ v0NegOrbitCountPaper F3 := by
  have h := length_le_v0NegOrbitCountPaper_of_nodup
    [negativeOrbit, Cert000.negativeOrbit, Cert068.negativeOrbit] negativeOrbitsThree_nodup
  exact h

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023

#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023.normalized_ne_023_000
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023.quotient_ne_023_000
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023.negativeOrbit_ne_023_000
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023.negativeOrbitsThree_nodup
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023.three_le_v0NegOrbitCountPaper
