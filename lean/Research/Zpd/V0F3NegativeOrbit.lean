import Research.Zpd.FzpdM2ExactCountCertificates
import Research.Zpd.FzpdM2V0F3Enum

/-! # Shared connectors for certified negative scalar-blind orbits over F₃

The semantic orbit package and the quotient-distinctness argument are kept
abstract. Concrete certificates supply only a normalized vector and its finite
96-case inequality, avoiding repeated elaboration of large quotient proofs.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3
open Zpd.FzpdM2.ExactCountCertificate

set_option maxHeartbeats 800000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.OrbitCert

local notation "F3" => ZMod 3

/-- A corrected scalar-blind orbit equipped with a negative representative. -/
abbrev NegativeOrbit := {x : Quotient (g4OrbitSetoidV0Paper F3) //
  ∃ α : V0Space F3, Quotient.mk (g4OrbitSetoidV0Paper F3) α = x ∧
    ¬ IsFZPD4 (α : P4c F3)}

/-- Package a scalar-blind vector and its negativity proof as a negative orbit. -/
def mkNegativeOrbit (α : V0Space F3) (hneg : ¬ IsFZPD4 (α : P4c F3)) : NegativeOrbit :=
  ⟨Quotient.mk (g4OrbitSetoidV0Paper F3) α, ⟨α, rfl, hneg⟩⟩

/-- A negative form is outside the standard-polynomial line. -/
lemma nonline_of_negative {α : P4c F3} (hneg : ¬ IsFZPD4 α) :
    α ∉ Submodule.span F3 {s4Coeff F3} := by
  intro hline
  exact hneg (isFZPD4_of_mem_span_s4 α hline)

/-- A computationally small non-line witness from a nonzero normalized vector. -/
lemma nonline_of_norm4_ne_zero {α : P4c F3} (h : norm4 α ≠ 0) :
    α ∉ Submodule.span F3 {s4Coeff F3} := by
  intro hline
  exact h ((norm4_eq_zero_iff α).mpr hline)

/-- Abstract quotient-distinctness connector oriented as `h • y = x`. -/
lemma quotient_ne_of_normalized_ne (x y : V0Space F3)
    (hx : (x : P4c F3) ∉ Submodule.span F3 {s4Coeff F3})
    (hy : (y : P4c F3) ∉ Submodule.span F3 {s4Coeff F3})
    (hne : ∀ i : Fin 96, hOf96 i • normX y hy ≠ normX x hx) :
    Quotient.mk (g4OrbitSetoidV0Paper F3) x ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3) y := by
  intro hq
  have hrel : Relation.EqvGen (g4StepV0Paper F3) x y := by
    change (g4OrbitSetoidV0Paper F3).r _ _
    exact Quotient.exact hq
  have horbit := eqvGen_orbit hrel hx hy
  rcases MulAction.mem_orbit_iff.mp horbit with ⟨h, hh⟩
  rcases h96Equiv.surjective h with ⟨i, hi⟩
  rw [← hi] at hh
  exact hne i hh

/-- Quotient inequality lifts to the corresponding packaged negative orbits. -/
lemma mkNegativeOrbit_ne_of_quotient_ne {x y : V0Space F3} {hx hy}
    (h : Quotient.mk (g4OrbitSetoidV0Paper F3) x ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3) y) :
    mkNegativeOrbit x hx ≠ mkNegativeOrbit y hy := by
  intro heq
  exact h (congrArg Subtype.val heq)

end Zpd.FzpdM2.ExamplesF3.V0Negative.OrbitCert
