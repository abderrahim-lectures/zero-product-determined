import Research.Zpd.V0F3Neg023
import Research.Zpd.V0F3Neg068Count
import Research.Zpd.V0F3NegativeOrbit
import Research.Zpd.FzpdM2V0F3Enum
import Research.Zpd.FzpdM2ExactCountCertificates


open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.V0Dim
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023

local notation "F3" => ZMod 3

open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0F3
open Zpd.FzpdM2.ExactCountCertificate

/-- Representative 23 as a scalar-blind coefficient vector. -/
def v023 : V0Space F3 := ⟨α, alpha_memV0⟩

/-- Its corrected scalar-blind orbit is negative. -/
def negativeOrbit : {x : Quotient (g4OrbitSetoidV0Paper F3) //
    ∃ β : V0Space F3, Quotient.mk (g4OrbitSetoidV0Paper F3) β = x ∧
      ¬ IsFZPD4 (β : P4c F3)} :=
  ⟨Quotient.mk (g4OrbitSetoidV0Paper F3) v023, ⟨v023, rfl, rep23_negative⟩⟩

/-- A negative form is outside the standard-polynomial line. -/
lemma nonline_of_negative {β : P4c F3} (hneg : ¬ IsFZPD4 β) :
    β ∉ Submodule.span F3 {s4Coeff F3} := by
  intro hline
  exact hneg (isFZPD4_of_mem_span_s4 β hline)

/-- Representative 23 is not on the standard-polynomial line. -/
lemma v023_nonline : (v023 : P4c F3) ∉ Submodule.span F3 {s4Coeff F3} :=
  nonline_of_negative rep23_negative

/-- Representative 68 is not on the standard-polynomial line. -/
lemma v068_nonline :
    (Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 : P4c F3) ∉
      Submodule.span F3 {s4Coeff F3} :=
  nonline_of_negative Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.rep68_negative

/-- No scaled word symmetry sends representative 23 to representative 68. -/
lemma normalized_ne (i : Fin 96) :
    hOf96 i • normX Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v068_nonline ≠
      normX v023 v023_nonline := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- The corrected scalar-blind orbits of representatives 23 and 68 are distinct. -/
lemma quotient_ne :
    Quotient.mk (g4OrbitSetoidV0Paper F3) v023 ≠
      Quotient.mk (g4OrbitSetoidV0Paper F3)
        Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 :=
  OrbitCert.quotient_ne_of_normalized_ne v023
    Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.v068 v023_nonline v068_nonline normalized_ne

/-- The two explicit negative corrected orbits are unequal. -/
lemma negativeOrbit_ne :
    negativeOrbit ≠ Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit := by
  intro h
  exact quotient_ne (congrArg Subtype.val h)

/-- At least two corrected scalar-blind orbits over `ZMod 3` are negative. -/
theorem two_le_v0NegOrbitCountPaper : 2 ≤ v0NegOrbitCountPaper F3 := by
  have hnodup : [negativeOrbit,
      Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit].Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      exact negativeOrbit_ne (List.mem_singleton.mp hm)
    · exact List.nodup_singleton _
  have h := length_le_v0NegOrbitCountPaper_of_nodup
    [negativeOrbit, Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.negativeOrbit] hnodup
  exact h

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert023
