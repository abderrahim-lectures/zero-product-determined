import Research.Zpd.V0F4Projective
import Research.Zpd.FzpdM2SaturatedCountGlue

/-!
# Saturation by a corrected-orbit transversal for `V₀/F₄`

The Burnside reduction in `V0F4Projective` asks for status checks in 80 fixed
blocks. This module gives an alternative route using the already proved total
of 691 orbits. A duplicate-free list of 691 representatives saturates the
whole corrected-orbit space. Filtering that list by any Boolean function
which is semantically correct on its members therefore counts the negative
orbits exactly.

The main theorem leaves the transversal, its distinctness proof, the semantic
status proofs, and the final length 230 as explicit hypotheses. None of those
finite inputs is assumed here.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FZPDM2.V0F4

open Zpd.FzpdM2.ExactCountCertificate

/-- The scalar class of the standard polynomial is excluded from the
projective quotient `V₀/Fs₄`. -/
def NonLineV0 (α : V0Space GF4c) : Prop :=
  (α : P4c GF4c) ∉ Submodule.span GF4c {s4Coeff GF4c}

/-- Semantic negativity on a scalar-blind coefficient vector. -/
def NegativeV0 (α : V0Space GF4c) : Prop :=
  ¬ IsFZPD4 (α : P4c GF4c)

/-- A negative vector cannot lie in the excluded standard-polynomial line. -/
lemma nonLineV0_of_negativeV0 {α : V0Space GF4c}
    (hneg : NegativeV0 α) : NonLineV0 α := by
  intro hline
  exact hneg (isFZPD4_of_mem_span_s4 (α : P4c GF4c) hline)

/-- Negativity is invariant along the corrected scalar-blind orbit relation. -/
lemma negativeV0_of_eqvGen {α β : V0Space GF4c}
    (hrel : Relation.EqvGen (g4StepV0Paper GF4c) α β)
    (hneg : NegativeV0 α) : NegativeV0 β := by
  exact (not_congr (isFZPD4_iff_of_eqvGenV0 hrel)).mpr hneg

/-- The two conjunction orders in the total-orbit and generic saturation
interfaces describe the same quotient subtype. -/
def paperOrbitsConjEquiv :
    {y : Quotient (g4OrbitSetoidV0Paper GF4c) //
      ∃ α : V0Space GF4c,
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y ∧ NonLineV0 α} ≃
    PaperOrbits := by
  apply Equiv.subtypeEquivRight
  intro y
  constructor
  · rintro ⟨α, hαy, hline⟩
    exact ⟨α, hline, hαy⟩
  · rintro ⟨α, hline, hαy⟩
    exact ⟨α, hαy, hline⟩

/-- A duplicate-free list of 691 non-line representatives covers every
corrected projective orbit, by saturation against the proved total count. -/
theorem cover_paperOrbits_of_nodup_of_length_691
    (reps : List (V0Space GF4c))
    (hline : ∀ α ∈ reps, NonLineV0 α)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup)
    (hlength : reps.length = 691) :
    ∀ y : Quotient (g4OrbitSetoidV0Paper GF4c),
      (∃ α : V0Space GF4c,
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y ∧ NonLineV0 α) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y := by
  have hcard : Nat.card {y : Quotient (g4OrbitSetoidV0Paper GF4c) //
      ∃ α : V0Space GF4c,
        Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y ∧ NonLineV0 α} =
      reps.length := by
    calc
      Nat.card {y : Quotient (g4OrbitSetoidV0Paper GF4c) //
          ∃ α : V0Space GF4c,
            Quotient.mk (g4OrbitSetoidV0Paper GF4c) α = y ∧ NonLineV0 α} =
          Nat.card PaperOrbits := Nat.card_congr paperOrbitsConjEquiv
      _ = v0OrbitCountPaper GF4c := rfl
      _ = 691 := v0OrbitCountPaper_gf4c
      _ = reps.length := hlength.symm
  exact quotient_subtype_cover_of_card_eq_length_of_reps
    (g4OrbitSetoidV0Paper GF4c) NonLineV0 reps hline hnodup hcard

/-- Filtering a saturated corrected-orbit transversal by a semantically
correct Boolean negativity test gives the exact negative orbit count. -/
theorem v0NegOrbitCountPaper_gf4c_eq_length_filter
    (reps : List (V0Space GF4c)) (status : V0Space GF4c → Bool)
    (hline : ∀ α ∈ reps, NonLineV0 α)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup)
    (hlength : reps.length = 691)
    (hstatus : ∀ α ∈ reps, status α = true ↔ NegativeV0 α) :
    v0NegOrbitCountPaper GF4c = (reps.filter status).length := by
  have hcover := cover_paperOrbits_of_nodup_of_length_691
    reps hline hnodup hlength
  exact F4LiftCount.natCard_quotient_subtype_eq_length_filter_of_reps
    (g4OrbitSetoidV0Paper GF4c) NonLineV0 NegativeV0 reps status hstatus
    (fun _ hneg => nonLineV0_of_negativeV0 hneg)
    (fun hrel hneg => negativeV0_of_eqvGen hrel hneg) hcover hnodup

/-- The same exact filter count transported to the paper's `GaloisField 2 2`. -/
theorem v0NegOrbitCountPaper_galoisField_eq_length_filter
    (reps : List (V0Space GF4c)) (status : V0Space GF4c → Bool)
    (hline : ∀ α ∈ reps, NonLineV0 α)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup)
    (hlength : reps.length = 691)
    (hstatus : ∀ α ∈ reps, status α = true ↔ NegativeV0 α) :
    v0NegOrbitCountPaper (GaloisField 2 2) = (reps.filter status).length := by
  rw [← Zpd.FzpdM2.F4Arithmetic.F4.v0NegOrbitCountPaper_eq_of_ringEquiv
    GF4c.ringEquivGaloisField]
  exact v0NegOrbitCountPaper_gf4c_eq_length_filter
    reps status hline hnodup hlength hstatus

/-- The negative `V₀/F₄` count is 230 as soon as a 691-element corrected-orbit
transversal has a semantically correct status filter of length 230. -/
theorem v0NegOrbitCountPaper_galoisField_eq_230_of_orbitStatus
    (reps : List (V0Space GF4c)) (status : V0Space GF4c → Bool)
    (hline : ∀ α ∈ reps, NonLineV0 α)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup)
    (hlength : reps.length = 691)
    (hstatus : ∀ α ∈ reps, status α = true ↔ NegativeV0 α)
    (hnegative : (reps.filter status).length = 230) :
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 := by
  rw [v0NegOrbitCountPaper_galoisField_eq_length_filter
    reps status hline hnodup hlength hstatus]
  exact hnegative

/-- Corrected `thm:v0-f4`, reduced to 691 local status decisions rather than
11,040 fixed-block projective status decisions. -/
theorem statement_v0_f4_fixed_of_orbitStatus
    (reps : List (V0Space GF4c)) (status : V0Space GF4c → Bool)
    (hline : ∀ α ∈ reps, NonLineV0 α)
    (hnodup : (reps.map (Quotient.mk (g4OrbitSetoidV0Paper GF4c))).Nodup)
    (hlength : reps.length = 691)
    (hstatus : ∀ α ∈ reps, status α = true ↔ NegativeV0 α)
    (hnegative : (reps.filter status).length = 230) :
    Statement_v0_f4_fixed := by
  constructor
  · exact v0OrbitCountPaper_galoisField
  · exact v0NegOrbitCountPaper_galoisField_eq_230_of_orbitStatus
      reps status hline hnodup hlength hstatus hnegative

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.NonLineV0
#print axioms Zpd.FZPDM2.V0F4.NegativeV0
#print axioms Zpd.FZPDM2.V0F4.nonLineV0_of_negativeV0
#print axioms Zpd.FZPDM2.V0F4.negativeV0_of_eqvGen
#print axioms Zpd.FZPDM2.V0F4.paperOrbitsConjEquiv
#print axioms Zpd.FZPDM2.V0F4.cover_paperOrbits_of_nodup_of_length_691
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_gf4c_eq_length_filter
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_length_filter
#print axioms Zpd.FZPDM2.V0F4.v0NegOrbitCountPaper_galoisField_eq_230_of_orbitStatus
#print axioms Zpd.FZPDM2.V0F4.statement_v0_f4_fixed_of_orbitStatus
