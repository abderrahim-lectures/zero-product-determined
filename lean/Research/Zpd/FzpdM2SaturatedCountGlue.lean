import Research.Zpd.FzpdM2TraceZeroMasks
import Research.Zpd.F4LiftRescuedCount

/-!
# Exhaustiveness from a saturating duplicate-free certificate

The exact-count interface in `FzpdM2ExactCountCertificates` derives an exact
cardinality from coverage and duplicate-freeness.  This module supplies the
converse cardinality argument: if a duplicate-free list in a finite type has
length equal to the cardinality, then it is exhaustive.  Thus a separately
proved exact count can replace a second, global coverage proof.

The application to the binary masks is deliberately conditional on the still
open negative-orbit count `467`; no numerical census is asserted here.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.ExactCountCertificate

/-- A duplicate-free list of maximal possible finite length contains every
point.  Adding a missing point would otherwise give a strictly longer
duplicate-free list. -/
lemma mem_of_length_eq_natCard_of_nodup {X : Type*} [Finite X]
    (l : List X) (hnodup : l.Nodup) (hcard : l.length = Nat.card X) :
    ∀ x : X, x ∈ l := by
  classical
  intro x
  by_contra hx
  have hnodup' : (x :: l).Nodup := List.nodup_cons.mpr ⟨hx, hnodup⟩
  have hle := length_le_natCard_of_nodup (x :: l) hnodup'
  have hle' : l.length + 1 ≤ Nat.card X := by
    simpa only [List.length_cons] using hle
  rw [hcard] at hle'
  exact Nat.not_succ_le_self (Nat.card X) hle'

/-- If a list of representatives has distinct quotient classes and its length
is the already known cardinality of a quotient subtype, then it covers that
subtype.  This is the representative-level form of finite saturation. -/
lemma quotient_subtype_cover_of_card_eq_length_of_reps
    {X : Type*} [Finite X] (s : Setoid X) (P : X → Prop) (reps : List X)
    (hP : ∀ x ∈ reps, P x)
    (hnodup : (reps.map (Quotient.mk s)).Nodup)
    (hcard : Nat.card {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} =
      reps.length) :
    ∀ y : Quotient s, (∃ x, Quotient.mk s x = y ∧ P x) →
      ∃ x ∈ reps, Quotient.mk s x = y := by
  classical
  let f : {x // x ∈ reps} →
      {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} := fun a =>
    ⟨Quotient.mk s a.1, ⟨a.1, rfl, hP a.1 a.2⟩⟩
  let l : List {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} :=
    reps.attach.map f
  have hval : l.map Subtype.val = reps.map (Quotient.mk s) := by
    simp only [l, List.map_map, Function.comp_def, f,
      List.attach_map_subtype_val]
    conv_rhs => rw [← List.attach_map_subtype_val reps]
    rw [List.map_map]
    rfl
  have hl_nodup : l.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [hval]
    exact hnodup
  have hl_card : l.length = Nat.card
      {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} := by
    rw [hcard]
    simp only [l, List.length_map, List.length_attach]
  have hl_cover := mem_of_length_eq_natCard_of_nodup l hl_nodup hl_card
  intro y hy
  rcases List.mem_map.mp (hl_cover ⟨y, hy⟩) with ⟨a, _ha, hay⟩
  refine ⟨a.1, a.2, ?_⟩
  exact congrArg Subtype.val hay

end Zpd.FzpdM2.ExactCountCertificate

namespace Zpd.FzpdM2.F2TraceZero

open Zpd.FzpdM2
open Zpd.FzpdM2.ExactCountCertificate

/-- The recorded masks cover all negative binary orbits if their negative
orbit count is known to be `467`, every mask is negative, and their quotient
classes are distinct.  Coverage is a cardinality consequence, not an extra
hypothesis. -/
theorem negativeMaskQuotientCoverage_of_count_of_certified
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup) :
    NegativeMaskQuotientCoverage := by
  let reps : List (P4c (ZMod 2)) := negativeMasks.map maskCoeff
  have hP : ∀ α ∈ reps, ¬ IsFZPD4 α := by
    intro α hα
    rcases List.mem_map.mp hα with ⟨m, hm, rfl⟩
    exact hneg m hm
  have hnodup' : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup := by
    simpa only [reps, List.map_map, Function.comp_def] using hnodup
  have hcard : Nat.card {y : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
      ∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
        ¬ IsFZPD4 α} = reps.length := by
    calc
      Nat.card {y : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
          ∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
            ¬ IsFZPD4 α} = g4NegOrbitCountPaper (ZMod 2) := rfl
      _ = 467 := hcount
      _ = negativeMasks.length := negativeMasks_length.symm
      _ = reps.length := by simp only [reps, List.length_map]
  have hcover := quotient_subtype_cover_of_card_eq_length_of_reps
    (g4OrbitSetoidPaper (ZMod 2)) (fun α : P4c (ZMod 2) => ¬ IsFZPD4 α)
    reps hP hnodup' hcard
  intro α hα
  rcases hcover (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α)
      ⟨α, rfl, hα⟩ with ⟨β, hβ, hquot⟩
  rcases List.mem_map.mp hβ with ⟨m, hm, rfl⟩
  exact ⟨m, hm, hquot.symm⟩

/-- Conditional trace-zero theorem from the binary negative count and local
semantic/distinctness certificates for the recorded masks. -/
theorem statement_f2_trace_zero_of_count_of_certified
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup) :
    Statement_f2_trace_zero := by
  exact statement_f2_trace_zero_of_negativeMaskQuotientCoverage
    (negativeMaskQuotientCoverage_of_count_of_certified hcount hneg hnodup)

/-- The same three inputs also discharge the trace-extension corollary through
its canonical monotonicity proof. -/
theorem statement_f2_trace_extension_of_count_of_certified.{u}
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup) :
    Statement_f2_trace_extension.{u} := by
  exact paper_cor_f2_trace_extension_of_f2_trace_zero
    (statement_f2_trace_zero_of_count_of_certified hcount hneg hnodup)

#print axioms Zpd.FzpdM2.ExactCountCertificate.mem_of_length_eq_natCard_of_nodup
#print axioms Zpd.FzpdM2.ExactCountCertificate.quotient_subtype_cover_of_card_eq_length_of_reps
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMaskQuotientCoverage_of_count_of_certified
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_zero_of_count_of_certified
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_extension_of_count_of_certified

end Zpd.FzpdM2.F2TraceZero

namespace Zpd.FzpdM2.F4LiftCount

open Zpd.FzpdM2
open Zpd.FzpdM2.F4Lift
open Zpd.FzpdM2.F2TraceZero

/-- With the binary negative count already proved, local negativity and
quotient-distinctness of the recorded masks suffice for the coverage premise
of the rescued-status census.  Thus only the lifted statuses and their count
`35` remain as representative-level inputs. -/
theorem paper_thm_f4_lift_of_count_of_mask_status_certificate
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup)
    (status : P4c (ZMod 2) → Bool)
    (hstatus : ∀ α ∈ negativeMasks.map maskCoeff, status α = true ↔
      IsFZPD4 (embedF2 (F := GaloisField 2 2) α))
    (hrescued : ((negativeMasks.map maskCoeff).filter status).length = 35) :
    Statement_f4_lift_fixed := by
  let reps : List (P4c (ZMod 2)) := negativeMasks.map maskCoeff
  have hP : ∀ α ∈ reps, ¬ IsFZPD4 α := by
    intro α hα
    rcases List.mem_map.mp hα with ⟨m, hm, rfl⟩
    exact hneg m hm
  have hnodup' : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup := by
    simpa only [reps, List.map_map, Function.comp_def] using hnodup
  have hmaskcover := negativeMaskQuotientCoverage_of_count_of_certified
    hcount hneg hnodup
  have hcover : ∀ y : Quotient (g4OrbitSetoidPaper (ZMod 2)),
      (∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
        ¬ IsFZPD4 α) →
      ∃ α ∈ reps, Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y := by
    intro y hy
    rcases hy with ⟨α, hαy, hα⟩
    rcases hmaskcover α hα with ⟨m, hm, hquot⟩
    refine ⟨maskCoeff m, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨m, hm, rfl⟩
    · exact hquot.symm.trans hαy
  apply paper_thm_f4_lift_of_representative_status_certificate
    reps status hP ?_ hcover hnodup' ?_ ?_
  · simpa only [reps] using hstatus
  · simp only [reps, List.length_map, negativeMasks_length]
  · simpa only [reps] using hrescued

#print axioms Zpd.FzpdM2.F4LiftCount.paper_thm_f4_lift_of_count_of_mask_status_certificate

end Zpd.FzpdM2.F4LiftCount
