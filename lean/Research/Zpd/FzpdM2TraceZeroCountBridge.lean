import Research.Zpd.FzpdM2TraceZeroMasks

/-!
# Trace-zero from an exact negative-orbit census

The recorded masks have checked even parity. This module supplies the missing
cardinality argument in the other direction: if they are all negative, have
pairwise distinct corrected `G₄`-orbits, and their length is the exact number
of negative corrected orbits, then they cover every negative orbit. Thus the
binary `467` census and the trace-zero theorem need not be proved independently.
No count, negativity certificate, or orbit-distinctness certificate is assumed.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.ExactCountCertificate

/-- A duplicate-free list whose length is the finite cardinality of its type
is exhaustive. This is the coverage dual of `length_le_natCard_of_nodup`. -/
lemma mem_of_nodup_of_length_eq_natCard {X : Type*} [Finite X] [DecidableEq X]
    (l : List X) (hnodup : l.Nodup) (hlen : l.length = Nat.card X) :
    ∀ x : X, x ∈ l := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  have hcard : l.toFinset.card = Fintype.card X := by
    rw [List.toFinset_card_of_nodup hnodup, hlen, Nat.card_eq_fintype_card]
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card l.toFinset hcard
  intro x
  apply List.mem_toFinset.mp
  rw [huniv]
  exact Finset.mem_univ x

/-- Ordinary representatives with distinct quotient classes cover a
quotient-subtype as soon as their length is its exact cardinality. -/
lemma quotient_subtype_cover_of_nodup_of_natCard_eq_length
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
  have hlen : l.length = Nat.card
      {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} := by
    calc
      l.length = reps.length := by
        change (reps.attach.map f).length = reps.length
        rw [List.length_map, List.length_attach]
      _ = Nat.card {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} := hcard.symm
  have hl_cover := mem_of_nodup_of_length_eq_natCard l hl_nodup hlen
  intro y hy
  let z : {y : Quotient s // ∃ x, Quotient.mk s x = y ∧ P x} := ⟨y, hy⟩
  obtain ⟨a, _ha, haz⟩ := List.mem_map.mp (hl_cover z)
  refine ⟨a.1, a.2, ?_⟩
  have hvals := congrArg Subtype.val haz
  exact hvals

end Zpd.FzpdM2.ExactCountCertificate

namespace Zpd.FzpdM2.F2TraceZero

open Zpd.FzpdM2
open Zpd.FzpdM2.ExactCountCertificate

/-- The exact binary negative census yields quotient-class mask coverage once
the recorded masks are certified negative and pairwise orbit-distinct. -/
theorem negativeMaskQuotientCoverage_of_count
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup)
    (hcount : g4NegOrbitCountPaper (ZMod 2) = negativeMasks.length) :
    NegativeMaskQuotientCoverage := by
  intro α hα
  let reps : List (P4c (ZMod 2)) := negativeMasks.map maskCoeff
  have hP : ∀ β ∈ reps, ¬ IsFZPD4 β := by
    intro β hβ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hβ
    exact hneg m hm
  have hnodup' : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup := by
    change ((negativeMasks.map maskCoeff).map
      (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup
    rw [List.map_map]
    exact hnodup
  change Nat.card {y : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
    ∃ β : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) β = y ∧
      ¬ IsFZPD4 β} = negativeMasks.length at hcount
  have hcard : Nat.card {y : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
      ∃ β : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) β = y ∧
        ¬ IsFZPD4 β} = reps.length := by
    calc
      _ = negativeMasks.length := hcount
      _ = reps.length := by
        change negativeMasks.length = (negativeMasks.map maskCoeff).length
        rw [List.length_map]
  have hcover := quotient_subtype_cover_of_nodup_of_natCard_eq_length
    (g4OrbitSetoidPaper (ZMod 2)) (fun β : P4c (ZMod 2) => ¬ IsFZPD4 β)
    reps hP hnodup' hcard
  obtain ⟨β, hβ, hq⟩ := hcover (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α)
    ⟨α, rfl, hα⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hβ
  exact ⟨m, hm, hq.symm⟩

/-- EqvGen-form coverage from the same exact-count certificate. -/
theorem negativeMaskCoverage_of_count
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup)
    (hcount : g4NegOrbitCountPaper (ZMod 2) = negativeMasks.length) :
    NegativeMaskCoverage := by
  exact negativeMaskCoverage_iff_quotientCoverage.mpr
    (negativeMaskQuotientCoverage_of_count hneg hnodup hcount)

/-- `thm:f2-trace-zero` follows from the exact binary negative census and
semantically checked negativity/distinctness of its representatives. -/
theorem statement_f2_trace_zero_of_count
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup)
    (hcount : g4NegOrbitCountPaper (ZMod 2) = negativeMasks.length) :
    Statement_f2_trace_zero := by
  exact statement_f2_trace_zero_of_negativeMaskQuotientCoverage
    (negativeMaskQuotientCoverage_of_count hneg hnodup hcount)

/-- The `467` specialization, retaining only the three genuine proof inputs. -/
theorem statement_f2_trace_zero_of_count_467
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup)
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467) :
    Statement_f2_trace_zero := by
  apply statement_f2_trace_zero_of_count hneg hnodup
  rw [hcount, negativeMasks_length]

/-- Given negativity and orbit-distinctness of the recorded masks, their
quotient coverage is exactly the assertion that the negative census has their
length. Thus passing through the count loses no generality. -/
theorem negativeMaskQuotientCoverage_iff_count
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup) :
    NegativeMaskQuotientCoverage ↔
      g4NegOrbitCountPaper (ZMod 2) = negativeMasks.length := by
  let reps : List (P4c (ZMod 2)) := negativeMasks.map maskCoeff
  have hP : ∀ β ∈ reps, ¬ IsFZPD4 β := by
    intro β hβ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hβ
    exact hneg m hm
  have hnodup' : (reps.map (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup := by
    change ((negativeMasks.map maskCoeff).map
      (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)))).Nodup
    rw [List.map_map]
    exact hnodup
  constructor
  · intro hcover
    have hcover' : ∀ y : Quotient (g4OrbitSetoidPaper (ZMod 2)),
        (∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = y ∧
          ¬ IsFZPD4 α) →
        ∃ β ∈ reps, Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) β = y := by
      intro y hy
      obtain ⟨α, hαy, hα⟩ := hy
      obtain ⟨m, hm, hq⟩ := hcover α hα
      refine ⟨maskCoeff m, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨m, hm, rfl⟩
      · exact hq.symm.trans hαy
    calc
      g4NegOrbitCountPaper (ZMod 2) = reps.length :=
        g4NegOrbitCountPaper_eq_length_of_reps reps hP hcover' hnodup'
      _ = negativeMasks.length := by
        change (negativeMasks.map maskCoeff).length = negativeMasks.length
        rw [List.length_map]
  · exact negativeMaskQuotientCoverage_of_count hneg hnodup

/-- `thm:f2-trace-zero` from the full binary classification theorem and the
representative certificates. -/
theorem statement_f2_trace_zero_of_f2_deg4
    (hdeg4 : Statement_f2_deg4_fixed)
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup) :
    Statement_f2_trace_zero := by
  exact statement_f2_trace_zero_of_count_467 hneg hnodup hdeg4.2

/-- `cor:f2-trace-extension` from the same census certificate. -/
theorem statement_f2_trace_extension_of_count_467.{u}
    (hneg : ∀ m ∈ negativeMasks, ¬ IsFZPD4 (maskCoeff m))
    (hnodup : (negativeMasks.map (fun m =>
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) (maskCoeff m))).Nodup)
    (hcount : g4NegOrbitCountPaper (ZMod 2) = 467) :
    Statement_f2_trace_extension.{u} := by
  exact paper_cor_f2_trace_extension_of_f2_trace_zero
    (statement_f2_trace_zero_of_count_467 hneg hnodup hcount)

#print axioms Zpd.FzpdM2.ExactCountCertificate.mem_of_nodup_of_length_eq_natCard
#print axioms Zpd.FzpdM2.ExactCountCertificate.quotient_subtype_cover_of_nodup_of_natCard_eq_length
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMaskQuotientCoverage_of_count
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMaskCoverage_of_count
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_zero_of_count
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_zero_of_count_467
#print axioms Zpd.FzpdM2.F2TraceZero.negativeMaskQuotientCoverage_iff_count
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_zero_of_f2_deg4
#print axioms Zpd.FzpdM2.F2TraceZero.statement_f2_trace_extension_of_count_467

end Zpd.FzpdM2.F2TraceZero
