import Research.Zpd.F4LiftCount
import Research.Zpd.Support4Points

/-!
# Audit of the printed positive-orbit clauses

The paper statements `thm:v0-f3` and `thm:v0-f4` also count the positive
projective orbits, whereas `Statement_v0_f3_fixed` and
`Statement_v0_f4_fixed` record only the total and negative counts.  This
module proves that no numerical input was lost by that abbreviation.

Over an arbitrary finite field, the projective corrected `G₄`-orbits split
into negative and positive orbits.  The excluded scalar line `F s₄` causes no
asymmetry: every form on that line is positive.  Consequently the printed
three-number statements are equivalent to their fixed two-number Lean forms.
The remaining sections prove two further converse reductions: given the
binary census `467`, the corrected lift statement is equivalent to exactly
`35` rescued classes; and the numerical support-four statement is equivalent
to its scalar-blindness gap and implies the explicit six-representative
classification.  No open negative census is asserted here.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace Zpd.FzpdM2.SourceStatementAudit

/-- Negativity of a corrected `V₀` orbit, tested on any representative. -/
def V0NegativeAt (F : Type*) [Field F]
    (x : Quotient (g4OrbitSetoidV0Paper F)) : Prop :=
  ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
    ¬ IsFZPD4 (α : P4c F)

/-- Positivity of a corrected `V₀` orbit, tested on any representative. -/
def V0PositiveAt (F : Type*) [Field F]
    (x : Quotient (g4OrbitSetoidV0Paper F)) : Prop :=
  ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
    IsFZPD4 (α : P4c F)

/-- The projective corrected `V₀` orbits counted by the paper. -/
abbrev V0ProjectiveOrbit (F : Type*) [Field F] :=
  {x : Quotient (g4OrbitSetoidV0Paper F) //
    ∃ α : V0Space F, (α : P4c F) ∉ Submodule.span F {s4Coeff F} ∧
      Quotient.mk (g4OrbitSetoidV0Paper F) α = x}

/-- Negative orbits inside the projective stratum. -/
abbrev V0NegativeProjectiveOrbit (F : Type*) [Field F] :=
  {x : V0ProjectiveOrbit F // V0NegativeAt F x.1}

/-- Positive orbits inside the projective stratum. -/
abbrev V0PositiveProjectiveOrbit (F : Type*) [Field F] :=
  {x : V0ProjectiveOrbit F // V0PositiveAt F x.1}

/-- The unrestricted negative-orbit subtype used by the fixed Lean ledger. -/
abbrev V0NegativeLedgerOrbit (F : Type*) [Field F] :=
  {x : Quotient (g4OrbitSetoidV0Paper F) // V0NegativeAt F x}

/-- Number of positive projective corrected `V₀` orbits. -/
noncomputable def v0PositiveOrbitCountPaper (F : Type*) [Field F] : ℕ :=
  Nat.card (V0PositiveProjectiveOrbit F)

/-- A negative representative cannot lie on the excluded, positive scalar
line.  Thus the unrestricted ledger subtype is already projective. -/
lemma projective_of_v0NegativeAt {F : Type*} [Field F]
    {x : Quotient (g4OrbitSetoidV0Paper F)} (h : V0NegativeAt F x) :
    ∃ α : V0Space F, (α : P4c F) ∉ Submodule.span F {s4Coeff F} ∧
      Quotient.mk (g4OrbitSetoidV0Paper F) α = x := by
  rcases h with ⟨α, hαx, hneg⟩
  refine ⟨α, ?_, hαx⟩
  intro hmem
  exact hneg (ExactCountCertificate.isFZPD4_of_mem_span_s4
    (α : P4c F) hmem)

/-- On a projective orbit, absence of a negative representative supplies a
positive representative, namely the one witnessing projectivity. -/
lemma v0PositiveAt_of_not_v0NegativeAt {F : Type*} [Field F]
    (x : V0ProjectiveOrbit F) (h : ¬ V0NegativeAt F x.1) :
    V0PositiveAt F x.1 := by
  classical
  rcases x.2 with ⟨α, _hα, hαx⟩
  refine ⟨α, hαx, ?_⟩
  by_contra hneg
  exact h ⟨α, hαx, hneg⟩

/-- A positive representative excludes negativity of every other
representative, by invariance along the corrected `V₀` relation. -/
lemma not_v0NegativeAt_of_v0PositiveAt {F : Type*} [Field F]
    {x : Quotient (g4OrbitSetoidV0Paper F)} (hpos : V0PositiveAt F x) :
    ¬ V0NegativeAt F x := by
  rcases hpos with ⟨α, hαx, hposα⟩
  rintro ⟨β, hβx, hnegβ⟩
  have hrel : Relation.EqvGen (g4StepV0Paper F) β α :=
    Quotient.exact (hβx.trans hαx.symm)
  have hi := ExactCountCertificate.isFZPD4_iff_of_eqvGenV0 hrel
  exact hnegβ (hi.mp hposα)

/-- Flattening a negative projective subtype gives exactly the ledger's
negative-orbit subtype. -/
noncomputable def v0NegativeProjectiveEquivLedger (F : Type*) [Field F] :
    V0NegativeProjectiveOrbit F ≃ V0NegativeLedgerOrbit F where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, projective_of_v0NegativeAt x.2⟩, x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Within the projective stratum, the complement of negativity is
positivity; this uses both projectivity and orbit invariance. -/
noncomputable def v0PositiveComplementEquiv (F : Type*) [Field F] :
    {x : V0ProjectiveOrbit F // ¬ V0NegativeAt F x.1} ≃
      V0PositiveProjectiveOrbit F :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun x =>
    ⟨v0PositiveAt_of_not_v0NegativeAt x,
      not_v0NegativeAt_of_v0PositiveAt⟩)

/-- Finite-field positive/negative partition of the projective `V₀` census. -/
theorem v0OrbitCountPaper_eq_negative_add_positive (F : Type*) [Field F] [Finite F] :
    v0OrbitCountPaper F =
      v0NegOrbitCountPaper F + v0PositiveOrbitCountPaper F := by
  classical
  have hsplit := Nat.card_congr (Equiv.sumCompl
    (fun x : V0ProjectiveOrbit F => V0NegativeAt F x.1))
  rw [Nat.card_sum,
    Nat.card_congr (v0NegativeProjectiveEquivLedger F),
    Nat.card_congr (v0PositiveComplementEquiv F)] at hsplit
  exact hsplit.symm

/-- The full numerical content printed in `thm:v0-f3`, including its separate
positive-orbit clause. -/
def V0F3PrintedCensus : Prop :=
  v0OrbitCountPaper (ZMod 3) = 129 ∧
    v0NegOrbitCountPaper (ZMod 3) = 13 ∧
      v0PositiveOrbitCountPaper (ZMod 3) = 116

/-- The full numerical content printed in `thm:v0-f4`, including its separate
positive-orbit clause. -/
def V0F4PrintedCensus : Prop :=
  v0OrbitCountPaper (GaloisField 2 2) = 691 ∧
    v0NegOrbitCountPaper (GaloisField 2 2) = 230 ∧
      v0PositiveOrbitCountPaper (GaloisField 2 2) = 461

/-- Source audit for `thm:v0-f3`: the omitted positive clause is exactly the
complement of the proved total and the stated negative count. -/
theorem statement_v0_f3_printed_iff_fixed :
    V0F3PrintedCensus ↔ Statement_v0_f3_fixed := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    have hsum := v0OrbitCountPaper_eq_negative_add_positive (ZMod 3)
    rw [h.1, h.2] at hsum
    have harith : 13 + 116 = (129 : ℕ) := by rfl
    exact Nat.add_left_cancel (hsum.symm.trans harith.symm)

/-- Source audit for `thm:v0-f4`: the omitted positive clause is exactly the
complement of the proved total and the stated negative count. -/
theorem statement_v0_f4_printed_iff_fixed :
    V0F4PrintedCensus ↔ Statement_v0_f4_fixed := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    have hsum := v0OrbitCountPaper_eq_negative_add_positive (GaloisField 2 2)
    rw [h.1, h.2] at hsum
    have harith : 230 + 461 = (691 : ℕ) := by rfl
    exact Nat.add_left_cancel (hsum.symm.trans harith.symm)

/-- Given the binary negative census, the lifted negative count `432` and
the rescued count `35` are equivalent, not independent numerical inputs. -/
theorem lift_count_432_iff_rescued_count_35
    (hbinary : g4NegOrbitCountPaper (ZMod 2) = 467) :
    Nat.card (F4LiftCount.BinaryLiftNegative (GaloisField 2 2)) = 432 ↔
      Nat.card (F4LiftCount.Rescued (GaloisField 2 2)) = 35 := by
  constructor
  · intro hlift
    have hsum := F4LiftCount.card_binaryLiftNegative_add_rescued
      (F := GaloisField 2 2)
    rw [hlift, hbinary] at hsum
    have harith : 432 + 35 = (467 : ℕ) := by rfl
    exact Nat.add_left_cancel (hsum.trans harith.symm)
  · intro hrescued
    exact F4LiftCount.card_binaryLiftNegative_gf4_432 hbinary hrescued

/-- Full corrected `thm:f4-lift` is equivalent to the rescued census `35`
once the binary negative census `467` is available.  The already proved
injectivity conjunct is used by the canonical reverse implication. -/
theorem statement_f4_lift_fixed_iff_rescued_count_35
    (hbinary : g4NegOrbitCountPaper (ZMod 2) = 467) :
    F4Lift.Statement_f4_lift_fixed ↔
      Nat.card (F4LiftCount.Rescued (GaloisField 2 2)) = 35 := by
  constructor
  · intro hlift
    exact (lift_count_432_iff_rescued_count_35 hbinary).mp hlift.2
  · intro hrescued
    exact F4LiftCount.paper_thm_f4_lift_of_censuses hbinary hrescued

/-- The numerical negative count `6` forces every negative support-four
representative to be scalar-blind.  The six canonical points are already
injective; equal finite cardinalities make them exhaustive. -/
theorem memV0_of_support4_negative_of_statement
    (h : Statement_support4_f3) {α : P4c Support4.F3}
    (hα4 : supportSize4 α = 4) (hneg : ¬ IsFZPD4 α) :
    MemV0 Support4.F3 α := by
  classical
  letI : Fintype Support4.NegPoint := Fintype.ofFinite Support4.NegPoint
  have hcard : Fintype.card (Fin 6) = Fintype.card Support4.NegPoint := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact h.2.symm
  have hsurj : Function.Surjective Support4.negPointOf :=
    ((Fintype.bijective_iff_injective_and_card Support4.negPointOf).mpr
      ⟨Support4.negPointOf_injective, hcard⟩).2
  have hα0 : α ≠ 0 := by
    intro hzero
    have hszero := (SupportF3.supportSize4_eq_zero_iff α).mpr hzero
    rw [hα4] at hszero
    exact Nat.noConfusion hszero
  let x : Support4.NegPoint :=
    ⟨Quotient.mk (projSetoid4 Support4.F3) α,
      ⟨α, hα0, hα4, rfl, hneg⟩⟩
  obtain ⟨k, hk⟩ := hsurj x
  have hq : Quotient.mk (projSetoid4 Support4.F3) (Support4.negRep k) =
      Quotient.mk (projSetoid4 Support4.F3) α := congrArg Subtype.val hk
  obtain ⟨c, _hc, hα⟩ := Quotient.exact hq
  rw [hα]
  exact (V0Space Support4.F3).smul_mem c (Support4.memV0_negRep k)

/-- Source audit for `thm:support4-f3`: its numerical formulation is exactly
equivalent to the remaining positivity/scalar-blindness implication. -/
theorem statement_support4_f3_iff_negative_memV0 :
    Statement_support4_f3 ↔
      ∀ α : P4c Support4.F3, supportSize4 α = 4 → ¬ IsFZPD4 α →
        MemV0 Support4.F3 α := by
  constructor
  · intro h α hα4 hneg
    exact memV0_of_support4_negative_of_statement h hα4 hneg
  · intro hV0
    exact Support4.statement_support4_f3_of_memV0 hV0

/-- The numerical statement also contains the paper's descriptive clause:
every negative support-four representative is projectively one of the six
ordered-commutator representatives `negRep k`. -/
theorem exists_smul_negRep_of_support4_negative_of_statement
    (h : Statement_support4_f3) (α : P4c Support4.F3)
    (hα4 : supportSize4 α = 4) (hneg : ¬ IsFZPD4 α) :
    ∃ (c : Support4.F3) (k : Fin 6), c ≠ 0 ∧ α = c • Support4.negRep k := by
  apply Support4.eq_smul_negRep_of_memV0
  · rw [← SupportF3.supportSize4_eq_card_support4]
    exact hα4
  · exact memV0_of_support4_negative_of_statement h hα4 hneg

#print axioms Zpd.FzpdM2.SourceStatementAudit.V0NegativeAt
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0PositiveAt
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0ProjectiveOrbit
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0NegativeProjectiveOrbit
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0PositiveProjectiveOrbit
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0NegativeLedgerOrbit
#print axioms Zpd.FzpdM2.SourceStatementAudit.v0PositiveOrbitCountPaper
#print axioms Zpd.FzpdM2.SourceStatementAudit.projective_of_v0NegativeAt
#print axioms Zpd.FzpdM2.SourceStatementAudit.v0PositiveAt_of_not_v0NegativeAt
#print axioms Zpd.FzpdM2.SourceStatementAudit.not_v0NegativeAt_of_v0PositiveAt
#print axioms Zpd.FzpdM2.SourceStatementAudit.v0NegativeProjectiveEquivLedger
#print axioms Zpd.FzpdM2.SourceStatementAudit.v0PositiveComplementEquiv
#print axioms Zpd.FzpdM2.SourceStatementAudit.v0OrbitCountPaper_eq_negative_add_positive
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0F3PrintedCensus
#print axioms Zpd.FzpdM2.SourceStatementAudit.V0F4PrintedCensus
#print axioms Zpd.FzpdM2.SourceStatementAudit.statement_v0_f3_printed_iff_fixed
#print axioms Zpd.FzpdM2.SourceStatementAudit.statement_v0_f4_printed_iff_fixed
#print axioms Zpd.FzpdM2.SourceStatementAudit.lift_count_432_iff_rescued_count_35
#print axioms Zpd.FzpdM2.SourceStatementAudit.statement_f4_lift_fixed_iff_rescued_count_35
#print axioms Zpd.FzpdM2.SourceStatementAudit.memV0_of_support4_negative_of_statement
#print axioms Zpd.FzpdM2.SourceStatementAudit.statement_support4_f3_iff_negative_memV0
#print axioms Zpd.FzpdM2.SourceStatementAudit.exists_smul_negRep_of_support4_negative_of_statement

end Zpd.FzpdM2.SourceStatementAudit
