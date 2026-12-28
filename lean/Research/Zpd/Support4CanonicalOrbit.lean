import Research.Zpd.FzpdM2Support4PositiveCert

/-!
# Canonical orbit representatives for the support-four gap

The remaining support-four problem is positivity outside the scalar-blind
space `V₀`.  This module restricts the corrected `G₄` relation to that finite
stratum and chooses one representative of every restricted orbit with
`Quotient.out`.  The resulting list is therefore an exact, duplicate-free
transversal, not an external census.  Coverage follows from `Quotient.exact`.

Consequently the original `MemV0` implication is equivalent to semantic
positivity of this single concrete list, and checked certificates suffice.
No orbit count or positivity of a representative is assumed.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.Sparse4

open Zpd.FzpdM2.Support4

/-- The finite support-four stratum whose positivity is still unknown. -/
abbrev NonV0Support4 := {α : P4c F3 //
  supportSize4 α = 4 ∧ ¬ MemV0 F3 α}

/-- The corrected `G₄` generators, restricted to the non-`V₀` stratum. -/
def nonV0Step (α β : NonV0Support4) : Prop :=
  g4StepPaper F3 α.1 β.1

/-- Orbits of the corrected generators inside the non-`V₀` stratum. -/
def nonV0Setoid : Setoid NonV0Support4 :=
  Relation.EqvGen.setoid nonV0Step

/-- The type of restricted corrected orbits. -/
abbrev NonV0Orbit := Quotient nonV0Setoid

/-- The chosen representative, with its stratum proof retained. -/
noncomputable def canonicalRepWithProperty (x : NonV0Orbit) : NonV0Support4 :=
  Quotient.out x

/-- The coefficient vector chosen for a restricted corrected orbit. -/
noncomputable def canonicalRep (x : NonV0Orbit) : P4c F3 :=
  (canonicalRepWithProperty x).1

/-- Re quotienting the chosen representative recovers its orbit. -/
lemma mk_canonicalRepWithProperty (x : NonV0Orbit) :
    Quotient.mk nonV0Setoid (canonicalRepWithProperty x) = x := by
  exact Quotient.out_eq x

/-- Every chosen representative has support four. -/
lemma supportSize4_canonicalRep (x : NonV0Orbit) :
    supportSize4 (canonicalRep x) = 4 := by
  exact (canonicalRepWithProperty x).property.1

/-- Every chosen representative lies outside `V₀`. -/
lemma not_memV0_canonicalRep (x : NonV0Orbit) :
    ¬ MemV0 F3 (canonicalRep x) := by
  exact (canonicalRepWithProperty x).property.2

/-- Restricted orbit relations embed in the ambient corrected relation. -/
lemma eqvGen_nonV0Step_to_paper {α β : NonV0Support4}
    (h : Relation.EqvGen nonV0Step α β) :
    Relation.EqvGen (g4StepPaper F3) α.1 β.1 := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ hab
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A vector is related to the representative of its own restricted orbit. -/
lemma paperRelation_canonicalRep (α : NonV0Support4) :
    Relation.EqvGen (g4StepPaper F3) α.1
      (canonicalRep (Quotient.mk nonV0Setoid α)) := by
  have hq : Quotient.mk nonV0Setoid α =
      Quotient.mk nonV0Setoid
        (canonicalRepWithProperty (Quotient.mk nonV0Setoid α)) :=
    (mk_canonicalRepWithProperty (Quotient.mk nonV0Setoid α)).symm
  have hrel : Relation.EqvGen nonV0Step α
      (canonicalRepWithProperty (Quotient.mk nonV0Setoid α)) :=
    Quotient.exact hq
  exact eqvGen_nonV0Step_to_paper hrel

/-- The explicit finite transversal of all non-`V₀` support-four orbits. -/
noncomputable def canonicalReps : List (P4c F3) := by
  classical
  exact (Finset.univ : Finset NonV0Orbit).toList.map canonicalRep

/-- The representative-selection function is injective. -/
lemma canonicalRep_injective : Function.Injective canonicalRep := by
  exact Subtype.coe_injective.comp Quotient.out_injective

/-- The canonical transversal is duplicate-free. -/
lemma canonicalReps_nodup : canonicalReps.Nodup := by
  classical
  exact List.Nodup.map canonicalRep_injective (Finset.nodup_toList _)

/-- Its length is exactly the number of restricted corrected orbits. -/
lemma canonicalReps_length : canonicalReps.length = Nat.card NonV0Orbit := by
  classical
  rw [canonicalReps, List.length_map, Finset.length_toList, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- Membership in the canonical list is just membership of its orbit index. -/
lemma mem_canonicalReps (x : NonV0Orbit) : canonicalRep x ∈ canonicalReps := by
  classical
  rw [canonicalReps, List.mem_map]
  exact ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩

/-- Every non-`V₀` support-four vector is covered by the canonical list. -/
theorem support4OrbitCoverage_canonicalReps :
    Support4OrbitCoverage canonicalReps := by
  intro α hs hV
  let a : NonV0Support4 := ⟨α, hs, hV⟩
  let x : NonV0Orbit := Quotient.mk nonV0Setoid a
  refine ⟨canonicalRep x, mem_canonicalReps x, ?_⟩
  exact paperRelation_canonicalRep a

/-- Semantic positivity of every vector in a representative list. -/
def PositiveList (reps : List (P4c F3)) : Prop :=
  ∀ β ∈ reps, IsFZPD4 β

/-- Checked certificates prove semantic list positivity. -/
lemma positiveList_of_certifiedList {reps : List (P4c F3)}
    (h : CertifiedList reps) : PositiveList reps := by
  intro β hβ
  exact isFZPD4_of_certifiedPositive (h β hβ)

/-- The remaining `MemV0` implication is exactly semantic positivity of the
canonical transversal.  Neither direction assumes a numerical orbit census. -/
theorem memV0_implication_iff_positiveList_canonicalReps :
    (∀ α : P4c F3, supportSize4 α = 4 → ¬ IsFZPD4 α → MemV0 F3 α) ↔
      PositiveList canonicalReps := by
  constructor
  · intro hV0 β hβ
    rw [canonicalReps, List.mem_map] at hβ
    obtain ⟨x, _hx, rfl⟩ := hβ
    by_contra hneg
    exact not_memV0_canonicalRep x
      (hV0 (canonicalRep x) (supportSize4_canonicalRep x) hneg)
  · intro hpos α hs hneg
    by_contra hV
    obtain ⟨β, hβ, hrel⟩ := support4OrbitCoverage_canonicalReps α hs hV
    exact hneg ((ExactCountCertificate.isFZPD4_iff_of_eqvGen hrel).mp (hpos β hβ))

/-- Positivity of one vector per restricted orbit proves the complete
support-four paper statement. -/
theorem statement_support4_f3_of_positiveList_canonicalReps
    (hpos : PositiveList canonicalReps) : Statement_support4_f3 := by
  apply Support4.statement_support4_f3_of_memV0
  exact memV0_implication_iff_positiveList_canonicalReps.mpr hpos

/-- Checked positivity of one vector per restricted orbit proves the complete
support-four paper statement. -/
theorem statement_support4_f3_of_canonicalReps
    (hpos : CertifiedList canonicalReps) : Statement_support4_f3 := by
  exact statement_support4_f3_of_positiveList_canonicalReps
    (positiveList_of_certifiedList hpos)

/-- An indexed form of the same reduction, convenient for block certificates. -/
theorem statement_support4_f3_of_canonicalRepPositive
    (hpos : ∀ x : NonV0Orbit, CertifiedPositive (canonicalRep x)) :
    Statement_support4_f3 := by
  apply statement_support4_f3_of_canonicalReps
  intro β hβ
  rw [canonicalReps, List.mem_map] at hβ
  obtain ⟨x, _hx, rfl⟩ := hβ
  exact hpos x

/-- Scalar multiplication preserves membership in `V₀` in both directions. -/
lemma memV0_smul_iff {c : F3} (hc : c ≠ 0) (α : P4c F3) :
    MemV0 F3 (c • α) ↔ MemV0 F3 α := by
  constructor
  · intro h
    have h' := (V0Space F3).smul_mem c⁻¹ h
    change MemV0 F3 (c⁻¹ • (c • α)) at h'
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'
  · intro h
    exact (V0Space F3).smul_mem c h

/-- Membership in `V₀` is transported across projective equality. -/
lemma memV0_of_projective_eq {α β : P4c F3}
    (h : Quotient.mk (projSetoid4 F3) α = Quotient.mk (projSetoid4 F3) β)
    (hβ : MemV0 F3 β) : MemV0 F3 α := by
  obtain ⟨c, hc, rfl⟩ := Quotient.exact h
  exact (memV0_smul_iff hc α).mp hβ

/-- Every scalar-blind support-four vector is negative, by the proved
six-representative classification. -/
theorem not_isFZPD4_of_support4_memV0 {α : P4c F3}
    (hs : supportSize4 α = 4) (hV0 : MemV0 F3 α) : ¬ IsFZPD4 α := by
  have hcard : (SupportF3.support4 α).card = 4 := by
    rw [← SupportF3.supportSize4_eq_card_support4]
    exact hs
  obtain ⟨c, k, hc, hα⟩ := Support4.eq_smul_negRep_of_memV0 α hcard hV0
  rw [hα]
  exact (not_congr (ExactCountCertificate.isFZPD4_smul_iff hc
    (Support4.negRep k))).mpr (Support4.not_isFZPD4_negRep k)

/-- A canonical representative is nonzero because its support has size four. -/
lemma canonicalRep_ne_zero (x : NonV0Orbit) : canonicalRep x ≠ 0 := by
  intro hz
  have hzero := (SupportF3.supportSize4_eq_zero_iff (canonicalRep x)).mpr hz
  rw [supportSize4_canonicalRep] at hzero
  exact Nat.noConfusion hzero

/-- The full projective support-four stratum. -/
abbrev Support4Point := {x : Quotient (projSetoid4 F3) //
  ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧
    Quotient.mk (projSetoid4 F3) α = x}

/-- Projective support-four points with a scalar-blind representative. -/
abbrev V0Point := {x : Quotient (projSetoid4 F3) //
  ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧ MemV0 F3 α ∧
    Quotient.mk (projSetoid4 F3) α = x}

/-- Projective support-four points with a non-scalar-blind representative. -/
abbrev NonV0Point := {x : Quotient (projSetoid4 F3) //
  ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧ ¬ MemV0 F3 α ∧
    Quotient.mk (projSetoid4 F3) α = x}

/-- The scalar-blind projective points are exactly the six known negative
points; negativity is automatic by `not_isFZPD4_of_support4_memV0`. -/
def v0PointEquivNeg : V0Point ≃ Support4.V0NegPoint := by
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro x
  constructor
  · rintro ⟨α, hα0, hs, hV0, hx⟩
    exact ⟨α, hα0, hs, hV0, hx, not_isFZPD4_of_support4_memV0 hs hV0⟩
  · rintro ⟨α, hα0, hs, hV0, hx, _hneg⟩
    exact ⟨α, hα0, hs, hV0, hx⟩

/-- There are exactly six scalar-blind support-four projective points. -/
theorem natCard_v0Point : Nat.card V0Point = 6 := by
  exact (Nat.card_congr v0PointEquivNeg).trans Support4.natCard_v0NegPoint

/-- Scalar-blind points viewed inside the full support-four stratum. -/
abbrev V0Subpoint := {x : Support4Point //
  ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧ MemV0 F3 α ∧
    Quotient.mk (projSetoid4 F3) α = x.1}

/-- The complementary subtype inside the full support-four stratum. -/
abbrev NonV0Subpoint := {x : Support4Point //
  ¬ ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧ MemV0 F3 α ∧
    Quotient.mk (projSetoid4 F3) α = x.1}

/-- A chosen ordinary representative of a full support-four point. -/
noncomputable def support4Rep (x : Support4Point) : P4c F3 :=
  Classical.choose x.2

/-- The specification of `support4Rep`. -/
lemma support4Rep_spec (x : Support4Point) :
    support4Rep x ≠ 0 ∧ supportSize4 (support4Rep x) = 4 ∧
      Quotient.mk (projSetoid4 F3) (support4Rep x) = x.1 := by
  exact Classical.choose_spec x.2

/-- A chosen representative of a scalar-blind support-four point. -/
noncomputable def v0Rep (x : V0Point) : P4c F3 :=
  Classical.choose x.2

/-- The specification of `v0Rep`. -/
lemma v0Rep_spec (x : V0Point) :
    v0Rep x ≠ 0 ∧ supportSize4 (v0Rep x) = 4 ∧ MemV0 F3 (v0Rep x) ∧
      Quotient.mk (projSetoid4 F3) (v0Rep x) = x.1 := by
  exact Classical.choose_spec x.2

/-- A chosen representative of a non-scalar-blind support-four point. -/
noncomputable def nonV0Rep (x : NonV0Point) : P4c F3 :=
  Classical.choose x.2

/-- The specification of `nonV0Rep`. -/
lemma nonV0Rep_spec (x : NonV0Point) :
    nonV0Rep x ≠ 0 ∧ supportSize4 (nonV0Rep x) = 4 ∧ ¬ MemV0 F3 (nonV0Rep x) ∧
      Quotient.mk (projSetoid4 F3) (nonV0Rep x) = x.1 := by
  exact Classical.choose_spec x.2

/-- The nested scalar-blind subtype is equivalent to `V0Point`. -/
noncomputable def v0SubpointEquiv : V0Subpoint ≃ V0Point where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x :=
    let h := v0Rep_spec x
    ⟨⟨x.1, ⟨v0Rep x, h.1, h.2.1, h.2.2.2⟩⟩,
      ⟨v0Rep x, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  left_inv x := by exact Subtype.ext rfl
  right_inv x := by exact Subtype.ext rfl

/-- The nested complement is equivalent to the non-`V₀` projective stratum. -/
noncomputable def nonV0SubpointEquiv : NonV0Subpoint ≃ NonV0Point where
  toFun x :=
    let h := support4Rep_spec x.1
    ⟨x.1.1, ⟨support4Rep x.1, h.1, h.2.1,
      fun hV0 => x.2 ⟨support4Rep x.1, h.1, h.2.1, hV0, h.2.2⟩, h.2.2⟩⟩
  invFun x := by
    let h := nonV0Rep_spec x
    refine ⟨⟨x.1, ⟨nonV0Rep x, h.1, h.2.1, h.2.2.2⟩⟩, ?_⟩
    rintro ⟨β, _hβ0, _hsβ, hVβ, hβx⟩
    exact h.2.2.1 (memV0_of_projective_eq (h.2.2.2.trans hβx.symm) hVβ)
  left_inv x := by exact Subtype.ext rfl
  right_inv x := by exact Subtype.ext rfl

/-- The proved total and the six scalar-blind points give exactly `85002`
non-`V₀` projective support-four points. -/
theorem natCard_nonV0Point : Nat.card NonV0Point = 85002 := by
  classical
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun x : Support4Point =>
    ∃ α : P4c F3, α ≠ 0 ∧ supportSize4 α = 4 ∧ MemV0 F3 α ∧
      Quotient.mk (projSetoid4 F3) α = x.1))
  rw [Nat.card_sum, Nat.card_congr v0SubpointEquiv,
    Nat.card_congr nonV0SubpointEquiv, natCard_v0Point,
    SupportF3.paper_support4_total] at hsplit
  have harith : 6 + 85002 = 85008 := by exact of_decide_eq_true rfl
  exact Nat.add_left_cancel (hsplit.trans harith.symm)

/-- The projective point represented by a canonical restricted orbit. -/
noncomputable def canonicalPoint (x : NonV0Orbit) : NonV0Point :=
  ⟨Quotient.mk (projSetoid4 F3) (canonicalRep x),
    ⟨canonicalRep x, canonicalRep_ne_zero x, supportSize4_canonicalRep x,
      not_memV0_canonicalRep x, rfl⟩⟩

/-- Distinct restricted orbits have distinct projective canonical points:
projective equality itself is a scaling generator of the restricted relation. -/
lemma canonicalPoint_injective : Function.Injective canonicalPoint := by
  intro x y hxy
  have hq : Quotient.mk (projSetoid4 F3) (canonicalRep x) =
      Quotient.mk (projSetoid4 F3) (canonicalRep y) := congrArg Subtype.val hxy
  obtain ⟨c, hc, hrel⟩ := Quotient.exact hq
  have hstep : nonV0Step (canonicalRepWithProperty x)
      (canonicalRepWithProperty y) := Or.inl ⟨c, hc, hrel⟩
  have hquot : Quotient.mk nonV0Setoid (canonicalRepWithProperty x) =
      Quotient.mk nonV0Setoid (canonicalRepWithProperty y) :=
    Quotient.sound (Relation.EqvGen.rel _ _ hstep)
  rw [mk_canonicalRepWithProperty, mk_canonicalRepWithProperty] at hquot
  exact hquot

/-- The restricted orbit count is bounded by the exact non-`V₀` projective
count, with no unproved orbit census. -/
theorem natCard_nonV0Orbit_le_85002 : Nat.card NonV0Orbit ≤ 85002 := by
  calc
    Nat.card NonV0Orbit ≤ Nat.card NonV0Point :=
      Nat.card_le_card_of_injective canonicalPoint canonicalPoint_injective
    _ = 85002 := natCard_nonV0Point

/-- The canonical transversal has at most `85002` entries. -/
theorem canonicalReps_length_le_85002 : canonicalReps.length ≤ 85002 := by
  rw [canonicalReps_length]
  exact natCard_nonV0Orbit_le_85002

end Zpd.FzpdM2.Sparse4

#print axioms Zpd.FzpdM2.Sparse4.NonV0Support4
#print axioms Zpd.FzpdM2.Sparse4.nonV0Step
#print axioms Zpd.FzpdM2.Sparse4.nonV0Setoid
#print axioms Zpd.FzpdM2.Sparse4.NonV0Orbit
#print axioms Zpd.FzpdM2.Sparse4.canonicalRepWithProperty
#print axioms Zpd.FzpdM2.Sparse4.canonicalRep
#print axioms Zpd.FzpdM2.Sparse4.mk_canonicalRepWithProperty
#print axioms Zpd.FzpdM2.Sparse4.supportSize4_canonicalRep
#print axioms Zpd.FzpdM2.Sparse4.not_memV0_canonicalRep
#print axioms Zpd.FzpdM2.Sparse4.eqvGen_nonV0Step_to_paper
#print axioms Zpd.FzpdM2.Sparse4.paperRelation_canonicalRep
#print axioms Zpd.FzpdM2.Sparse4.canonicalReps
#print axioms Zpd.FzpdM2.Sparse4.canonicalRep_injective
#print axioms Zpd.FzpdM2.Sparse4.canonicalReps_nodup
#print axioms Zpd.FzpdM2.Sparse4.canonicalReps_length
#print axioms Zpd.FzpdM2.Sparse4.mem_canonicalReps
#print axioms Zpd.FzpdM2.Sparse4.support4OrbitCoverage_canonicalReps
#print axioms Zpd.FzpdM2.Sparse4.PositiveList
#print axioms Zpd.FzpdM2.Sparse4.positiveList_of_certifiedList
#print axioms Zpd.FzpdM2.Sparse4.memV0_implication_iff_positiveList_canonicalReps
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_positiveList_canonicalReps
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_canonicalReps
#print axioms Zpd.FzpdM2.Sparse4.statement_support4_f3_of_canonicalRepPositive
#print axioms Zpd.FzpdM2.Sparse4.memV0_smul_iff
#print axioms Zpd.FzpdM2.Sparse4.memV0_of_projective_eq
#print axioms Zpd.FzpdM2.Sparse4.not_isFZPD4_of_support4_memV0
#print axioms Zpd.FzpdM2.Sparse4.canonicalRep_ne_zero
#print axioms Zpd.FzpdM2.Sparse4.Support4Point
#print axioms Zpd.FzpdM2.Sparse4.V0Point
#print axioms Zpd.FzpdM2.Sparse4.NonV0Point
#print axioms Zpd.FzpdM2.Sparse4.v0PointEquivNeg
#print axioms Zpd.FzpdM2.Sparse4.natCard_v0Point
#print axioms Zpd.FzpdM2.Sparse4.V0Subpoint
#print axioms Zpd.FzpdM2.Sparse4.NonV0Subpoint
#print axioms Zpd.FzpdM2.Sparse4.support4Rep
#print axioms Zpd.FzpdM2.Sparse4.support4Rep_spec
#print axioms Zpd.FzpdM2.Sparse4.v0Rep
#print axioms Zpd.FzpdM2.Sparse4.v0Rep_spec
#print axioms Zpd.FzpdM2.Sparse4.nonV0Rep
#print axioms Zpd.FzpdM2.Sparse4.nonV0Rep_spec
#print axioms Zpd.FzpdM2.Sparse4.v0SubpointEquiv
#print axioms Zpd.FzpdM2.Sparse4.nonV0SubpointEquiv
#print axioms Zpd.FzpdM2.Sparse4.natCard_nonV0Point
#print axioms Zpd.FzpdM2.Sparse4.canonicalPoint
#print axioms Zpd.FzpdM2.Sparse4.canonicalPoint_injective
#print axioms Zpd.FzpdM2.Sparse4.natCard_nonV0Orbit_le_85002
#print axioms Zpd.FzpdM2.Sparse4.canonicalReps_length_le_85002
