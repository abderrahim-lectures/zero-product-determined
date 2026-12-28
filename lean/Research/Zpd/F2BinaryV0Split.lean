import Research.Zpd.FzpdM2ExactCountCertificates
import Research.Zpd.FzpdM2V0F3Core
import Research.Zpd.FzpdM2F2Deg4Orbits

/-!
# The scalar-blind split of the binary negative-orbit census

The full corrected `G₄` relation and its restriction to `V₀` have the same
four generators.  We prove that scalar-blindness is invariant along every full
orbit and that the induced map of quotient types is injective.  Consequently,
the full negative orbits with a scalar-blind representative are equivalent to
the canonical negative `V₀` orbits.  Taking the complementary subtype gives a
two-way split of `g4NegOrbitCountPaper`.

The final numerical corollary is conditional on the two remaining counts,
`13` inside `V₀` and `454` outside it.  Neither numerical input is asserted.
-/

open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.BinaryV0Split

variable {F : Type*} [Field F]

/-- The full negative corrected-orbit type used by `g4NegOrbitCountPaper`. -/
abbrev FullNegativeOrbit (F : Type*) [Field F] :=
  {x : Quotient (g4OrbitSetoidPaper F) //
    ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x ∧ ¬ IsFZPD4 α}

/-- A negative full orbit has a scalar-blind representative. -/
def HasV0Representative (x : FullNegativeOrbit F) : Prop :=
  ∃ α : P4c F, Quotient.mk (g4OrbitSetoidPaper F) α = x.1 ∧ MemV0 F α

/-- The part of the full negative census lying in the scalar-blind subspace. -/
abbrev FullV0NegativeOrbit (F : Type*) [Field F] :=
  {x : FullNegativeOrbit F // HasV0Representative x}

/-- The complementary part of the full negative census. -/
abbrev OutsideV0NegativeOrbit (F : Type*) [Field F] :=
  {x : FullNegativeOrbit F // ¬ HasV0Representative x}

/-- The canonical negative-orbit type used by `v0NegOrbitCountPaper`. -/
abbrev CanonicalV0NegativeOrbit (F : Type*) [Field F] :=
  {x : Quotient (g4OrbitSetoidV0Paper F) //
    ∃ α : V0Space F, Quotient.mk (g4OrbitSetoidV0Paper F) α = x ∧
      ¬ IsFZPD4 (α : P4c F)}

/-- Relabelling is involutive up to its inverse group element. -/
lemma paperRelabel4_inverse_memV0 (π : Equiv.Perm (Fin 4)) (α : P4c F)
    (h : MemV0 F (paperRelabel4 π α)) : MemV0 F α := by
  have hi := Zpd.FZPDM2.V0F3.paperRelabel4_memV0 π⁻¹ _ h
  have he : paperRelabel4 π⁻¹ (paperRelabel4 π α) = α := by
    rw [paperRelabel4_eq_actG4, paperRelabel4_eq_actG4, ← actG4_mul_apply]
    have hg : ((π⁻¹, 1) * (π, 1) : G4Paper) = 1 := by
      apply Prod.ext <;> simp
    rw [hg, actG4_one_apply]
  rw [he] at hi
  exact hi

/-- Reversal is its own inverse, also for the scalar-blind predicate. -/
lemma rev4_rev_memV0 (α : P4c F) (h : MemV0 F (rev4 α)) : MemV0 F α := by
  have hi := Zpd.FZPDM2.V0F3.rev4_memV0 _ h
  have he : rev4 (rev4 α) = α := by
    rw [paperRev4_eq_actG4, paperRev4_eq_actG4, ← actG4_mul_apply]
    have hg : (((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) *
        ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1) : G4Paper) = 1 := by
      apply Prod.ext
      · rfl
      · exact Equiv.swap_mul_self 0 1
    rw [hg, actG4_one_apply]
  rw [he] at hi
  exact hi

/-- Every full corrected-orbit generator preserves and reflects `MemV0`. -/
lemma memV0_iff_of_g4StepPaper {α β : P4c F}
    (h : g4StepPaper F α β) : MemV0 F β ↔ MemV0 F α := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · constructor
    · intro hmem
      have hi := (V0Space F).smul_mem c⁻¹ hmem
      rw [inv_smul_smul₀ hc] at hi
      exact hi
    · intro hmem
      exact (V0Space F).smul_mem c hmem
  · constructor
    · exact paperRelabel4_inverse_memV0 π α
    · exact Zpd.FZPDM2.V0F3.paperRelabel4_memV0 π α
  · constructor
    · exact rev4_rev_memV0 α
    · exact Zpd.FZPDM2.V0F3.rev4_memV0 α
  · constructor
    · intro hmem
      have hs : s4Coeff F ∈ V0Space F := Zpd.FZPDM2.V0Dim.s4Coeff_mem_V0Space F
      have hi := (V0Space F).add_mem hmem ((V0Space F).neg_mem hs)
      change α ∈ V0Space F
      simpa only [add_neg_cancel_right] using hi
    · intro hmem
      exact (V0Space F).add_mem hmem (Zpd.FZPDM2.V0Dim.s4Coeff_mem_V0Space F)

/-- Scalar-blindness is constant on an entire full corrected orbit. -/
lemma memV0_iff_of_eqvGen {α β : P4c F}
    (h : Relation.EqvGen (g4StepPaper F) α β) : MemV0 F β ↔ MemV0 F α := by
  induction h with
  | refl => exact Iff.rfl
  | rel _ _ hstep => exact memV0_iff_of_g4StepPaper hstep
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- A full-relation step between scalar-blind vectors is a `V₀` relation step. -/
lemma g4StepV0_of_full {α β : V0Space F}
    (h : g4StepPaper F (α : P4c F) (β : P4c F)) : g4StepV0Paper F α β := by
  rcases h with ⟨c, hc, hβ⟩ | ⟨π, hβ⟩ | hβ | hβ
  · exact Or.inl ⟨c, hc, hβ⟩
  · exact Or.inr (Or.inl ⟨π, hβ⟩)
  · exact Or.inr (Or.inr (Or.inl hβ))
  · exact Or.inr (Or.inr (Or.inr hβ))

/-- Every `V₀` relation step is a full-relation step on the underlying vectors. -/
lemma g4StepFull_of_v0 {α β : V0Space F}
    (h : g4StepV0Paper F α β) : g4StepPaper F (α : P4c F) (β : P4c F) := by
  rcases h with ⟨c, hc, hβ⟩ | ⟨π, hβ⟩ | hβ | hβ
  · exact Or.inl ⟨c, hc, hβ⟩
  · exact Or.inr (Or.inl ⟨π, hβ⟩)
  · exact Or.inr (Or.inr (Or.inl hβ))
  · exact Or.inr (Or.inr (Or.inr hβ))

/-- A `V₀` orbit path lifts to a full orbit path. -/
lemma eqvGen_full_of_v0 {α β : V0Space F}
    (h : Relation.EqvGen (g4StepV0Paper F) α β) :
    Relation.EqvGen (g4StepPaper F) (α : P4c F) (β : P4c F) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (g4StepFull_of_v0 hstep)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A full orbit path between scalar-blind vectors reflects to a `V₀` path.
The induction explicitly carries scalar-blindness at every intermediate node. -/
lemma eqvGen_v0_of_full {α β : V0Space F}
    (h : Relation.EqvGen (g4StepPaper F) (α : P4c F) (β : P4c F)) :
    Relation.EqvGen (g4StepV0Paper F) α β := by
  have aux : ∀ {x y : P4c F}, Relation.EqvGen (g4StepPaper F) x y →
      ∀ (hx : MemV0 F x) (hy : MemV0 F y),
        Relation.EqvGen (g4StepV0Paper F) (⟨x, hx⟩ : V0Space F) ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | refl =>
        intro hx hy
        exact Relation.EqvGen.refl _
    | rel a b hab =>
        intro ha hb
        exact Relation.EqvGen.rel _ _ (g4StepV0_of_full hab)
    | symm a b _ ih =>
        intro ha hb
        exact Relation.EqvGen.symm _ _ (ih hb ha)
    | trans a b c hab _ ih₁ ih₂ =>
        intro ha hc
        have hb : MemV0 F b := (memV0_iff_of_eqvGen hab).mpr ha
        exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb) (ih₂ hb hc)
  exact aux h α.property β.property

/-- Inclusion of scalar-blind vectors induces a map of corrected orbit types. -/
def v0QuotientToFull : Quotient (g4OrbitSetoidV0Paper F) →
    Quotient (g4OrbitSetoidPaper F) :=
  Quotient.map' (fun α : V0Space F => (α : P4c F))
    (fun _ _ h => eqvGen_full_of_v0 h)

/-- The quotient inclusion is injective by reflection of full orbit paths. -/
lemma v0QuotientToFull_injective : Function.Injective (v0QuotientToFull (F := F)) := by
  intro q₁ q₂
  induction q₁ using Quotient.inductionOn with
  | _ a =>
    induction q₂ using Quotient.inductionOn with
    | _ b =>
      intro h
      apply Quotient.sound
      apply eqvGen_v0_of_full
      exact Quotient.exact h

/-- Send a canonical negative `V₀` orbit to the scalar-blind part of the full census. -/
noncomputable def canonicalToFullV0 (x : CanonicalV0NegativeOrbit F) : FullV0NegativeOrbit F :=
  let α : V0Space F := Classical.choose x.2
  have hα : Quotient.mk (g4OrbitSetoidV0Paper F) α = x.1 ∧
      ¬ IsFZPD4 (α : P4c F) := Classical.choose_spec x.2
  ⟨⟨v0QuotientToFull x.1,
      ⟨(α : P4c F), congrArg v0QuotientToFull hα.1, hα.2⟩⟩,
    ⟨(α : P4c F), congrArg v0QuotientToFull hα.1, α.property⟩⟩

/-- The underlying full quotient class of `canonicalToFullV0` is just the inclusion. -/
@[simp] lemma canonicalToFullV0_quotient (x : CanonicalV0NegativeOrbit F) :
    (canonicalToFullV0 x).1.1 = v0QuotientToFull x.1 := rfl

/-- The canonical and full scalar-blind negative-orbit types are equivalent. -/
lemma canonicalToFullV0_bijective : Function.Bijective (canonicalToFullV0 (F := F)) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply v0QuotientToFull_injective
    have hq := congrArg (fun z : FullV0NegativeOrbit F => z.1.1) hxy
    simp only [canonicalToFullV0_quotient] at hq
    exact hq
  · rintro ⟨⟨q, hqneg⟩, α, hαq, hV0⟩
    have hnegα : ¬ IsFZPD4 α :=
      (Zpd.FzpdM2.ExactCountCertificate.negative_orbit_witness_iff α hαq).mp hqneg
    let a : V0Space F := ⟨α, hV0⟩
    let y : CanonicalV0NegativeOrbit F :=
      ⟨Quotient.mk (g4OrbitSetoidV0Paper F) a, ⟨a, rfl, hnegα⟩⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change v0QuotientToFull (Quotient.mk (g4OrbitSetoidV0Paper F) a) = q
    exact hαq

/-- The equivalence of the two scalar-blind negative-orbit presentations. -/
noncomputable def v0NegativeEquiv :
    CanonicalV0NegativeOrbit F ≃ FullV0NegativeOrbit F :=
  Equiv.ofBijective canonicalToFullV0 canonicalToFullV0_bijective

/-- The full scalar-blind part has the canonical `V₀` negative cardinality. -/
theorem natCard_fullV0NegativeOrbit :
    Nat.card (FullV0NegativeOrbit F) = v0NegOrbitCountPaper F := by
  rw [v0NegOrbitCountPaper]
  exact (Nat.card_congr (v0NegativeEquiv (F := F))).symm

/-- The full negative census splits into its scalar-blind and complementary parts. -/
theorem g4NegOrbitCountPaper_eq_v0Neg_add_outside [Finite F] :
    g4NegOrbitCountPaper F = v0NegOrbitCountPaper F +
      Nat.card (OutsideV0NegativeOrbit F) := by
  classical
  calc
    g4NegOrbitCountPaper F =
        Nat.card (FullV0NegativeOrbit F ⊕ OutsideV0NegativeOrbit F) := by
      rw [g4NegOrbitCountPaper]
      exact (Nat.card_congr (Equiv.sumCompl (HasV0Representative (F := F)))).symm
    _ = Nat.card (FullV0NegativeOrbit F) + Nat.card (OutsideV0NegativeOrbit F) :=
      Nat.card_sum
    _ = v0NegOrbitCountPaper F + Nat.card (OutsideV0NegativeOrbit F) := by
      rw [natCard_fullV0NegativeOrbit]

/-- If the two split counts are `13` and `454`, the binary negative count is `467`. -/
theorem g4NegOrbitCountPaper_467_of_split_counts
    (hV0 : v0NegOrbitCountPaper (ZMod 2) = 13)
    (hOutside : Nat.card (OutsideV0NegativeOrbit (ZMod 2)) = 454) :
    g4NegOrbitCountPaper (ZMod 2) = 467 := by
  calc
    g4NegOrbitCountPaper (ZMod 2) = v0NegOrbitCountPaper (ZMod 2) +
        Nat.card (OutsideV0NegativeOrbit (ZMod 2)) :=
      g4NegOrbitCountPaper_eq_v0Neg_add_outside
    _ = 13 + 454 := congrArg₂ (· + ·) hV0 hOutside
    _ = 467 := by rfl

/-- The corrected binary degree-four theorem follows from the two split counts.
The total orbit conjunct is the existing unconditional theorem. -/
theorem paper_f2_deg4_fixed_of_split_counts
    (hV0 : v0NegOrbitCountPaper (ZMod 2) = 13)
    (hOutside : Nat.card (OutsideV0NegativeOrbit (ZMod 2)) = 454) :
    Statement_f2_deg4_fixed := by
  exact ⟨Zpd.FZPDM2.OrbitDeg4F2.paper_f2_deg4_total,
    g4NegOrbitCountPaper_467_of_split_counts hV0 hOutside⟩

#print axioms Zpd.FzpdM2.BinaryV0Split.HasV0Representative
#print axioms Zpd.FzpdM2.BinaryV0Split.paperRelabel4_inverse_memV0
#print axioms Zpd.FzpdM2.BinaryV0Split.rev4_rev_memV0
#print axioms Zpd.FzpdM2.BinaryV0Split.memV0_iff_of_g4StepPaper
#print axioms Zpd.FzpdM2.BinaryV0Split.memV0_iff_of_eqvGen
#print axioms Zpd.FzpdM2.BinaryV0Split.g4StepV0_of_full
#print axioms Zpd.FzpdM2.BinaryV0Split.g4StepFull_of_v0
#print axioms Zpd.FzpdM2.BinaryV0Split.eqvGen_full_of_v0
#print axioms Zpd.FzpdM2.BinaryV0Split.eqvGen_v0_of_full
#print axioms Zpd.FzpdM2.BinaryV0Split.v0QuotientToFull
#print axioms Zpd.FzpdM2.BinaryV0Split.v0QuotientToFull_injective
#print axioms Zpd.FzpdM2.BinaryV0Split.canonicalToFullV0
#print axioms Zpd.FzpdM2.BinaryV0Split.canonicalToFullV0_quotient
#print axioms Zpd.FzpdM2.BinaryV0Split.canonicalToFullV0_bijective
#print axioms Zpd.FzpdM2.BinaryV0Split.v0NegativeEquiv
#print axioms Zpd.FzpdM2.BinaryV0Split.natCard_fullV0NegativeOrbit
#print axioms Zpd.FzpdM2.BinaryV0Split.g4NegOrbitCountPaper_eq_v0Neg_add_outside
#print axioms Zpd.FzpdM2.BinaryV0Split.g4NegOrbitCountPaper_467_of_split_counts
#print axioms Zpd.FzpdM2.BinaryV0Split.paper_f2_deg4_fixed_of_split_counts

end Zpd.FzpdM2.BinaryV0Split
