import Research.Zpd.FzpdM2OrbitInfrastructure

/-!
# Quotient bridge and Burnside formula for the degree-three orbit count

The infrastructure module supplies the corrected action and its computable
model.  Here we identify the paper's nonzero `EqvGen` classes with group
orbits, then apply Mathlib's Burnside lemma.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

variable {F : Type*} [Field F]

/-- The subtype of paper quotient classes having a nonzero representative. -/
abbrev PaperOrbits (F : Type*) [Field F] :=
  {x : Quotient (Relation.EqvGen.setoid (g3StepPaper F)) //
    ∃ α : P3c F, α ≠ 0 ∧
      Quotient.mk (Relation.EqvGen.setoid (g3StepPaper F)) α = x}

/-- The quotient of nonzero vectors by the full scaled action. -/
abbrev OrbitQuotient (F : Type*) [Field F] :=
  Quotient (MulAction.orbitRel (Fˣ × G3Paper) (X F))

/-- Send a full-group orbit to the corresponding paper `EqvGen` class.
The lift is well-defined by the infrastructure's `eqvGen_iff_orbit` theorem. -/
noncomputable def orbitQuotientToPaper (F : Type*) [Field F] :
    OrbitQuotient F → PaperOrbits F :=
  fun q => Quotient.liftOn' q
    (fun a : X F =>
      ⟨Quotient.mk (Relation.EqvGen.setoid (g3StepPaper F)) a.1,
        ⟨a.1, a.2, rfl⟩⟩)
    (by
      intro a b hab
      apply Subtype.ext
      apply Quotient.sound
      exact (eqvGen_iff_orbit a b).mpr hab)

/-- The orbit-to-paper map is bijective.  Injectivity uses quotient exactness;
surjectivity uses the nonzero representative stored in each paper class. -/
lemma orbitQuotientToPaper_bijective (F : Type*) [Field F] :
    Function.Bijective (orbitQuotientToPaper F) := by
  constructor
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | _ a =>
      induction q₂ using Quotient.inductionOn with
      | _ b =>
        apply Quotient.sound
        apply (eqvGen_iff_orbit a b).mp
        exact Quotient.exact (congrArg Subtype.val h)
  · rintro ⟨x, α, hα, hx⟩
    refine ⟨Quotient.mk (MulAction.orbitRel (Fˣ × G3Paper) (X F)) ⟨α, hα⟩, ?_⟩
    apply Subtype.ext
    exact hx

/-- The paper's projective orbit type is equivalent to the full-group orbit
quotient. -/
noncomputable def paperOrbitEquiv (F : Type*) [Field F] :
    OrbitQuotient F ≃ PaperOrbits F :=
  Equiv.ofBijective (orbitQuotientToPaper F) (orbitQuotientToPaper_bijective F)

/-- The computable scaled action agrees with the action used on `X F`. -/
lemma actFullComp_eq_actFull (h : Fˣ × G3Paper) (v : P3c F) :
    actFullComp h v = actFull h v := by
  rw [actFullComp, actFull, actG3Comp_eq]

/-- Fixed points in the computable model are the same as `fixedBy` for the
full action on nonzero vectors. -/
noncomputable def fixedCompEquivFixedBy (h : Fˣ × G3Paper) :
    FixedComp F h ≃ MulAction.fixedBy (X F) h := by
  apply Equiv.subtypeEquivRight
  intro x
  change (actFullComp h x.1 = x.1 ↔ h • x = x)
  rw [actFullComp_eq_actFull]
  constructor
  · intro hx
    apply Subtype.ext
    exact hx
  · intro hx
    exact congrArg Subtype.val hx

/-- The computable fixed cardinality is the `fixedBy` cardinality used by
Burnside's lemma. -/
lemma fixedCardComp_eq_card_fixedBy (h : Fˣ × G3Paper)
    [Fintype F] [DecidableEq F] :
    fixedCardComp F h = Fintype.card (MulAction.fixedBy (X F) h) := by
  exact Fintype.card_congr (fixedCompEquivFixedBy h)

/-- Burnside's formula in the paper's quotient notation. -/
lemma paperOrbitCount_mul_card_group (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] :
    g3ProjOrbitCountPaper F * Fintype.card (Fˣ × G3Paper) =
      ∑ h : Fˣ × G3Paper, fixedCardComp F h := by
  classical
  have hcard : g3ProjOrbitCountPaper F = Fintype.card (OrbitQuotient F) := by
    rw [g3ProjOrbitCountPaper, Nat.card_congr (paperOrbitEquiv F).symm,
      Nat.card_eq_fintype_card]
  rw [hcard]
  calc
    Fintype.card (OrbitQuotient F) * Fintype.card (Fˣ × G3Paper) =
        ∑ h : Fˣ × G3Paper, Fintype.card (MulAction.fixedBy (X F) h) :=
      (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
        (Fˣ × G3Paper) (X F)).symm
    _ = ∑ h : Fˣ × G3Paper, fixedCardComp F h := by
      apply Finset.sum_congr rfl
      intro h _
      exact (fixedCardComp_eq_card_fixedBy h).symm

end

end Zpd.FZPDM2.OrbitDeg3

#check Nat.mul_left_cancel
#check Nat.mul_right_cancel
#check Nat.eq_of_mul_eq_mul_left
#check Nat.eq_of_mul_eq_mul_right
#check Fintype.card_units
#check GaloisField.card
