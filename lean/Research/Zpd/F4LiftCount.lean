import Research.Zpd.FzpdM2F4Lift
import Research.Zpd.FzpdM2TraceExtension
import Research.Zpd.FzpdM2V0F3Core
import Research.Zpd.FzpdM2ExactCountCertificates

/-!
# Quotient counting for the binary quartic classes over `F₄`

The map on classes proved injective in `FzpdM2F4Lift` identifies the lifted
negative classes with the binary negative classes which do **not** become
positive after base change. Consequently, if `R` is the number of binary
negative classes rescued by the extension, the desired count is `467 - R`.
In particular the numerical theorem `432` is equivalent to the statement
`R = 35`, given the binary negative census `467`.

This file proves the quotient invariance and cardinality identities. It does
not assert either finite census as an assumption or as a theorem.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.F4LiftCount

open Zpd.FzpdM2.F4Lift

variable {F : Type*} [Field F]

/-! ## Invariance and base change -/

/-- Positivity is constant on a corrected `G₄` orbit.  This is the reverse
orientation of the canonical orbit-invariance lemma. -/
lemma isFZPD4_eqvGen_iff {α β : P4c F}
    (h : Relation.EqvGen (g4StepPaper F) α β) :
    IsFZPD4 α ↔ IsFZPD4 β :=
  (ExactCountCertificate.isFZPD4_iff_of_eqvGen h).symm

/-- Base change from `ZMod 2` preserves positivity. -/
lemma isFZPD4_embedF2 [CharP F 2] {α : P4c (ZMod 2)}
    (h : IsFZPD4 α) : IsFZPD4 (embedF2 (F := F) α) := by
  have hgen : IsFZPDGen (coeffP4 α) :=
    (isFZPD4_iff_isFZPDGen_coeffP4 α).mp h
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hmono : IsFZPDGen
      (fun σ : Equiv.Perm (Fin 4) => algebraMap (ZMod 2) F (coeffP4 α σ)) :=
    Zpd.FZPDM2.Monotonicity.statement_monotonicity_proof
      (ZMod 2) F 4 (coeffP4 α) hgen
  have hcoeff : (fun σ : Equiv.Perm (Fin 4) =>
      algebraMap (ZMod 2) F (coeffP4 α σ)) = coeffP4 (embedF2 (F := F) α) := by
    funext σ
    exact algebraMap_coeffP4_eq_embedF2 (F := F) α σ
  rw [hcoeff] at hmono
  exact (isFZPD4_iff_isFZPDGen_coeffP4 (embedF2 (F := F) α)).mpr hmono

/-! ## The three quotient subtypes in the count -/

/-- Binary classes which are negative over `ZMod 2`. -/
abbrev BinaryNegative : Type :=
  {x : Quotient (g4OrbitSetoidPaper (ZMod 2)) //
    ∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = x ∧
      ¬ IsFZPD4 α}

/-- A binary class is rescued when its embedded form is positive. The
existential representative makes this a predicate on the quotient. -/
def RescuedPredicate (F : Type*) [Field F] [CharP F 2]
    (x : Quotient (g4OrbitSetoidPaper (ZMod 2))) : Prop :=
  ∃ α : P4c (ZMod 2), Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α = x ∧
    IsFZPD4 (embedF2 (F := F) α)

/-- Binary negative classes which become positive over `F`. -/
abbrev Rescued (F : Type*) [Field F] [CharP F 2] : Type :=
  {x : BinaryNegative // RescuedPredicate F x.1}

/-- Binary negative classes which remain negative over `F`. -/
abbrev Surviving (F : Type*) [Field F] [CharP F 2] : Type :=
  {x : BinaryNegative // ¬ RescuedPredicate F x.1}

/-- The exact subtype occurring in the second conjunct of
`Statement_f4_lift_fixed`. -/
abbrev BinaryLiftNegative (F : Type*) [Field F] [CharP F 2] : Type _ :=
  {x : Quotient (g4OrbitSetoidPaper F) //
    (∃ α : P4c (ZMod 2),
      Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) α) = x) ∧
    (∃ β : P4c F, Quotient.mk (g4OrbitSetoidPaper F) β = x ∧ ¬ IsFZPD4 β)}

variable [CharP F 2]

/-- Send a surviving binary negative class to its embedded class. -/
noncomputable def survivingToLift : Surviving F → BinaryLiftNegative F := by
  intro x
  refine ⟨f4LiftFn x.1.1, ?_, ?_⟩
  · rcases x.1.property with ⟨α, hα, _⟩
    refine ⟨α, ?_⟩
    change Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) α) =
      f4LiftFn x.1.1
    rw [← hα, f4LiftFn_mk (F := F)]
  · rcases x.1.property with ⟨α, hα, _⟩
    have heq : Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) α) =
        f4LiftFn x.1.1 := by
      rw [← hα, f4LiftFn_mk (F := F)]
    refine ⟨embedF2 (F := F) α, heq, ?_⟩
    intro hpos
    exact x.property ⟨α, hα, hpos⟩

/-- The lift map on surviving classes is injective. -/
lemma survivingToLift_injective : Function.Injective (survivingToLift (F := F)) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  apply f4LiftFn_injective (F := F)
  exact congrArg Subtype.val hxy

/-- Every negative lifted binary class comes from a surviving class. -/
lemma survivingToLift_surjective :
    Function.Surjective (survivingToLift (F := F)) := by
  intro y
  rcases y.property.1 with ⟨α, hαy⟩
  rcases y.property.2 with ⟨β, hβy, hβneg⟩
  have hrel : Relation.EqvGen (g4StepPaper F) (embedF2 (F := F) α) β := by
    change (g4OrbitSetoidPaper F).r _ _
    exact Quotient.exact (hαy.trans hβy.symm)
  have hαneg : ¬ IsFZPD4 (embedF2 (F := F) α) := by
    intro hpos
    exact hβneg ((isFZPD4_eqvGen_iff hrel).mp hpos)
  have hαbinary : ¬ IsFZPD4 α := by
    intro hpos
    exact hαneg (isFZPD4_embedF2 hpos)
  let x : BinaryNegative :=
    ⟨Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α, ⟨α, rfl, hαbinary⟩⟩
  have hxrescue : ¬ RescuedPredicate F x.1 := by
    rintro ⟨γ, hγ, hγpos⟩
    apply hαneg
    have hrelγ : Relation.EqvGen (g4StepPaper F)
        (embedF2 (F := F) γ) (embedF2 (F := F) α) := by
      apply eqvGen_embed
      exact Quotient.exact hγ
    exact (isFZPD4_eqvGen_iff hrelγ).mp hγpos
  refine ⟨⟨x, hxrescue⟩, ?_⟩
  apply Subtype.ext
  change f4LiftFn (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α) = y.1
  rw [f4LiftFn_mk (F := F)]
  exact hαy

/-- The embedded negative binary classes are in bijection with the surviving
binary negative classes. -/
noncomputable def survivingEquiv : Surviving F ≃ BinaryLiftNegative F :=
  Equiv.ofBijective survivingToLift
    ⟨survivingToLift_injective, survivingToLift_surjective⟩

/-! ## Cardinality formulas -/

/-- The number of lifted negative binary classes is the binary negative count
minus the number rescued by the extension. -/
theorem card_binaryLiftNegative_eq_sub :
    Nat.card (BinaryLiftNegative F) =
      g4NegOrbitCountPaper (ZMod 2) - Nat.card (Rescued F) := by
  classical
  rw [← Nat.card_congr (survivingEquiv (F := F))]
  change Nat.card {x : BinaryNegative // ¬ RescuedPredicate F x.1} =
    Nat.card BinaryNegative - Nat.card {x : BinaryNegative // RescuedPredicate F x.1}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun x : BinaryNegative => RescuedPredicate F x.1)

/-- The lifted negative count plus the rescued count is exactly the binary
negative count. -/
theorem card_binaryLiftNegative_add_rescued :
    Nat.card (BinaryLiftNegative F) + Nat.card (Rescued F) =
      g4NegOrbitCountPaper (ZMod 2) := by
  classical
  rw [card_binaryLiftNegative_eq_sub]
  apply Nat.sub_add_cancel
  change Nat.card (Rescued F) ≤ Nat.card BinaryNegative
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le (fun x : BinaryNegative => RescuedPredicate F x.1)

/-- Specialization to the ledger field `GaloisField 2 2`: the numerical
second conjunct follows from the two finite inputs `467` and `35`. -/
theorem card_binaryLiftNegative_gf4_432
    (hbinary : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hrescued : Nat.card (Rescued (GaloisField 2 2)) = 35) :
    Nat.card (BinaryLiftNegative (GaloisField 2 2)) = 432 := by
  calc
    Nat.card (BinaryLiftNegative (GaloisField 2 2)) = 467 - 35 := by
      rw [card_binaryLiftNegative_eq_sub, hbinary, hrescued]
    _ = 432 := rfl

/-- Full corrected `thm:f4-lift`, reduced only to the binary negative census
and the rescued-class census. -/
theorem paper_thm_f4_lift_of_censuses
    (hbinary : g4NegOrbitCountPaper (ZMod 2) = 467)
    (hrescued : Nat.card (Rescued (GaloisField 2 2)) = 35) :
    Statement_f4_lift_fixed := by
  refine ⟨paper_thm_f4_lift_distinct, ?_⟩
  exact card_binaryLiftNegative_gf4_432 hbinary hrescued

end Zpd.FzpdM2.F4LiftCount
