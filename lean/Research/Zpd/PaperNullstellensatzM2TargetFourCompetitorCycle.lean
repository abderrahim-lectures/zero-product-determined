import Research.Zpd.PaperNullstellensatzM2TargetFourMixedBlockMinor

/-!
# A finite two-cycle for the residual Plücker competitor rule

The support-resolved target-four competitor changes a low/high word pair while
preserving its two staircase blocks and its run data.  This module isolates the
resulting transition relation and gives a concrete two-state cycle over
`ZMod 3` at `(d,m) = (2,3)`.

The example is deliberately outside the source range `m < 2*d-3`.  It is not a
counterexample to `TargetMinimalFourExclusion`, the `(7,10)` partition lemma,
or the paper.  What it rules out is a universal natural-number potential that
strictly decreases along **every** legal residual-competitor transition.  Any
successful `(7,10)` descent must therefore use an additional selection rule or
additional hypotheses, rather than merely iterating the bare competitor rule.
-/

open scoped BigOperators

namespace Zpd.PaperM2.TargetFourCompetitorCycle

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.PluckerCompetitor

universe u

/-- `ResidualCompetitor α β U lam d σ τ ρ η` says that `(ρ,η)` is a
support-resolved competitor of `(σ,τ)`.  The first two conditions retain the
old staircase blocks; the remaining conditions retain nontriviality, source
and residual support, the low scalar, the exact low/high run data, and both
cross-minors.  This is a transition relation, not a new existence assumption
about a `(7,10)` configuration. -/
def ResidualCompetitor {F : Type u} [Field F] {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (U : Finset (Fin m)) (lam : F) (d : ℕ)
    (σ τ ρ η : Equiv.Perm (Fin m)) : Prop :=
  SameBlock U σ ρ ∧ SameBlock U τ η ∧
    (ρ ≠ σ ∨ η ≠ τ) ∧ (ρ ≠ τ ∨ η ≠ σ) ∧
    coeffMinor α β ρ η ≠ 0 ∧ α ρ ≠ 0 ∧ residual α β lam η ≠ 0 ∧
    β ρ = lam * α ρ ∧ runCoverBound ρ U < d ∧
    runCoverBound η U = d ∧ oddGapCount U η = 0 ∧
    coeffMinor α β σ η ≠ 0 ∧ coeffMinor α β ρ τ ≠ 0

/-- A computational decision procedure for staircase-block equality.  The
canonical definition uses classical decidability inside `partSum`; exposing
the finite comparisons here makes the six-word checks kernel-computable
without any additional trust assumption. -/
local instance sameBlockDecidable {m : ℕ} (U : Finset (Fin m))
    (σ τ : Equiv.Perm (Fin m)) : Decidable (SameBlock U σ τ) := by
  unfold SameBlock before
  infer_instance

/-- Restate a staircase block sum with the computational `SameBlock` filter.
The two filtered finsets differ only in their propositionally unique decision
instances, as the congruence proof records. -/
lemma partSum_computable {F : Type u} [Field F] {m : ℕ}
    (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    partSum α U σ =
      (Finset.univ.filter (fun τ => SameBlock U σ τ)).sum (fun τ => α τ) := by
  unfold partSum
  congr 2

/-! ## The explicit six-word model

The source is `1` on every word.  In the word order

`(012), (021), (102), (120), (201), (210)`,

the target coefficients are `0,1,2,1,2,0`.  At `U={0}`, the common block
scalar is `2`.  The low word is `(102)`; the two high words `(012)` and `(021)`
form one exact canonical staircase block. -/

/-- The three-element field used for the finite certificate. -/
local instance smallPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The constant source vector. -/
def smallAlpha (_σ : Equiv.Perm (Fin 3)) : ZMod 3 := 1

/-- The target vector, written by its first two word entries. -/
def smallBeta (σ : Equiv.Perm (Fin 3)) : ZMod 3 :=
  if σ 0 = 0 then (if σ 1 = 1 then 0 else 1)
  else if σ 0 = 1 then (if σ 1 = 0 then 2 else 1)
  else (if σ 1 = 0 then 2 else 0)

/-- The retained singleton label. -/
def smallU : Finset (Fin 3) := {0}

/-- The high word `(0,1,2)`. -/
def smallHigh : Equiv.Perm (Fin 3) where
  toFun := ![0, 1, 2]
  invFun := ![0, 1, 2]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The second high word `(0,2,1)`, in the same exact block as `smallHigh`. -/
def smallHighOther : Equiv.Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The fixed low word `(1,0,2)`, with residual zero at scalar `2`. -/
def smallLow : Equiv.Perm (Fin 3) where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The word `(1,2,0)`, included to name all six permutations explicitly. -/
def smallOther120 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The word `(2,0,1)`, included to name all six permutations explicitly. -/
def smallOther201 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- The word `(2,1,0)`, included to name all six permutations explicitly. -/
def smallOther210 : Equiv.Perm (Fin 3) where
  toFun := ![2, 1, 0]
  invFun := ![2, 1, 0]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- Every permutation of three labels is one of the six vector-defined words.
The finite equality checks use extensional equality of permutation functions. -/
theorem perm3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = smallHigh ∨ σ = smallHighOther ∨ σ = smallLow ∨ σ = smallOther120 ∨
      σ = smallOther210 ∨ σ = smallOther201 := by
  fin_cases σ
  · exact Or.inl (of_decide_eq_true rfl)
  · exact Or.inr (Or.inl (of_decide_eq_true rfl))
  · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (of_decide_eq_true rfl)))))

/-- The explicit pair satisfies every empty-or-singleton block relation.  The
proof isolates the possible cardinalities and checks the three singleton
labels and six named words with the computational block-sum interface. -/
theorem small_partitionProp : PartitionProp smallAlpha smallBeta 2 := by
  intro U hU
  have hle : U.card ≤ 1 := Nat.le_of_lt_succ hU
  rcases Nat.eq_zero_or_pos U.card with hzero | hpos
  · have hUempty : U = ∅ := Finset.card_eq_zero.mp hzero
    subst U
    refine ⟨0, fun σ => ?_⟩
    rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [partSum_computable, smallAlpha, smallBeta] <;>
        exact of_decide_eq_true rfl
  · have hone : U.card = 1 := Nat.le_antisymm hle hpos
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hone
    fin_cases x
    · refine ⟨2, fun σ => ?_⟩
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [partSum_computable, smallAlpha, smallBeta] <;>
          exact of_decide_eq_true rfl
    · refine ⟨0, fun σ => ?_⟩
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [partSum_computable, smallAlpha, smallBeta] <;>
          exact of_decide_eq_true rfl
    · refine ⟨1, fun σ => ?_⟩
      rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [partSum_computable, smallAlpha, smallBeta] <;>
          exact of_decide_eq_true rfl

/-- The singleton `smallU` has scalar `2` on every staircase block. -/
theorem smallU_scalar : ∀ σ, partSum smallBeta smallU σ =
    2 * partSum smallAlpha smallU σ := by
  intro σ
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [partSum_computable, smallU, smallAlpha, smallBeta] <;>
      exact of_decide_eq_true rfl

/-- The singleton is source-detected, with the fixed low word as witness. -/
theorem smallU_detected : Detected smallAlpha smallU := by
  refine ⟨smallLow, ?_⟩
  simp only [partSum_computable, smallU, smallAlpha]
  exact of_decide_eq_true rfl

/-- The retained set has cardinality one. -/
theorem smallU_card : smallU.card = 1 := by
  unfold smallU
  exact of_decide_eq_true rfl

/-- The two high words have the same canonical singleton staircase block. -/
theorem smallHigh_sameBlock : SameBlock smallU smallHigh smallHighOther := by
  unfold SameBlock before smallU smallHigh smallHighOther
  exact of_decide_eq_true rfl

/-- The fixed low word has run cost one, strictly below `d=2`. -/
theorem smallLow_run : runCoverBound smallLow smallU = 1 := by
  unfold runCoverBound runCoverCost smallLow smallU
  exact of_decide_eq_true rfl

/-- The first high word has run cost two. -/
theorem smallHigh_run : runCoverBound smallHigh smallU = 2 := by
  unfold runCoverBound runCoverCost smallHigh smallU
  exact of_decide_eq_true rfl

/-- The second high word has run cost two. -/
theorem smallHighOther_run : runCoverBound smallHighOther smallU = 2 := by
  unfold runCoverBound runCoverCost smallHighOther smallU
  exact of_decide_eq_true rfl

/-- The initial low/high coefficient minor is nonzero. -/
theorem small_initial_minor : coeffMinor smallAlpha smallBeta smallLow smallHigh ≠ 0 := by
  unfold coeffMinor smallAlpha smallBeta smallLow smallHigh
  exact of_decide_eq_true rfl

/-- The pair is not globally proportional: a global scalar would make the
already-checked initial minor vanish. -/
theorem small_not_proportional : ¬ ∃ lam : ZMod 3, smallBeta = lam • smallAlpha := by
  rintro ⟨lam, hlam⟩
  have hzero := coeffMinor_eq_zero_of_exists_smul hlam smallLow smallHigh
  exact small_initial_minor hzero

set_option maxRecDepth 100000 in
/-- Forward transition: replace `smallHigh` by `smallHighOther` while keeping
the low word fixed.  Every conjunct is checked on the explicit six-word model. -/
theorem small_competitor_forward :
    ResidualCompetitor smallAlpha smallBeta smallU 2 2
      smallLow smallHigh smallLow smallHighOther := by
  unfold ResidualCompetitor coeffMinor PartitionKernel.residual smallAlpha smallBeta
    smallU smallLow smallHigh smallHighOther runCoverBound runCoverCost
    oddGapCount SameBlock before
  exact of_decide_eq_true rfl

set_option maxRecDepth 100000 in
/-- Backward transition: replace `smallHighOther` by `smallHigh`.  Thus the
cycle does not depend on an orientation or on an asymmetric choice of scalar. -/
theorem small_competitor_backward :
    ResidualCompetitor smallAlpha smallBeta smallU 2 2
      smallLow smallHighOther smallLow smallHigh := by
  unfold ResidualCompetitor coeffMinor PartitionKernel.residual smallAlpha smallBeta
    smallU smallLow smallHigh smallHighOther runCoverBound runCoverCost
    oddGapCount SameBlock before
  exact of_decide_eq_true rfl

/-! ## The finite state transition and the descent obstruction -/

/-- The two states of the cycle.  Boolean negation exchanges the high words
while retaining the same low word. -/
def smallState : Bool → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)
  | false => (smallLow, smallHigh)
  | true => (smallLow, smallHighOther)

/-- The Boolean state transition. -/
def smallStep (b : Bool) : Bool := !b

/-- The competitor step between the two explicit states. -/
def smallNext (b : Bool) : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) :=
  smallState (smallStep b)

/-- Two applications of the Boolean exchange return the original state. -/
theorem smallStep_involutive : Function.Involutive smallStep := by
  intro b
  cases b <;> rfl

/-- Every step of the two-state machine is a certified residual competitor. -/
theorem smallNext_competitor (b : Bool) :
    ResidualCompetitor smallAlpha smallBeta smallU 2 2
      (smallState b).1 (smallState b).2 (smallNext b).1 (smallNext b).2 := by
  cases b
  · exact small_competitor_forward
  · exact small_competitor_backward

/-- **Exact non-cycling obstruction.**  No natural-number potential can
strictly decrease along every residual-competitor transition in this model:
the forward and backward inequalities would be strict in opposite directions. -/
theorem no_universal_descent_potential :
    ¬ ∃ potential : (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) → ℕ,
      ∀ σ τ ρ η,
        ResidualCompetitor smallAlpha smallBeta smallU 2 2 σ τ ρ η →
          potential (ρ, η) < potential (σ, τ) := by
  rintro ⟨potential, hdescent⟩
  have hforward := hdescent smallLow smallHigh smallLow smallHighOther
    small_competitor_forward
  have hbackward := hdescent smallLow smallHighOther smallLow smallHigh
    small_competitor_backward
  exact (Nat.lt_asymm hforward) hbackward

/-- Packaged source correspondence for the small model: all partition,
detection, cardinality and local-scalar premises hold, and both exchanges are
legal.  The `(7,10)` target-minimality and source-range premises are not part
of this example and are not claimed. -/
theorem small_competitor_cycle_package :
    PartitionProp smallAlpha smallBeta 2 ∧ Detected smallAlpha smallU ∧
      smallU.card = 1 ∧
      (∀ σ, partSum smallBeta smallU σ = 2 * partSum smallAlpha smallU σ) ∧
      ResidualCompetitor smallAlpha smallBeta smallU 2 2
        smallLow smallHigh smallLow smallHighOther ∧
      ResidualCompetitor smallAlpha smallBeta smallU 2 2
        smallLow smallHighOther smallLow smallHigh := by
  exact ⟨small_partitionProp, smallU_detected, smallU_card, smallU_scalar,
    small_competitor_forward, small_competitor_backward⟩

end Zpd.PaperM2.TargetFourCompetitorCycle
