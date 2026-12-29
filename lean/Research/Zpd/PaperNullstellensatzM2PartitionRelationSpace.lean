import Research.Zpd.PaperNullstellensatzM2PartitionKernel

/-!
# Relation-space characterizations of `PartitionProp`

For a fixed staircase partition, block proportionality is equivalent to
preservation of every finite scalar relation among the block sums.  We also
record the computationally smaller criterion using singleton zero relations
and the two-block cross-multiplication identities.  These formulations do not
require choosing the local scalar in advance.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionRelationSpace

open Zpd.PaperM2.PartitionKernel

universe u
variable {m d : ℕ} {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- A finite scalar relation among the `U`-staircase block sums of `α`. -/
def BlockRelation (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (c : Equiv.Perm (Fin m) → F) : Prop :=
  (∑ σ, c σ * partSum α U σ) = 0

/-- Every finite zero block-relation of `α`, at every allowed partition, is
also a relation of `β`. -/
def PreservesBlockRelations (α β : Equiv.Perm (Fin m) → F) (d : ℕ) : Prop :=
  ∀ U : Finset (Fin m), U.card < d → ∀ c : Equiv.Perm (Fin m) → F,
    BlockRelation α U c → BlockRelation β U c

/-- A one-point weighted sum evaluates at that point. -/
lemma sum_single_mul (p : Equiv.Perm (Fin m) → F)
    (a : F) (σ : Equiv.Perm (Fin m)) :
    (∑ ρ, (Finsupp.single σ a) ρ * p ρ) = a * p σ := by
  classical
  simpa [Finsupp.single_apply]

/-- A two-term relation has the expected two-entry evaluation. -/
lemma sum_single_sub_single_mul (p : Equiv.Perm (Fin m) → F)
    (a b : F) (σ τ : Equiv.Perm (Fin m)) :
    (∑ ρ, (Finsupp.single σ a - Finsupp.single τ b) ρ * p ρ) =
      a * p σ - b * p τ := by
  simp_rw [sub_apply, sub_mul]
  rw [Finset.sum_sub_distrib, sum_single_mul, sum_single_mul]

/-- `PartitionProp` is exactly preservation of all finite zero block
relations.  The reverse implication uses a two-term relation when a nonzero
source block exists, and a singleton relation otherwise. -/
theorem partitionProp_iff_preservesBlockRelations :
    PartitionProp α β d ↔ PreservesBlockRelations α β d := by
  constructor
  · intro hP U hU c hc
    obtain ⟨lam, hlam⟩ := hP U hU
    unfold BlockRelation at hc ⊢
    calc
      (∑ σ, c σ * partSum β U σ) = ∑ σ, c σ * (lam * partSum α U σ) := by
        apply Finset.sum_congr rfl
        intro σ _hσ
        rw [hlam σ]
      _ = lam * ∑ σ, c σ * partSum α U σ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _hσ
        ring
      _ = lam * 0 := by rw [hc]
      _ = 0 := mul_zero lam
  · intro H U hU
    by_cases hex : ∃ σ₀ : Equiv.Perm (Fin m), partSum α U σ₀ ≠ 0
    · obtain ⟨σ₀, hne⟩ := hex
      refine ⟨partSum β U σ₀ * (partSum α U σ₀)⁻¹, ?_⟩
      intro τ
      let c := Finsupp.single σ₀ (partSum α U τ) - Finsupp.single τ (partSum α U σ₀)
      have hcα : BlockRelation α U (fun ρ => c ρ) := by
        unfold BlockRelation c
        rw [sum_single_sub_single_mul]
        ring
      have hcβ := H U hU (fun ρ => c ρ) hcα
      unfold BlockRelation c at hcβ
      rw [sum_single_sub_single_mul] at hcβ
      have hrel : partSum α U σ₀ * partSum β U τ =
          partSum α U τ * partSum β U σ₀ := by
        linear_combination -hcβ
      calc
        partSum β U τ = (partSum α U σ₀)⁻¹ *
            (partSum α U σ₀ * partSum β U τ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (partSum α U σ₀)⁻¹ * (partSum α U τ * partSum β U σ₀) := by
          rw [hrel]
        _ = (partSum β U σ₀ * (partSum α U σ₀)⁻¹) * partSum α U τ := by
          ring
    · push Not at hex
      refine ⟨0, ?_⟩
      intro τ
      let c := Finsupp.single τ (1 : F)
      have hcα : BlockRelation α U (fun ρ => c ρ) := by
        unfold BlockRelation c
        rw [sum_single_mul, hex τ, mul_zero]
      have hcβ := H U hU (fun ρ => c ρ) hcα
      unfold BlockRelation c at hcβ
      rw [sum_single_mul] at hcβ
      have hcβval : partSum β U τ = 0 := by
        simpa using hcβ
      rw [hcβval, zero_mul]


/-- Addition of coefficient functions adds their staircase block sums. -/
lemma partSum_add_relation (α β : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (α + β) U σ = partSum α U σ + partSum β U σ := by
  unfold partSum
  simp_rw [Pi.add_apply]
  exact Finset.sum_add_distrib

/-- Scalar multiplication of a coefficient function multiplies its staircase
block sums. -/
lemma partSum_smul_relation (a : F) (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (a • α) U σ = a * partSum α U σ := by
  unfold partSum
  simp_rw [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

/-- The targets satisfying `PartitionProp` for a fixed source form a
submodule of coefficient functions. -/
def partitionTargetSubmodule (α : Equiv.Perm (Fin m) → F) (d : ℕ) :
    Submodule F (Equiv.Perm (Fin m) → F) where
  carrier := {β | PartitionProp α β d}
  zero_mem' := by
    intro U hU
    refine ⟨0, ?_⟩
    intro σ
    unfold partSum
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_mul]
  add_mem' := by
    intro β γ hβ hγ U hU
    obtain ⟨lamβ, hlamβ⟩ := hβ U hU
    obtain ⟨lamγ, hlamγ⟩ := hγ U hU
    refine ⟨lamβ + lamγ, ?_⟩
    intro σ
    rw [partSum_add_relation, hlamβ σ, hlamγ σ, add_mul]
  smul_mem' := by
    intro a β hβ U hU
    obtain ⟨lam, hlam⟩ := hβ U hU
    refine ⟨a * lam, ?_⟩
    intro σ
    rw [partSum_smul_relation, hlam σ, mul_assoc]

/-- Membership in the target submodule is literally `PartitionProp`. -/
lemma mem_partitionTargetSubmodule (α β : Equiv.Perm (Fin m) → F) :
    β ∈ partitionTargetSubmodule α d ↔ PartitionProp α β d := by
  rfl

/-- Every source belongs to its own target submodule, with local scalar one. -/
lemma partitionTargetSubmodule_self (α : Equiv.Perm (Fin m) → F) :
    α ∈ partitionTargetSubmodule α d := by
  intro U hU
  refine ⟨1, ?_⟩
  intro σ
  rw [one_mul]

/-- Computationally small relation criterion: zero source blocks vanish in
`β`, and every pair of source/target block sums satisfies the same
cross-multiplication identity. -/
def ZeroAndCrossMultiplication (α β : Equiv.Perm (Fin m) → F) (d : ℕ) : Prop :=
  (∀ U : Finset (Fin m), U.card < d → ∀ σ : Equiv.Perm (Fin m),
    partSum α U σ = 0 → partSum β U σ = 0) ∧
  (∀ U : Finset (Fin m), U.card < d → ∀ σ τ : Equiv.Perm (Fin m),
    partSum α U σ * partSum β U τ = partSum α U τ * partSum β U σ)

/-- `PartitionProp` is equivalent to zero-block preservation together with
all two-block cross-multiplication identities. -/
theorem partitionProp_iff_zeroAndCrossMultiplication :
    PartitionProp α β d ↔ ZeroAndCrossMultiplication α β d := by
  constructor
  · intro hP
    constructor
    · intro U hU σ hzero
      obtain ⟨lam, hlam⟩ := hP U hU
      rw [hlam σ, hzero, mul_zero]
    · intro U hU σ τ
      obtain ⟨lam, hlam⟩ := hP U hU
      rw [hlam σ, hlam τ]
      ring
  · rintro ⟨hzero, hcross⟩ U hU
    by_cases hex : ∃ σ₀ : Equiv.Perm (Fin m), partSum α U σ₀ ≠ 0
    · obtain ⟨σ₀, hne⟩ := hex
      refine ⟨partSum β U σ₀ * (partSum α U σ₀)⁻¹, ?_⟩
      intro τ
      have hrel := hcross U hU σ₀ τ
      calc
        partSum β U τ = (partSum α U σ₀)⁻¹ *
            (partSum α U σ₀ * partSum β U τ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (partSum α U σ₀)⁻¹ * (partSum α U τ * partSum β U σ₀) := by
          rw [hrel]
        _ = (partSum β U σ₀ * (partSum α U σ₀)⁻¹) * partSum α U τ := by
          ring
    · push Not at hex
      refine ⟨0, ?_⟩
      intro τ
      rw [hzero U hU τ (hex τ), zero_mul]

end Zpd.PaperM2.PartitionRelationSpace
