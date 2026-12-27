import Research.Zpd.PaperNullstellensatzM2PencilForm

/-!
# Unconditional staircase partition proportionality

The positive-length pencil argument proves every allowed block equation.  The
zero-length case is separate because the empty word is the identity matrix.
The maximal formulation needs positive matrix dimension; at `d = 0` the old
unconditional `StaircasePencilProperty` would be false.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- On a subsingleton word type, every staircase block sum is just the
coefficient at its representative. -/
lemma partSum_eq_apply_of_subsingleton {m : ℕ} [Subsingleton (Equiv.Perm (Fin m))]
    (h : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : partSum h U σ = h σ := by
  classical
  unfold partSum
  have hset : Finset.univ.filter (fun τ => SameBlock U σ τ) = {σ} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro hτ
      rw [hτ]
  rw [hset]
  simp only [Finset.sum_singleton]

/-- Evaluation in word length zero is the coefficient times the identity. -/
lemma evalPm_zero (h : Equiv.Perm (Fin 0) → F)
    (x : Fin 0 → Matrix (Fin d) (Fin d) F) (σ : Equiv.Perm (Fin 0)) :
    evalPm F 0 d h x = h σ • (1 : Matrix (Fin d) (Fin d) F) := by
  classical
  unfold evalPm
  rw [Finset.sum_eq_single σ]
  · rfl
  · intro τ _ hτ
    exact (hτ (Subsingleton.elim _ _)).elim
  · intro hσ
    exact absurd (Finset.mem_univ σ) hσ

/-- The staircase pencil proves the full partition proposition over every
field and in every dimension.  For `d = 0` and positive `m` the cardinality
 hypothesis is vacuous; for `m = 0` the direct evaluation argument is used. -/
theorem partitionProp_of_zeroLocus (f g : Zpd.PaperM2.Pm F m)
    (hZ : ZPm F m d f ⊆ ZPm F m d g) : PartitionProp f g d := by
  cases m with
  | zero =>
      letI : Subsingleton (Equiv.Perm (Fin 0)) :=
        ⟨fun a b => Equiv.ext (fun i => Fin.elim0 i)⟩
      intro U hs
      let σ : Equiv.Perm (Fin 0) := 1
      have hd : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le U.card) hs
      by_cases hf : f σ = 0
      · have hfzero : evalPm F 0 d f (fun i => Fin.elim0 i) =
            (0 : Matrix (Fin d) (Fin d) F) := by
          rw [evalPm_zero f _ σ, hf, zero_smul]
        have hgzero : evalPm F 0 d g (fun i => Fin.elim0 i) =
            (0 : Matrix (Fin d) (Fin d) F) := hZ hfzero
        have hg : g σ = 0 := by
          apply Zpd.PaperM2.one_smul_matrix_identity_ne_zero (F := F) hd (g σ)
          rw [← evalPm_zero g _ σ]
          exact hgzero
        refine ⟨0, ?_⟩
        intro τ
        have hτ : τ = σ := Subsingleton.elim _ _
        subst τ
        rw [partSum_eq_apply_of_subsingleton, partSum_eq_apply_of_subsingleton,
          hf, hg, mul_zero]
      · refine ⟨g σ / f σ, ?_⟩
        intro τ
        have hτ : τ = σ := Subsingleton.elim _ _
        subst τ
        rw [partSum_eq_apply_of_subsingleton, partSum_eq_apply_of_subsingleton]
        exact (div_mul_cancel₀ (g σ) hf).symm
  | succ m =>
      intro U hs
      exact exists_partSum_eq_smul_of_zeroLocus f g hZ U hs

end

end Zpd.PaperM2.StaircasePencil

namespace Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]
variable {m : ℕ}

/-- Block proportionality only on partitions of one prescribed cardinality. -/
def MaximalPartitionProp (α β : Equiv.Perm (Fin m) → F) (u : ℕ) : Prop :=
  ∀ W : Finset (Fin m), W.card = u →
    ∃ lam : F, ∀ σ, partSum β W σ = lam * partSum α W σ

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The matrix-pencil step in its maximal-partition form.  Positive matrix
dimension is necessary; the source theorem has the stronger hypothesis
`2 ≤ d`. -/
def StaircasePencilProperty (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ f g : Zpd.PaperM2.Pm F m, ZPm F m d f ⊆ ZPm F m d g →
    MaximalPartitionProp f g (min (d - 1) m)

/-- The staircase pencil property holds over every field when `d > 0`. -/
theorem staircasePencilProperty_of_pos (hd : 0 < d) :
    StaircasePencilProperty F d m := by
  intro f g hZ W hWcard
  apply Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ W
  rw [hWcard]
  exact lt_of_le_of_lt (min_le_left (d - 1) m) (Nat.sub_lt hd Nat.zero_lt_one)

/-- In particular, the property holds throughout the paper's source range. -/
theorem staircasePencilProperty_of_source (hd : 2 ≤ d) :
    StaircasePencilProperty F d m :=
  staircasePencilProperty_of_pos (by omega)

end Zpd.PaperM2.Integration
