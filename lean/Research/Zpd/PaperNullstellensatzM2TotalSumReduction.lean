import Research.Zpd.PaperNullstellensatzM2PartitionPencil
import Research.Zpd.PaperNullstellensatzM2SingletonCover

/-!
# Nonzero total sums close the source theorem

The empty staircase partition has one block, whose sum is the total
coefficient sum.  If that sum for `f` is nonzero, refinement propagates its
scalar to every isolating partition, giving `g = λ • f`.  If `∑ f = 0`, the
same empty-block equation forces `∑ g = 0`; consequently a nonzero total for
`g` is already impossible unless `∑ f` is nonzero too.  No `f + g`
construction is needed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The empty staircase partition has a single block containing every word. -/
lemma sameBlock_empty (σ τ : Equiv.Perm (Fin m)) :
    SameBlock (∅ : Finset (Fin m)) σ τ := by
  constructor
  · intro u hu
    exact (Finset.notMem_empty u hu).elim
  · intro j _hj
    simp only [before, Finset.filter_empty, Finset.card_empty]

/-- The block sum for the empty partition is the total coefficient sum. -/
lemma partSum_empty (h : Equiv.Perm (Fin m) → F) (σ : Equiv.Perm (Fin m)) :
    partSum h (∅ : Finset (Fin m)) σ = ∑ τ : Equiv.Perm (Fin m), h τ := by
  classical
  unfold partSum
  have hset : Finset.univ.filter (fun τ => SameBlock (∅ : Finset (Fin m)) σ τ) =
      Finset.univ := by
    ext τ
    constructor
    · intro _
      exact Finset.mem_univ τ
    · intro _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ τ, sameBlock_empty σ τ⟩
  rw [hset]

/-- The empty-block equation relates the two total sums. -/
lemma totalSum_eq_of_partitionProp (f g : Equiv.Perm (Fin m) → F)
    (hd : 0 < d) (hP : PartitionProp f g d) :
    ∃ lam : F, (∑ σ : Equiv.Perm (Fin m), g σ) =
      lam * ∑ σ : Equiv.Perm (Fin m), f σ := by
  obtain ⟨lam, hlam⟩ := hP (∅ : Finset (Fin m)) (by simpa using hd)
  refine ⟨lam, ?_⟩
  have h := hlam (1 : Equiv.Perm (Fin m))
  rwa [partSum_empty, partSum_empty] at h

/-- A nonzero total for `f` makes all partition constants agree through the
empty refinement and hence gives global proportionality. -/
theorem exists_smul_of_partitionProp_of_sum_f_ne_zero
    (f g : Equiv.Perm (Fin m) → F) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (hP : PartitionProp f g d)
    (hf : (∑ σ : Equiv.Perm (Fin m), f σ) ≠ 0) :
    ∃ lam : F, g = lam • f := by
  obtain ⟨lam0, hEmpty⟩ := hP (∅ : Finset (Fin m))
    (by simpa using (show 0 < d by omega))
  refine ⟨lam0, ?_⟩
  funext σ
  obtain ⟨U, hUcard, hUisol⟩ := singletonCover_source hd hm hsource σ
  have hUallowed : U.card < d := by rw [hUcard]; omega
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hlam : lam0 = lamU := by
    apply lam_eq_of_subset (Finset.empty_subset U) hEmpty hU
      (1 : Equiv.Perm (Fin m))
    rw [partSum_empty]
    exact hf
  have h := hU σ
  rw [partSum_of_singleton g hUisol, partSum_of_singleton f hUisol] at h
  rw [← hlam] at h
  simpa only [Pi.smul_apply, smul_eq_mul] using h

/-- A nonzero total for `g` also suffices.  If `∑ f = 0`, the empty-block
 equation would force `∑ g = 0`, contradicting the hypothesis. -/
theorem exists_smul_of_partitionProp_of_sum_g_ne_zero
    (f g : Equiv.Perm (Fin m) → F) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (hP : PartitionProp f g d)
    (hg : (∑ σ : Equiv.Perm (Fin m), g σ) ≠ 0) :
    ∃ lam : F, g = lam • f := by
  by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
  · obtain ⟨lam, htotal⟩ := totalSum_eq_of_partitionProp f g (by omega) hP
    rw [hf, mul_zero] at htotal
    exact (hg htotal).elim
  · exact exists_smul_of_partitionProp_of_sum_f_ne_zero f g hd hm hsource hP hf

/-- Either nonzero total sum closes global proportionality. -/
theorem exists_smul_of_partitionProp_of_totals_ne_zero
    (f g : Equiv.Perm (Fin m) → F) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (hP : PartitionProp f g d)
    (htot : (∑ σ : Equiv.Perm (Fin m), f σ) ≠ 0 ∨
      (∑ σ : Equiv.Perm (Fin m), g σ) ≠ 0) :
    ∃ lam : F, g = lam • f := by
  rcases htot with hf | hg
  · exact exists_smul_of_partitionProp_of_sum_f_ne_zero f g hd hm hsource hP hf
  · exact exists_smul_of_partitionProp_of_sum_g_ne_zero f g hd hm hsource hP hg

end

end Zpd.PaperM2.StaircasePencil

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The only residual source case: both coefficient total sums vanish. -/
def ZeroTotalSourceProperty (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ f g : Zpd.PaperM2.Pm F m, ZPm F m d f ⊆ ZPm F m d g →
    (∑ σ : Equiv.Perm (Fin m), f σ) = 0 →
    (∑ σ : Equiv.Perm (Fin m), g σ) = 0 →
    ∃ lam : F, g = lam • f

/-- Reduction of `paper_thm_source_statement` to the both-total-sums-zero
case.  Word length zero is already closed by the singleton word type. -/
theorem paper_thm_source_of_zeroTotal (hzero : ZeroTotalSourceProperty F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource f g hZ
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst m
    exact partitionProp_of_lt (by omega) hP
  · by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
    · by_cases hg : (∑ σ : Equiv.Perm (Fin m), g σ) = 0
      · exact hzero f g hZ hf hg
      · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_g_ne_zero
          f g hd hm hsource hP hg
    · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf

end Zpd.PaperM2.Integration
