import Research.Zpd.PaperNullstellensatzM2PartitionKernel

/-!
# Active-graph scalar synchronization for staircase partitions

This module formalizes the conditional active-graph reduction.  Connectivity
is an explicit hypothesis: no general connectivity theorem is asserted.  The
only algebraic inputs are block proportionality, refinement, and a singleton
cover.  The proof works over every field.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m u d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- A staircase partition is detected when at least one of its `α`-block sums
is nonzero. -/
def Detected (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m)) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), partSum α U σ ≠ 0

/-- One oriented step of the detected maximal-partition graph.  The relation
is symmetric because intersection is symmetric, although symmetry is not
needed for scalar propagation along an oriented path. -/
structure ActiveStep (α : Equiv.Perm (Fin m) → F) (u : ℕ)
    (W V : Finset (Fin m)) : Prop where
  /-- The source vertex has the prescribed maximal size. -/
  card_source : W.card = u
  /-- The target vertex has the prescribed maximal size. -/
  card_target : V.card = u
  /-- The source vertex is detected. -/
  detected_source : Detected α W
  /-- The target vertex is detected. -/
  detected_target : Detected α V
  /-- The common coarse partition along the edge is detected. -/
  detected_inter : Detected α (W ∩ V)

/-- The active graph is connected when every two detected `u`-subsets are
joined by a reflexive-transitive chain of detected intersection edges. -/
def ActiveConnected (α : Equiv.Perm (Fin m) → F) (u : ℕ) : Prop :=
  ∀ W V : Finset (Fin m), W.card = u → V.card = u →
    Detected α W → Detected α V →
      Relation.ReflTransGen (ActiveStep α u) W V

/-- A partition isolates `σ` when its block containing `σ` is a singleton. -/
def Isolates (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ τ : Equiv.Perm (Fin m), SameBlock U σ τ → τ = σ

/-- A singleton cover chooses a `u`-subset isolating every permutation. -/
def SingletonCover (m u : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), ∃ U : Finset (Fin m),
    U.card = u ∧ Isolates U σ

/-- The zero coefficient vector has zero sum in every staircase block. -/
lemma partSum_zero (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (0 : Equiv.Perm (Fin m) → F) U σ = 0 := by
  unfold partSum
  simp only [Pi.zero_apply, Finset.sum_const_zero]

/-- A nonzero coefficient at an isolated point detects its partition. -/
lemma detected_of_isolates {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hisol : Isolates U σ) (hne : α σ ≠ 0) : Detected α U := by
  refine ⟨σ, ?_⟩
  rw [partSum_of_singleton α hisol]
  exact hne

/-- The two constants on an active edge agree.  Both are compared with the
constant on the detected intersection partition using refinement. -/
lemma lam_eq_of_activeStep (hd : u < d) (hP : PartitionProp α β d)
    {W V : Finset (Fin m)} (hstep : ActiveStep α u W V)
    {lamW lamV : F}
    (hW : ∀ σ, partSum β W σ = lamW * partSum α W σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamW = lamV := by
  obtain ⟨σ0, hσ0⟩ := hstep.detected_inter
  have hcard : (W ∩ V).card < d := by
    apply lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left)
    rw [hstep.card_source]
    exact hd
  obtain ⟨lamI, hI⟩ := hP (W ∩ V) hcard
  have hIW : lamI = lamW :=
    lam_eq_of_subset Finset.inter_subset_left hI hW σ0 hσ0
  have hIV : lamI = lamV :=
    lam_eq_of_subset Finset.inter_subset_right hI hV σ0 hσ0
  exact hIW.symm.trans hIV

/-- Scalar equality propagates along an entire active path.  The induction is
from the head so that the final vertex and its constant stay fixed. -/
lemma lam_eq_of_activePath (hd : u < d) (hP : PartitionProp α β d)
    {W V : Finset (Fin m)}
    (hpath : Relation.ReflTransGen (ActiveStep α u) W V)
    (hVdet : Detected α V) {lamW lamV : F}
    (hW : ∀ σ, partSum β W σ = lamW * partSum α W σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamW = lamV := by
  revert lamW
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro lamW hW
      obtain ⟨σ0, hσ0⟩ := hVdet
      have heq : lamW * partSum α V σ0 = lamV * partSum α V σ0 := by
        rw [← hW σ0, ← hV σ0]
      exact mul_right_cancel₀ hσ0 heq
  | @head A C hAC hCV ih =>
      intro lamA hA
      have hCcard : C.card < d := by
        rw [hAC.card_target]
        exact hd
      obtain ⟨lamC, hC⟩ := hP C hCcard
      have hAClam : lamA = lamC :=
        lam_eq_of_activeStep hd hP hAC hA hC
      have hCVlam : lamC = lamV := ih hC
      exact hAClam.trans hCVlam

/-- Conditional active-graph reduction: singleton cover and connectivity turn
partition-dependent proportionality constants into one global constant. -/
theorem exists_smul_of_activeConnected (hd : u < d)
    (hcover : SingletonCover m u) (hconn : ActiveConnected α u)
    (hP : PartitionProp α β d) : ∃ lam : F, β = lam • α := by
  by_cases hα : α = 0
  · subst α
    refine ⟨0, ?_⟩
    funext σ
    obtain ⟨U, hUcard, hUisol⟩ := hcover σ
    have hUallowed : U.card < d := by
      rw [hUcard]
      exact hd
    obtain ⟨lamU, hU⟩ := hP U hUallowed
    have h := hU σ
    rw [partSum_of_singleton β hUisol, partSum_zero, mul_zero] at h
    simpa only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero] using h
  · have hnonzero : ∃ σ : Equiv.Perm (Fin m), α σ ≠ 0 := by
      by_contra hn
      apply hα
      funext σ
      by_contra hσ
      exact hn ⟨σ, hσ⟩
    obtain ⟨σ0, hσ0⟩ := hnonzero
    obtain ⟨U0, hU0card, hU0isol⟩ := hcover σ0
    have hU0allowed : U0.card < d := by
      rw [hU0card]
      exact hd
    obtain ⟨lam0, hU0⟩ := hP U0 hU0allowed
    have hU0det : Detected α U0 := detected_of_isolates hU0isol hσ0
    refine ⟨lam0, ?_⟩
    funext σ
    obtain ⟨U, hUcard, hUisol⟩ := hcover σ
    have hUallowed : U.card < d := by
      rw [hUcard]
      exact hd
    obtain ⟨lamU, hU⟩ := hP U hUallowed
    have h := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at h
    by_cases hσ : α σ = 0
    · rw [hσ, mul_zero] at h
      simpa only [Pi.smul_apply, smul_eq_mul, hσ, mul_zero] using h
    · have hUdet : Detected α U := detected_of_isolates hUisol hσ
      have hpath : Relation.ReflTransGen (ActiveStep α u) U0 U :=
        hconn U0 U hU0card hUcard hU0det hUdet
      have hlam : lam0 = lamU :=
        lam_eq_of_activePath hd hP hpath hUdet hU0 hU
      rw [← hlam] at h
      simpa only [Pi.smul_apply, smul_eq_mul] using h

end Zpd.PaperM2.PartitionKernel
