import Research.Zpd.PaperNullstellensatzM2SupportSurgery

/-!
# Gluing connected detection-hereditary summands

The two-summand theorem in `SupportSurgery` has a finite version in which the
summands need only be joined by a path of common detected middle vertices.
There is no detection-union hypothesis and no matching-family assumption.
Detection of the sum is used only to choose a summand at each endpoint.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SupportSurgery

open Zpd.PaperM2.PartitionKernel

variable {m q u : ℕ} {F : Type*} [Field F]

/-- Detection of a finite sum at a staircase partition occurs in at least one
summand.  This is the finite-sum form of `detected_add_cases`. -/
lemma detected_sum_cases {ι : Type*} (s : Finset ι)
    (p : ι → Equiv.Perm (Fin m) → F) {U : Finset (Fin m)}
    (hdet : Detected (∑ i ∈ s, p i) U) :
    ∃ i ∈ s, Detected (p i) U := by
  by_contra hnone
  push Not at hnone
  obtain ⟨σ, hσ⟩ := hdet
  apply hσ
  rw [CubeFiltration.partSum_sum]
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hne
  exact hnone i hi ⟨σ, hne⟩

/-- Middle paths are preserved by a detection-hereditary supervector. -/
lemma middlePath_mono {p f : Equiv.Perm (Fin m) → F}
    (hp : MiddleHereditary p f q) {T V : Finset (Fin m)}
    (hpath : Relation.ReflTransGen (MiddleStep p q u) T V) :
    Relation.ReflTransGen (MiddleStep f q u) T V := by
  exact Relation.ReflTransGen.mono
    (fun _ _ hstep => middleStep_mono hp hstep) T V hpath

/-- One allowable edge in the hub graph of a finite family of summands.  The
edge supplies a balanced set detected by both endpoint summands. -/
def SummandHubStep {ι : Type*} (s : Finset ι)
    (p : ι → Equiv.Perm (Fin m) → F) (q : ℕ) (i j : ι) : Prop :=
  i ∈ s ∧ j ∈ s ∧ ∃ W : Finset (Fin m),
    W.card = q ∧ Detected (p i) W ∧ Detected (p j) W

/-- Transport a path in the summand hub graph to a path between any detected
middle vertices at its two endpoints. -/
lemma middlePath_of_summandHubPath {ι : Type*} {s : Finset ι}
    {p : ι → Equiv.Perm (Fin m) → F}
    (hher : ∀ i ∈ s, MiddleHereditary (p i) (∑ j ∈ s, p j) q)
    (hconn : ∀ i ∈ s, MiddleConnected (p i) q u)
    {i j : ι} (hi : i ∈ s) (_hj : j ∈ s)
    (hpath : Relation.ReflTransGen (SummandHubStep s p q) i j)
    {T V : Finset (Fin m)} (hTcard : T.card = q) (hVcard : V.card = q)
    (hTi : Detected (p i) T) (hVj : Detected (p j) V) :
    Relation.ReflTransGen (MiddleStep (∑ k ∈ s, p k) q u) T V := by
  induction hpath using Relation.ReflTransGen.head_induction_on generalizing T with
  | refl =>
      exact middlePath_mono (hher _ hi)
        (hconn _ hi T V hTcard hVcard hTi hVj)
  | @head i k hik hkj ih =>
      rcases hik with ⟨his, hks, W, hWcard, hWi, hWk⟩
      have hTW : Relation.ReflTransGen (MiddleStep (∑ l ∈ s, p l) q u) T W :=
        middlePath_mono (hher i his)
          (hconn i his T W hTcard hWcard hTi hWi)
      have hWV : Relation.ReflTransGen (MiddleStep (∑ l ∈ s, p l) q u) W V :=
        ih hks hWcard hWk
      exact hTW.trans hWV

/-- **Finite detection-hereditary hub gluing.**  If every summand is
hereditary in the sum and middle-connected, and its indices are connected by
shared detected middle vertices, then the sum is middle-connected. -/
theorem middleConnected_sum_of_summandHubPath {ι : Type*} (s : Finset ι)
    (p : ι → Equiv.Perm (Fin m) → F)
    (hher : ∀ i ∈ s, MiddleHereditary (p i) (∑ j ∈ s, p j) q)
    (hconn : ∀ i ∈ s, MiddleConnected (p i) q u)
    (hhub : ∀ i ∈ s, ∀ j ∈ s,
      Relation.ReflTransGen (SummandHubStep s p q) i j) :
    MiddleConnected (∑ i ∈ s, p i) q u := by
  intro T V hTcard hVcard hTdet hVdet
  obtain ⟨i, hi, hTi⟩ := detected_sum_cases s p hTdet
  obtain ⟨j, hj, hVj⟩ := detected_sum_cases s p hVdet
  exact middlePath_of_summandHubPath hher hconn hi hj (hhub i hi j hj)
    hTcard hVcard hTi hVj

/-- Pairwise distinct summands with a common detected middle vertex satisfy
the hub-path hypothesis: equal indices use a reflexive path and distinct
indices use one hub edge. -/
theorem middleConnected_sum_of_pairwise_hub {ι : Type*} (s : Finset ι)
    (p : ι → Equiv.Perm (Fin m) → F)
    (hher : ∀ i ∈ s, MiddleHereditary (p i) (∑ j ∈ s, p j) q)
    (hconn : ∀ i ∈ s, MiddleConnected (p i) q u)
    (hhub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ W : Finset (Fin m),
      W.card = q ∧ Detected (p i) W ∧ Detected (p j) W) :
    MiddleConnected (∑ i ∈ s, p i) q u := by
  apply middleConnected_sum_of_summandHubPath s p hher hconn
  intro i hi j hj
  by_cases hij : i = j
  · subst j
    exact Relation.ReflTransGen.refl
  · obtain ⟨W, hWcard, hWi, hWj⟩ := hhub i hi j hj hij
    exact Relation.ReflTransGen.single ⟨hi, hj, W, hWcard, hWi, hWj⟩

/-- A vector that vanishes on every undetected middle partition of `f` is
automatically detection-hereditary in `f`. -/
lemma middleHereditary_of_partSum_eq_zero_on_undetected
    {p f : Equiv.Perm (Fin m) → F}
    (hp : ∀ U : Finset (Fin m), U.card = q → ¬ Detected f U →
      ∀ σ, partSum p U σ = 0) :
    MiddleHereditary p f q := by
  intro U hUcard hpdet
  by_contra hfundet
  obtain ⟨σ, hσ⟩ := hpdet
  exact hσ (hp U hUcard hfundet σ)

/-- Kernel-specialized finite gluing.  Each summand is required to vanish on
all middle partitions where the total is undetected; heredity then needs no
separate hypothesis. -/
theorem middleConnected_sum_of_kernel_of_summandHubPath {ι : Type*} (s : Finset ι)
    (p : ι → Equiv.Perm (Fin m) → F)
    (hkernel : ∀ i ∈ s, ∀ U : Finset (Fin m), U.card = q →
      ¬ Detected (∑ j ∈ s, p j) U → ∀ σ, partSum (p i) U σ = 0)
    (hconn : ∀ i ∈ s, MiddleConnected (p i) q u)
    (hhub : ∀ i ∈ s, ∀ j ∈ s,
      Relation.ReflTransGen (SummandHubStep s p q) i j) :
    MiddleConnected (∑ i ∈ s, p i) q u := by
  apply middleConnected_sum_of_summandHubPath s p
  · intro i hi
    exact middleHereditary_of_partSum_eq_zero_on_undetected (hkernel i hi)
  · exact hconn
  · exact hhub

end Zpd.PaperM2.SupportSurgery

