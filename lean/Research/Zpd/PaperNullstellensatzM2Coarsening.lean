import Research.Zpd.PaperNullstellensatzM2PartitionPencil
import Research.Zpd.PaperNullstellensatzM2SingletonCover

/-!
# Coarsening and maximal staircase partitions

This canonical module collects the coarsening lemmas already used implicitly by
the active-graph reduction: a block equation on a refined partition `V` yields
the same scalar equation on every coarser partition `U ⊆ V`, and detection is
upward closed under refinement.  It also shows that in the source range the
maximal `min (d-1) m` equations suffice, and records the corresponding
conditional active-connectivity source reduction.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]

/-- A fine block equation coarsens with unchanged scalar. -/
theorem partSum_proportional_of_subset
    {γ δ : Equiv.Perm (Fin m) → F} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) {lam : F}
    (hV : ∀ σ, partSum δ V σ = lam * partSum γ V σ)
    (σ0 : Equiv.Perm (Fin m)) :
    partSum δ U σ0 = lam * partSum γ U σ0 := by
  classical
  set kU : Fin m → ℕ := fun j => before U σ0 j with hkU
  set S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun τ => (fun j : Fin m => before U τ j) = kU) with hS
  have hSb : ∀ τ : Equiv.Perm (Fin m),
      τ ∈ S ↔ (fun j : Fin m => before U τ j) = kU := by
    intro τ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  let g : Equiv.Perm (Fin m) → (Fin m → ℕ) := fun τ j => before V τ j
  let T : Finset (Fin m → ℕ) := S.image g
  have hgT : ∀ τ ∈ S, g τ ∈ T := fun τ hτ => Finset.mem_image_of_mem g hτ
  have hfibγ := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := g) (f := γ) hgT
  have hfibδ := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := g) (f := δ) hgT
  have hSUγ : S.sum γ = partSum γ U σ0 := by
    rw [partSum_eq_sum_key]
  have hSUδ : S.sum δ = partSum δ U σ0 := by
    rw [partSum_eq_sum_key]
  have hstep : ∀ y ∈ T,
      (S.filter (fun x => g x = y)).sum δ =
        lam * (S.filter (fun x => g x = y)).sum γ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ρ, hρS, hgy⟩
    have hfil : S.filter (fun x => g x = y) =
        Finset.univ.filter (fun x => g x = y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        exact hx.2
      · intro hx
        refine ⟨?_, hx⟩
        apply (hSb x).mpr
        have hVx : g x = g ρ := by rw [hx, hgy]
        have hUx := blockKey_mono hUV hVx
        rw [hUx]
        exact (hSb ρ).mp hρS
    have h1 : (Finset.univ.filter (fun x => g x = y)) =
        Finset.univ.filter (fun x => g x = g ρ) := by rw [hgy]
    have hpartγ : (S.filter (fun x => g x = y)).sum γ = partSum γ V ρ := by
      rw [hfil, h1]
      exact (partSum_eq_sum_key γ V ρ).symm
    have hpartδ : (S.filter (fun x => g x = y)).sum δ = partSum δ V ρ := by
      rw [hfil, h1]
      exact (partSum_eq_sum_key δ V ρ).symm
    rw [hpartδ, hpartγ, hV ρ]
  have hstepSum : T.sum (fun y => (S.filter (fun x => g x = y)).sum δ) =
      lam * T.sum (fun y => (S.filter (fun x => g x = y)).sum γ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact hstep y hy
  rw [← hSUδ, ← hSUγ, ← hfibδ, ← hfibγ]
  exact hstepSum

/-- Detection passes from a coarse partition to every finer partition. -/
lemma Detected.mono {α : Equiv.Perm (Fin m) → F} {U V : Finset (Fin m)}
    (hUV : U ⊆ V) (hdet : Detected α U) : Detected α V := by
  by_contra hV
  obtain ⟨σ, hσ⟩ := hdet
  have hVzero : ∀ τ : Equiv.Perm (Fin m), partSum α V τ = 0 := by
    intro τ
    by_contra hne
    exact hV ⟨τ, hne⟩
  have hprop : ∀ τ : Equiv.Perm (Fin m),
      partSum (0 : Equiv.Perm (Fin m) → F) V τ = (1 : F) * partSum α V τ := by
    intro τ
    rw [partSum_zero, hVzero, mul_zero]
  have hc := partSum_proportional_of_subset
    (γ := α) (δ := (0 : Equiv.Perm (Fin m) → F)) hUV hprop σ
  rw [partSum_zero, one_mul] at hc
  exact hσ hc.symm

/-- In the source indexing, maximal `min (d - 1) m` partitions generate the
full proposition by extending every smaller allowed set and coarsening. -/
theorem partitionProp_of_maximal_source {α β : Equiv.Perm (Fin m) → F}
    (hd : 2 ≤ d)
    (hmax : MaximalPartitionProp α β (min (d - 1) m)) :
    PartitionProp α β d := by
  intro U hUcard
  have hUm : U.card ≤ m := by
    have h := Finset.card_le_card (Finset.subset_univ U)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hUbound : U.card ≤ min (d - 1) m := by
    apply le_min
    · omega
    · exact hUm
  have huα : min (d - 1) m ≤ Fintype.card (Fin m) := by
    simpa only [Fintype.card_fin] using min_le_right (d - 1) m
  obtain ⟨W, hUW, hWcard⟩ := Finset.exists_superset_card_eq hUbound huα
  obtain ⟨lam, hW⟩ := hmax W hWcard
  exact ⟨lam, fun σ => partSum_proportional_of_subset hUW hW σ⟩

/-- Source-range reduction using only maximal block equations and active
connectivity. -/
theorem exists_smul_of_maximal_activeConnected_source
    {α β : Equiv.Perm (Fin m) → F} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3)
    (hconn : ActiveConnected α (min (d - 1) m))
    (hmax : MaximalPartitionProp α β (min (d - 1) m)) :
    ∃ lam : F, β = lam • α := by
  have hu : min (d - 1) m < d := by
    exact lt_of_le_of_lt (min_le_left (d - 1) m)
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  exact exists_smul_of_activeConnected hu (singletonCover_source hd hm hsource)
    hconn (partitionProp_of_maximal_source hd hmax)

end Zpd.PaperM2.PartitionKernel
