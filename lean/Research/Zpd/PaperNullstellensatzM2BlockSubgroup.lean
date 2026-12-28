import Research.Zpd.PaperNullstellensatzM2GroupAlgebra
import Research.Zpd.PaperNullstellensatzM2RepresentationMarginals

/-!
# Staircase blocks as cosets of subgroups

The retained-label incident comparisons define a subgroup of position
permutations.  Its right coset through the base word is exactly the canonical
staircase block, and the block indicator is the corresponding finite subgroup
sum (with inverses).  The arguments use only finite linear order and group
identities, and hence work over every coefficient field.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.GroupAlgebra

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.RepresentationMarginals

universe u

/-- Reversing both sides of a preserved strict comparison preserves the
reverse comparison as well. -/
lemma lt_rev_iff_of_lt_iff {α : Type*} [LinearOrder α] {p : α → α}
    (hp : Function.Injective p) {x y : α}
    (h : p x < p y ↔ x < y) : p y < p x ↔ y < x := by
  constructor
  · intro hy
    by_contra hn
    have hxy : x ≤ y := le_of_not_gt hn
    rcases hxy.eq_or_lt with heq | hlt
    · subst y
      exact (lt_irrefl _ hy).elim
    · have hp' := h.mpr hlt
      exact (not_lt_of_gt hp') hy
  · intro hyx
    have hnot : ¬ p x < p y := by
      intro hp'
      have hxy := h.mp hp'
      exact (not_lt_of_ge (le_of_lt hyx)) hxy
    have hne : p y ≠ p x := by
      intro heq
      have hyxeq : y = x := hp heq
      subst y
      exact (lt_irrefl _ hyx).elim
    exact lt_of_le_of_ne (le_of_not_gt hnot) hne

/-- A permutation preserving every comparison incident to `x` fixes `x`.
The proof identifies the two lower intervals and compares their cardinalities. -/
lemma apply_eq_of_forall_lt_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (h : ∀ y, p x < p y ↔ x < y) : p x = x := by
  have hrev : ∀ y, p y < p x ↔ y < x := by
    intro y
    exact lt_rev_iff_of_lt_iff p.injective (h y)
  have hmap : (Finset.Iio x).map p.toEmbedding = Finset.Iio (p x) := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact Finset.mem_Iio.mpr ((hrev y).mpr (Finset.mem_Iio.mp hy))
    · intro hz
      have hzlt : z < p x := Finset.mem_Iio.mp hz
      have hback : p (p.symm z) = z := p.apply_symm_apply z
      have hy : p.symm z < x := by
        apply (hrev (p.symm z)).mp
        rw [hback]
        exact hzlt
      apply Finset.mem_map.mpr
      exact ⟨p.symm z, Finset.mem_Iio.mpr hy, hback⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, Fin.card_Iio, Fin.card_Iio] at hcard
  exact Fin.ext hcard.symm

/-- Right multiplication preserves a comparison whose left label is retained. -/
lemma incidentCompare_right_of_mem_left {m : ℕ} {U : Finset (Fin m)}
    {σ π : Equiv.Perm (Fin m)}
    (hπ : IncidentCompare U σ (σ * π)) {a b : Fin m} (ha : a ∈ U) :
    (π.symm (σ.symm a)).val < (π.symm (σ.symm b)).val ↔
      (σ.symm a).val < (σ.symm b).val := by
  exact (hπ a b (Or.inl ha)).symm

/-- Right multiplication also preserves a comparison whose right label is
retained, by reversing the comparison supplied by `IncidentCompare`. -/
lemma incidentCompare_right_of_mem_right {m : ℕ} {U : Finset (Fin m)}
    {σ π : Equiv.Perm (Fin m)}
    (hπ : IncidentCompare U σ (σ * π)) {a b : Fin m} (hb : b ∈ U) :
    (π.symm (σ.symm a)).val < (π.symm (σ.symm b)).val ↔
      (σ.symm a).val < (σ.symm b).val := by
  have hbase : π.symm (σ.symm b) < π.symm (σ.symm a) ↔ σ.symm b < σ.symm a := by
    simp only [Fin.lt_def]
    exact (hπ b a (Or.inl hb)).symm
  have hrev := lt_rev_iff_of_lt_iff π.symm.injective hbase
  simp only [Fin.lt_def] at hrev
  exact hrev

/-- A right multiplier fixing the incident comparisons fixes every retained
position. -/
lemma symm_retained_eq_of_incidentCompare {m : ℕ} {U : Finset (Fin m)}
    {σ π : Equiv.Perm (Fin m)}
    (hπ : IncidentCompare U σ (σ * π)) {a : Fin m} (ha : a ∈ U) :
    π.symm (σ.symm a) = σ.symm a := by
  apply apply_eq_of_forall_lt_iff
  intro y
  simp only [Fin.lt_def]
  have hcomp := (hπ a (σ y) (Or.inl ha)).symm
  have hsymm : ∀ z : Fin m, (σ * π).symm z = π.symm (σ.symm z) := by
    intro z
    rfl
  rw [hsymm a, hsymm (σ y)] at hcomp
  simpa only [Equiv.symm_apply_apply] using hcomp

/-- The position permutations preserving the staircase block anchored at `σ`. -/
def blockSubgroup {m : ℕ} (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Subgroup (Equiv.Perm (Fin m)) where
  carrier := {π | IncidentCompare U σ (σ * π)}
  one_mem' := by
    intro a b hab
    rfl
  mul_mem' := by
    intro p q hp hq
    have hfp : ∀ a ∈ U, p.symm (σ.symm a) = σ.symm a := by
      intro a ha
      exact symm_retained_eq_of_incidentCompare hp ha
    have hfq : ∀ a ∈ U, q.symm (σ.symm a) = σ.symm a := by
      intro a ha
      exact symm_retained_eq_of_incidentCompare hq ha
    intro a b hab
    by_cases ha : a ∈ U
    · have hpcomp := incidentCompare_right_of_mem_left hp ha (b := b)
      have hqcomp := incidentCompare_right_of_mem_left hq ha
        (b := σ (p.symm (σ.symm b)))
      simp only [Equiv.symm_apply_apply] at hqcomp
      rw [hfp a ha] at hpcomp
      change (σ.symm a).val < (σ.symm b).val ↔
        (q.symm (p.symm (σ.symm a))).val < (q.symm (p.symm (σ.symm b))).val
      rw [hfp a ha]
      exact (hqcomp.trans hpcomp).symm
    · have hb : b ∈ U := hab.resolve_left ha
      have hpcomp := incidentCompare_right_of_mem_right hp hb (a := a)
      have hqcomp := incidentCompare_right_of_mem_right hq hb
        (a := σ (p.symm (σ.symm a)))
      simp only [Equiv.symm_apply_apply] at hqcomp
      rw [hfp b hb] at hpcomp
      change (σ.symm a).val < (σ.symm b).val ↔
        (q.symm (p.symm (σ.symm a))).val < (q.symm (p.symm (σ.symm b))).val
      rw [hfp b hb]
      exact (hqcomp.trans hpcomp).symm
  inv_mem' := by
    intro p hp
    have hfp : ∀ a ∈ U, p.symm (σ.symm a) = σ.symm a := by
      intro a ha
      exact symm_retained_eq_of_incidentCompare hp ha
    have hfp' : ∀ a ∈ U, p (σ.symm a) = σ.symm a := by
      intro a ha
      have h := congrArg p (hfp a ha)
      simpa only [Equiv.apply_symm_apply] using h.symm
    have hsymm : ∀ x : Fin m, (σ * p⁻¹).symm x = p (σ.symm x) := by
      intro x
      rw [Equiv.Perm.inv_def]
      change p.symm.symm (σ.symm x) = p (σ.symm x)
      rw [Equiv.symm_symm]
    intro a b hab
    by_cases ha : a ∈ U
    · have hpcomp := incidentCompare_right_of_mem_left hp ha
        (b := σ (p (σ.symm b)))
      simp only [Equiv.symm_apply_apply] at hpcomp
      rw [hfp a ha] at hpcomp
      rw [hsymm a, hsymm b, hfp' a ha]
      exact hpcomp
    · have hb : b ∈ U := hab.resolve_left ha
      have hpcomp := incidentCompare_right_of_mem_right hp hb
        (a := σ (p (σ.symm a)))
      simp only [Equiv.symm_apply_apply] at hpcomp
      rw [hfp b hb] at hpcomp
      rw [hsymm a, hsymm b, hfp' b hb]
      exact hpcomp

/-- Membership in the block subgroup is exactly the canonical block relation
for the translated word. -/
lemma mem_blockSubgroup_iff {m : ℕ} (U : Finset (Fin m))
    (σ π : Equiv.Perm (Fin m)) :
    π ∈ blockSubgroup U σ ↔ SameBlock U σ (σ * π) := by
  change IncidentCompare U σ (σ * π) ↔ SameBlock U σ (σ * π)
  exact (sameBlock_iff_incidentCompare U σ (σ * π)).symm

/-- A staircase block is the right coset of its stabilizer. -/
lemma sameBlock_iff_mem_blockSubgroup {m : ℕ} (U : Finset (Fin m))
    (σ τ : Equiv.Perm (Fin m)) :
    SameBlock U σ τ ↔ σ⁻¹ * τ ∈ blockSubgroup U σ := by
  rw [mem_blockSubgroup_iff]
  have hgroup : σ * (σ⁻¹ * τ) = τ := by
    group
  rw [hgroup]

/-- Membership in the finite block has the same coset characterization. -/
lemma mem_blockWords_iff {m : ℕ} (U : Finset (Fin m))
    (σ τ : Equiv.Perm (Fin m)) :
    τ ∈ blockWords U σ ↔ σ⁻¹ * τ ∈ blockSubgroup U σ := by
  unfold blockWords
  rw [Finset.mem_filter]
  have huniv : τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))) := Finset.mem_univ τ
  rw [and_iff_right huniv]
  exact sameBlock_iff_mem_blockSubgroup U σ τ

/-- The subgroup sum with inverse basis elements. -/
noncomputable def blockSymmetrizer (F : Type u) [Field F] {m : ℕ}
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    MonoidAlgebra F (Equiv.Perm (Fin m)) :=
  ∑ π : blockSubgroup U σ, MonoidAlgebra.single (π : Equiv.Perm (Fin m))⁻¹ (1 : F)

/-- The finite block indicator is precisely the inverse subgroup sum. -/
theorem blockMultiplier_eq_blockSymmetrizer (F : Type u) [Field F] {m : ℕ}
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    blockMultiplier (F := F) U σ = blockSymmetrizer F U σ := by
  unfold blockMultiplier blockSymmetrizer
  apply Finset.sum_bij
    (fun τ hτ => ⟨σ⁻¹ * τ, (mem_blockWords_iff U σ τ).mp hτ⟩)
  · intro τ hτ
    exact Finset.mem_univ _
  · intro τ hτ ρ hρ heq
    have hvals : σ⁻¹ * τ = σ⁻¹ * ρ := congrArg Subtype.val heq
    have hcancel := congrArg (fun π : Equiv.Perm (Fin m) => σ * π) hvals
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hcancel
  · intro π hπ
    have hmem : σ * (π : Equiv.Perm (Fin m)) ∈ blockWords U σ := by
      apply (mem_blockWords_iff U σ _).mpr
      have hgroup : σ⁻¹ * (σ * (π : Equiv.Perm (Fin m))) = π := by
        group
      rw [hgroup]
      exact π.property
    refine ⟨σ * (π : Equiv.Perm (Fin m)), hmem, ?_⟩
    apply Subtype.ext
    dsimp only
    group
  · intro τ hτ
    have hgroup : ((σ⁻¹ * τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m))⁻¹ = τ⁻¹ * σ := by
      group
    rw [hgroup]

end Zpd.PaperM2.GroupAlgebra

namespace Zpd.PaperM2.GroupAlgebra

open Zpd.PaperM2.PartitionKernel

universe u

/-- Right multiplication by the inverse subgroup sum computes the canonical
staircase block sum at the base word. -/
theorem coeff_mul_blockSymmetrizer (F : Type u) [Field F] {m : ℕ}
    (α : Equiv.Perm (Fin m) → F) (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    ((toPermAlgebra α) * blockSymmetrizer F U σ).coeff σ = partSum α U σ := by
  rw [← blockMultiplier_eq_blockSymmetrizer]
  exact coeff_mul_blockMultiplier α U σ

end Zpd.PaperM2.GroupAlgebra
