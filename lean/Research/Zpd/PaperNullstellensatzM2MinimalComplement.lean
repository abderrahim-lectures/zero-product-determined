import Research.Zpd.PaperNullstellensatzM2ComplementBoundary

/-!
# Minimal detected sets at the even boundary

This scratch module combines the unconditional odd-gap bound of P116 with the
minimal-detected complement theorem of P119.  At length `m = 2 * q`, every
inclusion-minimal detected set has at most `q` elements, and inside its
detected complement there is another inclusion-minimal detected set disjoint
from it.  These are structural consequences only; they do not assert middle
connectivity.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MinimalComplement

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.ComplementBoundary

variable {q : ℕ} {F : Type*} [Field F]

/-- The number of odd gaps is at most the total number of outside labels. -/
lemma oddGapCount_le_sub_card {m : ℕ} (T : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    oddGapCount T σ ≤ m - T.card := by
  calc
    oddGapCount T σ = ∑ j : Fin (T.card + 1), gapVector T σ j % 2 := rfl
    _ ≤ ∑ j : Fin (T.card + 1), gapVector T σ j := by
        apply Finset.sum_le_sum
        intro j _hj
        have hmod := Nat.mod_two_eq_zero_or_one (gapVector T σ j)
        have hle : gapVector T σ j % 2 ≤ gapVector T σ j := by
          rcases hmod with h | h <;> omega
        exact hle
    _ = m - T.card := sum_gapVector T σ

/-- Every inclusion-minimal detected set in any word length has at most half
the labels.  The proof combines the odd-gap mass bound with the fact that odd
gaps are a subset of the `m - |T|` outside labels. -/
theorem two_mul_card_le_of_minimalDetected
    {m : ℕ} {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hmin : MinimalDetected α T) : 2 * T.card ≤ m := by
  have hminErase : ∀ a ∈ T, ¬ Detected α (T.erase a) := by
    intro a ha hdet
    have hsub : T.erase a ⊂ T := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.erase_subset a T, ?_⟩
      intro heq
      have hmem : a ∈ T.erase a := by rw [heq]; exact ha
      exact Finset.notMem_erase a T hmem
    exact hmin.2 (T.erase a) hsub hdet
  obtain ⟨σ, _hdet, hbound⟩ :=
    exists_partSum_ne_zero_three_mul_card_le_add_oddGapCount hmin.1 hminErase
  have hodd := oddGapCount_le_sub_card (m := m) T σ
  have hcard : T.card ≤ m := by
    have hc := Finset.card_le_card (Finset.subset_univ T)
    simpa only [Finset.card_univ, Fintype.card_fin] using hc
  have hle : 3 * T.card ≤ m + (m - T.card) := le_trans hbound (by omega)
  have hfinal : 2 * T.card ≤ m := by omega
  exact hfinal

/-- Every inclusion-minimal detected set at the even boundary has at most half
the labels, i.e. at most `q` in `Fin (2*q)`. -/
theorem card_le_half_of_minimalDetected_even
    {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hmin : MinimalDetected α T) : T.card ≤ q := by
  have hhalf := two_mul_card_le_of_minimalDetected hmin
  exact by omega

/-- Every inclusion-minimal detected set in any word length has a disjoint
inclusion-minimal detected subset inside its detected complement. -/
theorem exists_disjoint_minimalDetected_of_MinimalDetected
    {m : ℕ} {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    (hmin : MinimalDetected α T) :
    ∃ S : Finset (Fin m),
      MinimalDetected α S ∧ Disjoint T S ∧ 2 * S.card ≤ m := by
  have hdetC : Detected α Tᶜ := detected_compl_of_MinimalDetected hmin
  obtain ⟨S, hSC, hSmin⟩ := exists_minimalDetected_subset hdetC
  have hdisj : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro a haT haS
    exact (Finset.mem_compl.mp (hSC haS)) haT
  exact ⟨S, hSmin, hdisj, two_mul_card_le_of_minimalDetected hSmin⟩

/-- Even-boundary form: the disjoint minimal detected set has cardinality at
most `q`. -/
theorem exists_disjoint_minimalDetected_of_MinimalDetected_even
    {α : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))}
    (hmin : MinimalDetected α T) :
    ∃ S : Finset (Fin (2 * q)),
      MinimalDetected α S ∧ Disjoint T S ∧ S.card ≤ q := by
  obtain ⟨S, hSmin, hdisj, hhalf⟩ :=
    exists_disjoint_minimalDetected_of_MinimalDetected hmin
  exact ⟨S, hSmin, hdisj, by omega⟩

end Zpd.PaperM2.MinimalComplement
