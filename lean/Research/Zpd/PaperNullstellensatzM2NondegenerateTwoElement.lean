import Research.Zpd.PaperNullstellensatzM2NondegenerateConnectivity
import Mathlib.RingTheory.Fintype

/-!
# Nondegenerate partition pairs over a two-element field

Nondegeneracy identifies the coefficient supports of the two vectors.  Over a
field with exactly two elements, every nonzero coefficient is one, so the two
vectors are literally equal.  This proves the canonical nondegenerate pure and
zero-total partition properties throughout the source range, without using
connectivity or a low-margin expansion.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateTwoElement

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- A nonzero element of a two-element field is one. -/
lemma eq_one_of_ne_zero_of_fintypeCard_two [Fintype F]
    (hF : Fintype.card F = 2) {x : F} (hx : x ≠ 0) : x = 1 := by
  have huniv : (Finset.univ : Finset F) = {0, 1} :=
    Finset.univ_of_card_le_two hF.le
  have hxmem : x ∈ ({0, 1} : Finset F) := by
    rw [← huniv]
    exact Finset.mem_univ x
  have hcases : x = 0 ∨ x = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hxmem
  rcases hcases with hxzero | hxone
  · exact (hx hxzero).elim
  · exact hxone

/-- At each word, a nondegenerate source-range pair over a two-element field
has equal coefficients.  The zero case uses support equality; in the nonzero
case both coefficients are one. -/
theorem apply_eq_of_nondegeneratePartitionPair_of_fintypeCard_two [Fintype F]
    (hF : Fintype.card F = 2) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (h : NondegeneratePartitionPair α β d)
    (σ : Equiv.Perm (Fin m)) : β σ = α σ := by
  have hiff : β σ ≠ 0 ↔ α σ ≠ 0 :=
    apply_ne_zero_iff_of_nondegeneratePartitionPair_source hd hm hsource h
  by_cases hα : α σ = 0
  · have hβ : β σ = 0 := by
      by_contra hβne
      exact (hiff.mp hβne) hα
    rw [hα, hβ]
  · have hβne : β σ ≠ 0 := hiff.mpr hα
    have hαone : α σ = 1 := eq_one_of_ne_zero_of_fintypeCard_two hF hα
    have hβone : β σ = 1 := eq_one_of_ne_zero_of_fintypeCard_two hF hβne
    rw [hαone, hβone]

/-- The two coefficient functions of a nondegenerate source-range pair over a
two-element field are equal. -/
theorem eq_of_nondegeneratePartitionPair_of_fintypeCard_two [Fintype F]
    (hF : Fintype.card F = 2) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (h : NondegeneratePartitionPair α β d) :
    β = α := by
  funext σ
  exact apply_eq_of_nondegeneratePartitionPair_of_fintypeCard_two
    hF hd hm hsource h σ

/-- Unconditional two-element-field case of the canonical
`NondegeneratePartitionLemma`, in the full positive source range. -/
theorem nondegeneratePartitionLemma_of_fintypeCard_two [Fintype F]
    (hF : Fintype.card F = 2) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) : NondegeneratePartitionLemma F d m := by
  intro γ δ h
  refine ⟨1, ?_⟩
  have hδγ : δ = γ :=
    eq_of_nondegeneratePartitionPair_of_fintypeCard_two hF hd hm hsource h
  rw [hδγ, one_smul]

/-- Unconditional two-element-field case of the canonical nondegenerate
zero-total partition property.  The stronger pure result just proved makes
both vanishing-total hypotheses redundant. -/
theorem nondegenerateZeroTotalPartitionProperty_of_fintypeCard_two [Fintype F]
    (hF : Fintype.card F = 2) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) :
    NondegenerateZeroTotalPartitionProperty F d m := by
  intro γ δ h _hγtotal _hδtotal
  exact nondegeneratePartitionLemma_of_fintypeCard_two
    hF hd hm hsource γ δ h

end Zpd.PaperM2.NondegenerateTwoElement
