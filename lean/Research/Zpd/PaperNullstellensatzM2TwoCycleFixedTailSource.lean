import Research.Zpd.PaperNullstellensatzM2TwoCycleFixedTail

/-!
# Source-range form of two cycles with a fixed tail

The literal source inequality implies the active-cycle-plus-staircase budget.
Thus the fixed-tail exclusion can be used directly from the paper's source
range, without a separate dimension hypothesis.
-/

open scoped BigOperators
open Equiv Matrix
open Classical

namespace Zpd.PaperM2.TwoCycleFixedTail

open Zpd.PaperM2.StaircasePencil

universe u
variable {F : Type u} [Field F]

/-- The source inequality supplies the active-cycle-plus-tail dimension
budget, including all parities of the two cycles and of the tail. -/
lemma activeTerminal_add_tail_le_of_sourceRange {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hsource : n₁ + n₂ + (r + 1) < 2 * (d + 1) - 3) :
    activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d := by
  unfold activeTerminal
  have hfinal : n₁ / 2 + 1 + n₂ / 2 + (r + 2) / 2 ≤ d := by
    omega; done
  exact hfinal

/-- Literal source-range corollary of the fixed-tail two-cycle exclusion. -/
theorem false_of_minimal_scalar_pair_twoCycleTail_exactDistance_of_sourceRange
    {n₁ n₂ d r : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hsource : n₁ + n₂ + (r + 1) < 2 * (d + 1) - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + (r + 1)) (d + 1) α ⊆
      ZPm F (n₁ + n₂ + (r + 1)) (d + 1) β) : False := by
  have hd := activeTerminal_add_tail_le_of_sourceRange
    (n₁ := n₁) (n₂ := n₂) (d := d) (r := r) hn₁ hn₂ hsource
  exact false_of_minimal_scalar_pair_twoCycleTail_exactDistance
    hn₁ hn₂ hd α β lam hαid hαfull hst hmin hβ hZ

end Zpd.PaperM2.TwoCycleFixedTail
