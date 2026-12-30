import Research.Zpd.PaperNullstellensatzM2FourCycleJoin

/-!
# Mixed-parity vertex budgets for four joined cycles

The four-cycle terminal vertex is the sum of the four half-lengths plus three.
Writing `k` for the number of odd cycle lengths, a source inequality with an
additional offset `c` fits that terminal vertex whenever `3 ≤ k + c`.  Thus
three odd lengths need no offset, two odd lengths need offset one, one odd
length needs offset two, and the uniform all-parity offset is three.

We transport this sharpened budget to the arbitrary-first-endpoint exclusion.
Every source inequality and parity hypothesis remains explicit.
-/

set_option linter.unusedTactic false

namespace Zpd.PaperM2.FourCycleMixedParity

open Zpd.PaperM2.FourCycleJoin
open Zpd.PaperM2.ThreeCycleJoin
open Zpd.PaperM2.TwoCycleFixedTail
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.JoinDistance

universe u
variable {F : Type u} [Field F]

/-- **Exact mixed-parity vertex budget.**  If `k` is the number of odd cycle
lengths, the source inequality with offset `c` fits the fourth fresh vertex
interval whenever `3 ≤ k + c`.  The parity sum is literally the sum of the
four residues modulo two. -/
lemma fourCycleTerminal_lt_of_sourceRange_add_of_parityBudget
    {n₁ n₂ n₃ n₄ d c : ℕ}
    (hbudget : 3 ≤ n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2 + c)
    (hm : n₁ + n₂ + n₃ + n₄ + c < 2 * d - 3) :
    fourCycleTerminal n₁ n₂ n₃ n₄ < d := by
  unfold fourCycleTerminal threeCycleTerminal activeTerminal
  omega; done

/-- **Sharpness at the critical dimension.**  At the terminal dimension
itself, the offset source inequality holds exactly when the parity/offset
budget is at most two.  Thus offset two is genuinely necessary with one odd
length, offset one with two odd lengths, and offset three with none; the
literal inequality suffices once at least three lengths are odd. -/
lemma sourceRange_add_at_terminal_iff_parityBudget_lt_three
    {n₁ n₂ n₃ n₄ c : ℕ} :
    n₁ + n₂ + n₃ + n₄ + c <
        2 * fourCycleTerminal n₁ n₂ n₃ n₄ - 3 ↔
      n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2 + c < 3 := by
  unfold fourCycleTerminal threeCycleTerminal activeTerminal
  omega; done

/-- In the literal source range, three odd lengths already supply the exact
vertex budget.  Unlike the older all-odd corollary, the fourth length may be
either even or odd. -/
lemma fourCycleTerminal_lt_of_sourceRange_of_three_odd
    {n₁ n₂ n₃ n₄ d : ℕ}
    (hbudget : 3 ≤ n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2)
    (hm : n₁ + n₂ + n₃ + n₄ < 2 * d - 3) :
    fourCycleTerminal n₁ n₂ n₃ n₄ < d := by
  have hbudget0 : 3 ≤ n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2 + 0 := by
    simpa only [Nat.add_zero] using hbudget
  have hm0 : n₁ + n₂ + n₃ + n₄ + 0 < 2 * d - 3 := by
    simpa only [Nat.add_zero] using hm
  exact fourCycleTerminal_lt_of_sourceRange_add_of_parityBudget hbudget0 hm0

/-- **Arbitrary first endpoint with the mixed-parity offset budget.**  The
left-translated closest unequal-scalar pair is excluded whenever the parity
sum and offset fit the fresh vertices.  All coefficient, distance, scalar and
zero-locus hypotheses are unchanged from the exact-distance theorem. -/
theorem false_of_minimal_scalar_pair_leftFourCycle_of_sourceRange_add_of_parityBudget
    {n₁ n₂ n₃ n₄ d c : ℕ} (ψ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hbudget : 3 ≤ n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2 + c)
    (hm : n₁ + n₂ + n₃ + n₄ + c < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        transpositionDistance ψ (ψ * fourCycleFull
          (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
        transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆
      Zpd.PaperM2.ZPm F (n₁ + n₂ + n₃ + n₄) d β) : False := by
  have hd : 0 < d := by omega; done
  have hterminal : fourCycleTerminal n₁ n₂ n₃ n₄ < d :=
    fourCycleTerminal_lt_of_sourceRange_add_of_parityBudget hbudget hm
  have hm₁₂ : n₁ + n₂ < 2 * d - 3 := by omega; done
  exact false_of_minimal_scalar_pair_leftFourCycle_exactDistance
    ψ hn₁ hn₂ hn₃ hn₄ hd hterminal hm₁₂ α β lam hασ hατ hst hmin hβ hZ

/-- **Arbitrary first endpoint in the literal source range.**  At least three
odd cycle lengths suffice; no uniform `+3` strengthening and no all-odd
hypothesis remains.  The two endpoints are `ψ` and `ψ * fourCycleFull`, and
the closest-pair distance is the actual distance between those endpoints. -/
theorem false_of_minimal_scalar_pair_leftFourCycle_of_sourceRange_of_three_odd
    {n₁ n₂ n₃ n₄ d : ℕ} (ψ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)))
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂) (hn₃ : 3 ≤ n₃) (hn₄ : 3 ≤ n₄)
    (hbudget : 3 ≤ n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2)
    (hm : n₁ + n₂ + n₃ + n₄ < 2 * d - 3)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)) → F)
    (hασ : α ψ ≠ 0)
    (hατ : α (ψ * fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≠ 0)
    (hst : lam ψ ≠ lam (ψ * fourCycleFull
      (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + n₃ + n₄)),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        transpositionDistance ψ (ψ * fourCycleFull
          (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄)) ≤
        transpositionDistance π₁ π₂)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : Zpd.PaperM2.ZPm F (n₁ + n₂ + n₃ + n₄) d α ⊆
      Zpd.PaperM2.ZPm F (n₁ + n₂ + n₃ + n₄) d β) : False := by
  have hbudget0 : 3 ≤ n₁ % 2 + n₂ % 2 + n₃ % 2 + n₄ % 2 + 0 := by
    simpa only [Nat.add_zero] using hbudget
  have hm0 : n₁ + n₂ + n₃ + n₄ + 0 < 2 * d - 3 := by
    simpa only [Nat.add_zero] using hm
  exact false_of_minimal_scalar_pair_leftFourCycle_of_sourceRange_add_of_parityBudget
    ψ hn₁ hn₂ hn₃ hn₄ hbudget0 hm0 α β lam hασ hατ hst hmin hβ hZ

end Zpd.PaperM2.FourCycleMixedParity
