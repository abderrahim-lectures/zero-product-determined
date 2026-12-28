import Research.Zpd.PaperNullstellensatzM2StatementAudit
import Research.Zpd.PaperNullstellensatzM2ReducedPrefix

/-!
# Depth-three reduction of zero-total middle connectivity

At an even boundary, the canonical small-detected-set theorem proves middle
connectivity whenever a detected set has cardinality at most two.  Hence a
possible disconnected zero-total vector lies in `LowMarginKernel α 3`.
Conversely, that kernel contains the empty marginal and therefore forces the
total coefficient sum to vanish.  This gives an exact equivalence, not merely
a sufficient condition.

The remaining depth-three premise is explicit.  No connectivity theorem is
asserted here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthThreeConnectivity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportSurgery

universe u

/-- The exact remaining depth-three form of even-boundary middle connectivity. -/
def DepthThreeMiddleConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin (2 * q)) → F,
    LowMarginKernel α 3 → MiddleConnected α q (q + 1)

/-- The empty marginal in the depth-three low-margin kernel is zero total. -/
lemma sum_eq_zero_of_lowMarginKernel_three
    {F : Type*} [Field F] {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    (hK : LowMarginKernel α 3) : (∑ σ, α σ) = 0 := by
  have hempty : (∅ : Finset (Fin (2 * q))).card < 3 := by
    rw [Finset.card_empty]
    exact of_decide_eq_true rfl
  have hzero := hK ∅ hempty (1 : Equiv.Perm (Fin (2 * q)))
  rw [Zpd.PaperM2.StaircasePencil.partSum_empty] at hzero
  exact hzero

/-- Zero-total middle connectivity is exactly the depth-three low-margin
problem.  The small-detected branch is already proved unconditionally. -/
theorem depthThreeMiddleConnected_iff_zeroTotal
    {F : Type*} [Field F] {q : ℕ} :
    DepthThreeMiddleConnected F q ↔
      ∀ α : Equiv.Perm (Fin (2 * q)) → F,
        (∑ σ, α σ) = 0 → MiddleConnected α q (q + 1) := by
  constructor
  · intro hthree α _hsum
    by_cases hsmall : ∃ H : Finset (Fin (2 * q)),
        Detected α H ∧ H.card ≤ 2
    · obtain ⟨H, hHdet, hHcard⟩ := hsmall
      exact middleConnected_of_detected_card_le_two_even hHdet hHcard
    · apply hthree α
      intro U hUcard σ
      by_contra hne
      apply hsmall
      have hUle : U.card ≤ 2 := by omega
      exact ⟨U, ⟨σ, hne⟩, hUle⟩
  · intro hall α hK
    apply hall α
    exact sum_eq_zero_of_lowMarginKernel_three hK

/-- The support-reduced predicate has the same depth-three formulation;
support reduction does not add any hypothesis to this equivalence. -/
theorem reducedZeroTotalMiddleConnected_iff_depthThree
    {F : Type*} [Field F] {q : ℕ} (hq : 1 ≤ q) :
    ReducedZeroTotalMiddleConnected F q ↔ DepthThreeMiddleConnected F q := by
  exact (reducedZeroTotalMiddleConnected_iff hq).trans
    depthThreeMiddleConnected_iff_zeroTotal.symm

/-- Depth-three low-margin vanishing is exactly membership in the 3-cube span. -/
theorem lowMarginKernel_three_iff_mem_cubeSpan
    {F : Type*} [Field F] {q : ℕ} (α : Equiv.Perm (Fin (2 * q)) → F) :
    LowMarginKernel α 3 ↔ α ∈ cubeSpan F (2 * q) 3 := by
  constructor
  · intro hK
    exact lowMarginKernel_le_cubeSpan (F := F) (m := 2 * q) (t := 3)
      (of_decide_eq_true rfl) hK
  · intro hmem
    exact cubeSpan_le_lowMarginKernel (F := F) (m := 2 * q) (t := 3) hmem

/-- The same remaining premise expressed directly on the span of depth-three
cubes. -/
def DepthThreeCubeSpanConnected (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α : Equiv.Perm (Fin (2 * q)) → F,
    α ∈ cubeSpan F (2 * q) 3 → MiddleConnected α q (q + 1)

/-- The low-margin and cube-span versions are definitionally equivalent via the
canonical filtration theorem. -/
theorem depthThreeCubeSpanConnected_iff
    {F : Type*} [Field F] {q : ℕ} :
    DepthThreeCubeSpanConnected F q ↔ DepthThreeMiddleConnected F q := by
  constructor
  · intro hcube α hK
    apply hcube α
    exact (lowMarginKernel_three_iff_mem_cubeSpan α).mp hK
  · intro hthree α hmem
    apply hthree α
    exact (lowMarginKernel_three_iff_mem_cubeSpan α).mpr hmem

/-- If depth-three middle connectivity is proved over every infinite field in
the open range, the full corrected source statement follows.  The depth-three
hypothesis is an explicit remaining premise, not an asserted theorem. -/
theorem paper_thm_source_statement_of_depthThree_infiniteFields
    (hthree : ∀ (L : Type u) [Field L] [Infinite L] (q : ℕ),
      5 ≤ q → DepthThreeMiddleConnected L q) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.StatementAudit.paper_thm_source_statement_of_reducedZeroTotal_infiniteFields
  intro L _instL _instInfinite q hq
  have hq1 : 1 ≤ q := by omega
  exact (reducedZeroTotalMiddleConnected_iff_depthThree hq1).mpr (hthree L q hq)

end Zpd.PaperM2.DepthThreeConnectivity
