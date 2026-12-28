import Research.Zpd.PaperNullstellensatzM2ParityCover
import Research.Zpd.PaperNullstellensatzM2CubeFiltration

/-!
# Reduction of the even-boundary partition lemma to depth-four cube span

At the even source boundary `m = 2 * q`, `d = q + 2`, every partition pair
with a detected set of cardinality at most three is already proportional by
the canonical parity-cover criterion.  In the remaining case there is no
detected set of cardinality `< 4`, i.e. `α` lies in the low-marginal kernel
`K_{<4}`, which by the P117 cube-filtration theorem is exactly the span of
the depth-four disjoint-edge cubes.

Thus the entire open content of `PartitionLemma F (q + 2) (2 * q)` is the
case `LowMarginKernel α 4` (equivalently `α ∈ cubeSpan F (2 * q) 4`).
This module records that reduction; it does not assert the depth-four case.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourReduction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

variable {F : Type*} [Field F] {q : ℕ}

universe u

/-- The open depth-four case of the pure partition lemma at the even boundary
`(d, m) = (q + 2, 2 * q)`: a partition pair whose first vector has no
detected set of cardinality `< 4` must be globally proportional. -/
def DepthFourPartitionProperty (F : Type*) [Field F] (q : ℕ) : Prop :=
  ∀ α β : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α β (q + 2) →
      LowMarginKernel α 4 →
        ∃ lam : F, β = lam • α

/-- At length `2 * q`, having no detected set of cardinality `< 4` is
equivalent to lying in the span of depth-four cubes. -/
theorem lowMarginKernel_four_iff_mem_cubeSpan
    (α : Equiv.Perm (Fin (2 * q)) → F) :
    LowMarginKernel α 4 ↔ α ∈ cubeSpan F (2 * q) 4 := by
  constructor
  · intro hK
    exact lowMarginKernel_le_cubeSpan (F := F) (m := 2 * q) (t := 4)
      (by norm_num) hK
  · intro hmem
    exact cubeSpan_le_lowMarginKernel (F := F) (m := 2 * q) (t := 4) hmem

/-- `DepthFourPartitionProperty F q` implies the full pure partition lemma
at the even boundary `(d, m) = (q + 2, 2 * q)`. -/
theorem partitionLemma_evenBoundary_of_depthFour
    (h4 : DepthFourPartitionProperty F q) :
    PartitionLemma F (q + 2) (2 * q) := by
  intro α β hP
  by_cases hsmall : ∃ H : Finset (Fin (2 * q)), Detected α H ∧ H.card ≤ 3
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_even_boundary_of_card_le_three
      (q := q) hP hHdet hHcard
  · have hK : LowMarginKernel α 4 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hcard : U.card ≤ 3 := Nat.le_of_lt_succ hU
      exact hsmall ⟨U, hdet, hcard⟩
    exact h4 α β hP hK

/-- Pure partition lemma in the depth-four form at every even boundary. -/
theorem partitionLemma_evenBoundary_of_depthFour_all
    (h4 : ∀ (L : Type u) [Field L] (q : ℕ),
      DepthFourPartitionProperty L q) :
    ∀ (L : Type u) [Field L] (q : ℕ),
      PartitionLemma L (q + 2) (2 * q) := by
  intro L _instL q
  exact partitionLemma_evenBoundary_of_depthFour (F := L) (q := q) (h4 L q)

end Zpd.PaperM2.DepthFourReduction
