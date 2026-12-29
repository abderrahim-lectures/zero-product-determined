import Research.Zpd.PaperNullstellensatzM2NondegenerateCriterion
import Research.Zpd.PaperNullstellensatzM2HalfDetected
import Research.Zpd.PaperNullstellensatzM2PurePartition
import Research.Zpd.PaperNullstellensatzM2MinimalComplement
import Research.Zpd.PaperNullstellensatzM2DepthFourAudit
import Research.Zpd.PaperNullstellensatzM2UniformTargetClosed

/- Arithmetic certificates use named steps and an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# Unconditional regions for the nondegenerate pure partition property

The canonical generic-shift theorem reduces the pure partition problem to
nondegenerate pairs, but does not prove the nondegenerate property.  This
module proves that property over every field in the entire low-degree source
range through degree ten, apart from the first open pair `(7, 10)`.  The
argument uses the *pure* half-detected partition theorem and the already
proved pure `(6, 8)` boundary theorem; it does not use a matrix zero-locus
hypothesis.

We also record the exact nonzero-scalar minimal-detection normal form supplied
by nondegeneracy, and a general reduction to the open even boundaries.  No
unconditional assertion is made at `(7, 10)` or at the higher even boundaries.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateUnconditional

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- Every pure partition theorem specializes to nondegenerate pairs by
forgetting the nonzero-scalar part of their definition. -/
theorem nondegeneratePartitionLemma_of_partitionLemma
    (h : PartitionLemma F d m) : NondegeneratePartitionLemma F d m := by
  intro γ δ hpair
  exact h γ δ hpair.1

/-- The half-detected numerical bound proves the nondegenerate pure property
over an arbitrary field.  This is a pure staircase statement, not a source
zero-locus wrapper. -/
theorem nondegeneratePartitionLemma_of_half_detected_bound
    (hbound : m + m / 2 < 2 * d) : NondegeneratePartitionLemma F d m := by
  apply nondegeneratePartitionLemma_of_partitionLemma
  exact Zpd.PaperM2.HalfDetected.partitionLemma_of_half_detected_bound hbound

/-- Pure partition closure for every source-range pair with matrix dimension
at most six.  At `(6, 8)` the half-detected inequality is an equality, so we
use the canonical pure boundary theorem.  In every other case the inequality
is strict and the half-detected theorem applies. -/
theorem partitionLemma_of_le_six_source
    (hd6 : d ≤ 6) (hsource : m < 2 * d - 3) : PartitionLemma F d m := by
  by_cases hboundary : d = 6 ∧ m = 8
  · obtain ⟨rfl, rfl⟩ := hboundary
    exact Zpd.PaperM2.Integration.partitionLemma_six_eight
  · apply Zpd.PaperM2.HalfDetected.partitionLemma_of_half_detected_bound
    have hbound : m + m / 2 < 2 * d := by omega; done
    exact hbound

/-- Nondegenerate pure partition closure for every source-range pair with
matrix dimension at most six. -/
theorem nondegeneratePartitionLemma_of_le_six_source
    (hd6 : d ≤ 6) (hsource : m < 2 * d - 3) :
    NondegeneratePartitionLemma F d m := by
  exact nondegeneratePartitionLemma_of_partitionLemma
    (partitionLemma_of_le_six_source hd6 hsource)

/-- Sharp low-degree pure closure: throughout the source range, every pair
with `m ≤ 10` except `(d,m) = (7,10)` has a pure partition theorem.  For
`d ≥ 8` the half-detected bound follows from `m ≤ 10`; for `d = 7`, exclusion
of `(7,10)` gives `m ≤ 9`; smaller dimensions use the preceding theorem. -/
theorem partitionLemma_of_le_ten_of_ne_seven_ten
    (hm : m ≤ 10) (hsource : m < 2 * d - 3)
    (hne : ¬ (d = 7 ∧ m = 10)) : PartitionLemma F d m := by
  by_cases hd6 : d ≤ 6
  · exact partitionLemma_of_le_six_source hd6 hsource
  · by_cases hd7 : d = 7
    · subst d
      apply Zpd.PaperM2.HalfDetected.partitionLemma_of_half_detected_bound
      have hm9 : m ≤ 9 := by
        by_contra hnot
        have hm10 : m = 10 := by omega; done
        exact hne ⟨rfl, hm10⟩
      have hboundSeven : m + m / 2 < 2 * 7 := by omega; done
      exact hboundSeven
    · apply Zpd.PaperM2.HalfDetected.partitionLemma_of_half_detected_bound
      have hd8 : 8 ≤ d := by omega; done
      have hboundLarge : m + m / 2 < 2 * d := by omega; done
      exact hboundLarge

/-- The nondegenerate pure property is unconditional over every field at all
source-range degrees at most ten except the first open instance `(7,10)`.
The exception is an explicit numerical premise, not a hidden existence
assumption. -/
theorem nondegeneratePartitionLemma_of_le_ten_of_ne_seven_ten
    (hm : m ≤ 10) (hsource : m < 2 * d - 3)
    (hne : ¬ (d = 7 ∧ m = 10)) : NondegeneratePartitionLemma F d m := by
  exact nondegeneratePartitionLemma_of_partitionLemma
    (partitionLemma_of_le_ten_of_ne_seven_ten hm hsource hne)

/-- The canonical target-minimal-four exclusion settles the exceptional
`(7,10)` instance of the nondegenerate pure property as well.  This is a
conditional reduction with the canonical open premise kept explicit. -/
theorem nondegeneratePartitionLemma_seven_ten_of_targetMinimalFourExclusion
    (hfour : Zpd.PaperM2.SeparatorAssembly.TargetMinimalFourExclusion F) :
    NondegeneratePartitionLemma F 7 10 := by
  apply nondegeneratePartitionLemma_of_partitionLemma
  exact Zpd.PaperM2.SeparatorAssembly.partitionLemma_seven_ten_of_targetMinimalFourExclusion
    hfour

/-- Combining the unconditional low-degree region with the canonical remaining
premise reduces every nondegenerate pure instance of source-range degree at
most ten to `TargetMinimalFourExclusion`, and only the `(7,10)` branch uses
that premise. -/
theorem nondegeneratePartitionLemma_of_le_ten_of_targetMinimalFourExclusion
    (hfour : Zpd.PaperM2.SeparatorAssembly.TargetMinimalFourExclusion F)
    (hm : m ≤ 10) (hsource : m < 2 * d - 3) :
    NondegeneratePartitionLemma F d m := by
  by_cases hboundary : d = 7 ∧ m = 10
  · obtain ⟨rfl, rfl⟩ := hboundary
    exact nondegeneratePartitionLemma_seven_ten_of_targetMinimalFourExclusion hfour
  · exact nondegeneratePartitionLemma_of_le_ten_of_ne_seven_ten
      hm hsource hboundary

/-- Nondegeneracy gives a particularly clean minimal-detection certificate
for a nonzero source.  Start with the universally detected full label set,
refine to an inclusion-minimal detected set, and use the source range to make
it allowed.  The local scalar is nonzero by nondegeneracy, while the canonical
odd-gap theorem bounds the minimal set by half the labels. -/
theorem exists_minimalDetected_nonzero_scalar_of_nondegenerate
    (hsource : m < 2 * d - 3) (h : NondegeneratePartitionPair α β d)
    (hα : α ≠ 0) :
    ∃ (T : Finset (Fin m)) (lam : F),
      MinimalDetected α T ∧ T.card < d ∧ 2 * T.card ≤ m ∧ lam ≠ 0 ∧
        ∀ σ : Equiv.Perm (Fin m), partSum β T σ = lam * partSum α T σ := by
  have huniv : Detected α (Finset.univ : Finset (Fin m)) :=
    Zpd.PaperM2.LowBoundary.detected_univ_of_ne_zero hα
  obtain ⟨T, _hTsub, hTmin⟩ := exists_minimalDetected_subset huniv
  have hTcard : T.card < d := card_lt_of_minimalDetected_source hsource hTmin
  obtain ⟨lam, hlamne, hlam⟩ := h.2 T hTcard hTmin.1
  have hThalf : 2 * T.card ≤ m :=
    Zpd.PaperM2.MinimalComplement.two_mul_card_le_of_minimalDetected hTmin
  exact ⟨T, lam, hTmin, hTcard, hThalf, hlamne, hlam⟩

/-- A zero source in a nondegenerate source-range pair forces the target to
vanish pointwise.  This uses the canonical support equality in both
directions; unlike the unrestricted one-way problem, no detected-set search
or connectivity premise is needed in this case. -/
theorem eq_zero_of_nondegeneratePartitionPair_zero_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegeneratePartitionPair (0 : Equiv.Perm (Fin m) → F) β d) :
    β = 0 := by
  funext σ
  by_contra hβ
  have hiff := apply_ne_zero_iff_of_nondegeneratePartitionPair_source
    hd hm hsource h (σ := σ)
  have hzero : (0 : Equiv.Perm (Fin m) → F) σ ≠ 0 := hiff.mp hβ
  exact hzero rfl

/-- General reduction of the nondegenerate pure property to the open even
boundaries.  Dimensions at most six use the unconditional theorem above.  At
larger dimension `d`, the hypothesis supplies the pure theorem at
`(d, 2*d-4)` after writing `q = d-2`, and right-suspension descent handles all
smaller source-range degrees. -/
theorem nondegeneratePartitionLemma_of_evenBoundary
    (hEven : ∀ q : ℕ, 5 ≤ q → PartitionLemma F (q + 2) (2 * q))
    (_hd : 2 ≤ d) (hsource : m < 2 * d - 3) :
    NondegeneratePartitionLemma F d m := by
  apply nondegeneratePartitionLemma_of_partitionLemma
  by_cases hd6 : d ≤ 6
  · exact partitionLemma_of_le_six_source hd6 hsource
  · let q := d - 2
    have hq : 5 ≤ q := by
      dsimp only [q]
      have hq' : 5 ≤ d - 2 := by omega; done
      exact hq'
    have hPart := hEven q hq
    have hdq : q + 2 = d := by
      dsimp only [q]
      have hdq' : d - 2 + 2 = d := by omega; done
      exact hdq'
    rw [hdq] at hPart
    apply Zpd.PaperM2.DepthFourAudit.partitionLemma_of_le_of_succ
      (n := 2 * q) (m := m)
    · dsimp only [q]
      have hmBound : m ≤ 2 * (d - 2) := by omega; done
      exact hmBound
    · exact hPart

end Zpd.PaperM2.NondegenerateUnconditional
