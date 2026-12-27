import Research.Zpd.PaperNullstellensatzM2CubeFiltration

/-!
# Comparison keys and the first nonzero cube-filtration level

This member module records two exact interfaces for a representation-theoretic
attack on `PartitionLemma`.  First, a staircase block is determined precisely
by the pairwise order comparisons incident to its retained label set.  Second,
if no set of cardinality `< t` detects `α`, then `PartitionProp α β d` (with
`t ≤ d`) forces both vectors into the canonical span of `t`-cubes.  The second
result is only a filtration interface: coherence of the local scalars at the
first detected level remains open.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.RepresentationMarginals

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- Two words have the same comparisons on every pair meeting `U`. -/
def IncidentCompare (U : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ a b : Fin m, (a ∈ U ∨ b ∈ U) →
    ((σ.symm a).val < (σ.symm b).val ↔ (τ.symm a).val < (τ.symm b).val)

/-- The canonical staircase key is exactly the incident-comparison key. -/
lemma sameBlock_iff_incidentCompare (U : Finset (Fin m))
    (σ τ : Equiv.Perm (Fin m)) :
    SameBlock U σ τ ↔ IncidentCompare U σ τ := by
  constructor
  · -- Split according to whether each endpoint is retained.
    intro h a b hab
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · -- Two retained labels are compared directly by `SameBlock`.
        exact h.1 a ha b hb
      · -- For retained `a` and outside `b`, compare the two `before` counts.
        calc
          (σ.symm a).val < (σ.symm b).val ↔
              before U σ a < before U σ b := lt_iff_before_lt ha hb
          _ ↔ before U τ a < before U τ b := by
            rw [before_eq_of_mem h ha, h.2 b hb]
          _ ↔ (τ.symm a).val < (τ.symm b).val :=
            (lt_iff_before_lt (σ := τ) ha hb).symm
    · by_cases hb : b ∈ U
      · -- For outside `a` and retained `b`, use the non-strict comparison form.
        calc
          (σ.symm a).val < (σ.symm b).val ↔
              before U σ a ≤ before U σ b := lt_iff_before_le ha hb
          _ ↔ before U τ a ≤ before U τ b := by
            rw [h.2 a ha, before_eq_of_mem h hb]
          _ ↔ (τ.symm a).val < (τ.symm b).val :=
            (lt_iff_before_le (σ := τ) ha hb).symm
      · -- The hypothesis is vacuous when neither endpoint is retained.
        exact False.elim (ha (hab.resolve_right hb))
  · -- Reconstruct relative order and every outside `before` count.
    intro h
    constructor
    · -- Comparisons between two retained labels are incident comparisons.
      intro a ha b hb
      exact h a b (Or.inl ha)
    · -- For an outside label, the two filtered retained sets are identical.
      intro j hj
      have hset :
          U.filter (fun u => (σ.symm u).val < (σ.symm j).val) =
            U.filter (fun u => (τ.symm u).val < (τ.symm j).val) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · -- A retained label before `j` in `σ` is before `j` in `τ`.
          rintro ⟨hu, hlt⟩
          exact ⟨hu, (h u j (Or.inl hu)).mp hlt⟩
        · -- Apply the same incident comparison in the reverse direction.
          rintro ⟨hu, hlt⟩
          exact ⟨hu, (h u j (Or.inl hu)).mpr hlt⟩
      unfold before
      rw [hset]

/-- Absence of detection below `t` is exactly the low-margin kernel condition. -/
lemma lowMarginKernel_of_not_detected_card_lt {α : Equiv.Perm (Fin m) → F}
    {t : ℕ} (h : ∀ U : Finset (Fin m), U.card < t → ¬ Detected α U) :
    LowMarginKernel α t := by
  intro U hU σ
  by_contra hne
  -- A nonzero block sum would be a detected set of forbidden cardinality.
  exact h U hU ⟨σ, hne⟩

/-- Partition proportionality transfers the low-margin kernel from `α` to `β`. -/
lemma lowMarginKernel_right_of_partitionProp_of_not_detected_card_lt
    {α β : Equiv.Perm (Fin m) → F} {d t : ℕ}
    (hd : t ≤ d) (hP : PartitionProp α β d)
    (h : ∀ U : Finset (Fin m), U.card < t → ¬ Detected α U) :
    LowMarginKernel β t := by
  have hα : LowMarginKernel α t := lowMarginKernel_of_not_detected_card_lt h
  intro U hU σ
  have hUd : U.card < d := lt_of_lt_of_le hU hd
  obtain ⟨lam, hlam⟩ := hP U hUd
  -- The local equation and the vanishing `α`-sum force the `β`-sum to vanish.
  rw [hlam σ, hα U hU σ, mul_zero]

/-- Below the first detected level, both members of a partition-proportional
pair lie in the same canonical `t`-cube span. -/
theorem mem_cubeSpan_pair_of_partitionProp_of_not_detected_card_lt
    {α β : Equiv.Perm (Fin m) → F} {d t : ℕ}
    (ht : 1 ≤ t) (hd : t ≤ d) (hP : PartitionProp α β d)
    (h : ∀ U : Finset (Fin m), U.card < t → ¬ Detected α U) :
    α ∈ cubeSpan F m t ∧ β ∈ cubeSpan F m t := by
  have hα : LowMarginKernel α t := lowMarginKernel_of_not_detected_card_lt h
  have hβ : LowMarginKernel β t :=
    lowMarginKernel_right_of_partitionProp_of_not_detected_card_lt hd hP h
  -- Apply the canonical filtration equality independently to the two vectors.
  exact ⟨lowMarginKernel_le_cubeSpan ht hα, lowMarginKernel_le_cubeSpan ht hβ⟩

/-- Every allowed block gives the oriented two-by-two minor identity. -/
lemma partSum_minor_eq_zero_of_partitionProp
    {α β : Equiv.Perm (Fin m) → F} {d : ℕ}
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d)
    (σ τ : Equiv.Perm (Fin m)) :
    partSum α U σ * partSum β U τ - partSum α U τ * partSum β U σ = 0 := by
  obtain ⟨lam, hlam⟩ := hP U hU
  -- Substitute both local scalar equations and cancel the common factor.
  rw [hlam σ, hlam τ]
  ring

end Zpd.PaperM2.RepresentationMarginals
