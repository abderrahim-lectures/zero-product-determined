import Research.Zpd.PaperNullstellensatzM2HubMiddle

/-!
# Integration of the detected-hub reduction

`DetectedHubSourceProperty` is a strictly local sufficient input for the
canonical residual predicate: every nonzero zero-total vector must either be at
the degenerate middle level zero or have a positive detected hub small enough
for `middleConnected_of_detected_subset`.  The zero vector is handled separately
because it has no detected vertices.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {m d : ℕ}

/-- A small-positive-detected-hub input for the zero-total source reduction.
The cardinality bound is exactly the hypothesis of
`middleConnected_of_detected_subset` at `q = m / 2` and `u = min (d-1) m`. -/
def DetectedHubSourceProperty (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ (_hd : 2 ≤ d) (_hm : 1 ≤ m) (_hsource : m < 2 * d - 3)
    (f : Zpd.PaperM2.Pm F m), (∑ σ : Equiv.Perm (Fin m), f σ) = 0 → f ≠ 0 →
    m / 2 = 0 ∨ ∃ H : Finset (Fin m), Detected f H ∧ 0 < H.card ∧
      H.card ≤ m / 2 ∧ m / 2 + H.card ≤ min (d - 1) m

/-- The detected-hub property implies the canonical
`SourceZeroTotalMiddleConnected` predicate.  At middle level zero all middle
sets are empty; for nonzero `f` the supplied hub applies directly. -/
theorem sourceZeroTotalMiddleConnected_of_detectedHub
    (h : DetectedHubSourceProperty F d m) :
    SourceZeroTotalMiddleConnected F d m := by
  intro hd hm hsource f hf
  by_cases hf0 : f = 0
  · subst f
    intro T V _hTcard _hVcard hTdet _hVdet
    obtain ⟨ρ, hρ⟩ := hTdet
    rw [partSum_zero] at hρ
    exact (hρ rfl).elim
  · rcases h hd hm hsource f hf hf0 with hq | ⟨H, hHdet, hHpos, hHcard, hqu⟩
    · intro T V hT hV _hTdet _hVdet
      have hTzero : T = ∅ := Finset.card_eq_zero.mp (hT.trans hq)
      have hVzero : V = ∅ := Finset.card_eq_zero.mp (hV.trans hq)
      subst T
      subst V
      exact Relation.ReflTransGen.refl
    · exact middleConnected_of_detected_subset H hHdet hHcard hHpos hqu

end Zpd.PaperM2.Integration
