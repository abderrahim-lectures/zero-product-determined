import Research.Zpd.PaperNullstellensatzM2NondegenerateConnectivity

/-!
# Elementary characterizations of nondegenerate partition pairs

A two-way staircase partition relation is already nondegenerate.  Indeed, if
the forward scalar vanished on a source-detected block, the reverse relation
would force the source block sums to vanish as well.  Conversely, the canonical
symmetry theorem for nondegenerate pairs supplies the reverse relation.

We also characterize nondegeneracy by equality of source and target detection
on allowed blocks.  These are exact API characterizations: they do not prove
existence of a two-way or nondegenerate pair, and they do not solve either
remaining nondegenerate partition property.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateCriterion

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- Two-way staircase proportionality implies nondegeneracy.  On a detected
block, a zero forward scalar would make the target block sums zero, and the
reverse proportionality would then make every source block sum zero. -/
theorem nondegeneratePartitionPair_of_twoWay
    (hforward : PartitionProp α β d) (hreverse : PartitionProp β α d) :
    NondegeneratePartitionPair α β d := by
  refine ⟨hforward, ?_⟩
  intro U hU hdet
  obtain ⟨lam, hlam⟩ := hforward U hU
  refine ⟨lam, ?_, hlam⟩
  intro hlamzero
  obtain ⟨σ, hσ⟩ := hdet
  obtain ⟨mu, hmu⟩ := hreverse U hU
  have hzero := hmu σ
  rw [hlam σ, hlamzero, zero_mul, mul_zero] at hzero
  exact hσ hzero

/-- Nondegeneracy gives the two-way staircase relation by the canonical
inverse-scalar symmetry theorem. -/
theorem twoWay_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) :
    PartitionProp α β d ∧ PartitionProp β α d := by
  exact ⟨h.1, (nondegeneratePartitionPair_symm h).1⟩

/-- Nondegeneracy is exactly two-way staircase proportionality, with no
additional detection or source-range premise. -/
theorem nondegeneratePartitionPair_iff_twoWay :
    NondegeneratePartitionPair α β d ↔
      PartitionProp α β d ∧ PartitionProp β α d := by
  constructor
  · exact twoWay_of_nondegeneratePartitionPair
  · rintro ⟨hforward, hreverse⟩
    exact nondegeneratePartitionPair_of_twoWay hforward hreverse

/-- Equality of source and target detection on allowed blocks upgrades a
forward partition relation to nondegeneracy. -/
theorem nondegeneratePartitionPair_of_partitionProp_of_detected_iff
    (hP : PartitionProp α β d)
    (hdetected : ∀ U : Finset (Fin m), U.card < d →
      (Detected β U ↔ Detected α U)) :
    NondegeneratePartitionPair α β d := by
  refine ⟨hP, ?_⟩
  intro U hU hdetα
  obtain ⟨lam, hlam⟩ := hP U hU
  refine ⟨lam, ?_, hlam⟩
  intro hlamzero
  have hdetβ : Detected β U := (hdetected U hU).mpr hdetα
  obtain ⟨σ, hσ⟩ := hdetβ
  have hzero := hlam σ
  rw [hlamzero, zero_mul] at hzero
  exact hσ hzero

/-- Nondegeneracy is also exactly a forward partition relation together with
the same detected sets on both sides at every allowed cardinality. -/
theorem nondegeneratePartitionPair_iff_partitionProp_and_detected_iff :
    NondegeneratePartitionPair α β d ↔
      PartitionProp α β d ∧
        ∀ U : Finset (Fin m), U.card < d →
          (Detected β U ↔ Detected α U) := by
  constructor
  · intro h
    exact ⟨h.1, fun U hU => detected_iff_of_nondegeneratePartitionPair h hU⟩
  · rintro ⟨hP, hdetected⟩
    exact nondegeneratePartitionPair_of_partitionProp_of_detected_iff
      hP hdetected

end Zpd.PaperM2.NondegenerateCriterion
