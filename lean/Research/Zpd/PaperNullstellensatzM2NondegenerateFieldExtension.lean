import Research.Zpd.PaperNullstellensatzM2NondegenerateConnectivity

/-!
# Descent of nondegenerate partition properties through field extensions

For vectors defined over the base field, scalar extension preserves and
reflects both the staircase partition relation and nondegeneracy.  Every
nonzero local partition scalar remains nonzero under the injective algebra
map; conversely, a detected block supplies a base-field ratio for the descent.
Consequently the pure and zero-total *nondegenerate* partition properties
descend directly from any
field extension.  Specializing to an algebraic closure proves both properties
over an arbitrary field from their infinite-field versions, without a finite
field cardinality bound or a generic shift over the base field.

These are exact reductions.  They do not prove either nondegenerate property,
the unrestricted `PartitionLemma`, or the source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateFieldExtension

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GenericNondegenerate
open Zpd.PaperM2.FieldExtension
open Zpd.PaperM2.DirectAlgebra

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- Staircase partition proportionality for base-field vectors is reflected
by scalar extension.  On a detected block, the scalar over the extension is
the image of the base-field ratio at any nonzero source block sum.  On an
undetected block both sides vanish, so scalar zero suffices. -/
theorem partitionProp_of_scalarExtend
    (h : PartitionProp (scalarExtend K α) (scalarExtend K β) d) :
    PartitionProp α β d := by
  intro U hU
  by_cases hdet : Detected α U
  · obtain ⟨σ, hσ⟩ := hdet
    obtain ⟨lam, hlam⟩ := h U hU
    have hσmap : algebraMap F K (partSum α U σ) ≠ 0 := by
      intro hzero
      apply hσ
      apply algebraMap_injective (F := F) (K := K)
      rw [map_zero]
      exact hzero
    have hstart := hlam σ
    rw [partSum_scalarExtend, partSum_scalarExtend] at hstart
    have hlam_eq : lam = algebraMap F K
        (partSum β U σ / partSum α U σ) := by
      rw [map_div₀]
      exact (eq_div_iff hσmap).mpr hstart.symm
    refine ⟨partSum β U σ / partSum α U σ, ?_⟩
    intro τ
    apply algebraMap_injective (F := F) (K := K)
    rw [map_mul, ← hlam_eq]
    have hτ := hlam τ
    rw [partSum_scalarExtend, partSum_scalarExtend] at hτ
    exact hτ
  · obtain ⟨lam, hlam⟩ := h U hU
    refine ⟨0, ?_⟩
    intro σ
    have hαzero : partSum α U σ = 0 := by
      by_contra hne
      exact hdet ⟨σ, hne⟩
    have hβzero : partSum β U σ = 0 := by
      apply algebraMap_injective (F := F) (K := K)
      have hσ := hlam σ
      rw [partSum_scalarExtend, partSum_scalarExtend, hαzero,
        map_zero, mul_zero] at hσ
      rw [map_zero]
      exact hσ
    rw [hβzero, hαzero, mul_zero]

/-- For vectors defined over the base field, scalar extension preserves and
reflects the staircase partition relation. -/
theorem partitionProp_scalarExtend_iff :
    PartitionProp (scalarExtend K α) (scalarExtend K β) d ↔
      PartitionProp α β d := by
  constructor
  · exact partitionProp_of_scalarExtend
  · exact partitionProp_scalarExtend

/-- Nondegeneracy is preserved by scalar extension.  On each detected source
block, transport the original nonzero local scalar and the original block
identity through the algebra map. -/
theorem nondegeneratePartitionPair_scalarExtend
    (h : NondegeneratePartitionPair α β d) :
    NondegeneratePartitionPair (scalarExtend K α) (scalarExtend K β) d := by
  refine ⟨partitionProp_scalarExtend h.1, ?_⟩
  intro U hU hdet
  have hdetα : Detected α U :=
    (detected_scalarExtend_iff (K := K) α U).mp hdet
  obtain ⟨lam, hlamne, hlam⟩ := h.2 U hU hdetα
  refine ⟨algebraMap F K lam, ?_, ?_⟩
  · intro hzero
    apply hlamne
    apply algebraMap_injective (F := F) (K := K)
    rw [map_zero]
    exact hzero
  · intro σ
    rw [partSum_scalarExtend, partSum_scalarExtend, hlam σ, map_mul]

/-- Nondegeneracy of base-field vectors is also reflected by scalar extension.
The partition relation descends by the preceding theorem.  Detection of the
extended target then forces every descended local scalar at a detected source
block to be nonzero. -/
theorem nondegeneratePartitionPair_of_scalarExtend
    (h : NondegeneratePartitionPair
      (scalarExtend K α) (scalarExtend K β) d) :
    NondegeneratePartitionPair α β d := by
  have hP : PartitionProp α β d := partitionProp_of_scalarExtend h.1
  refine ⟨hP, ?_⟩
  intro U hU hdetα
  obtain ⟨lam, hlam⟩ := hP U hU
  have hdetαExt : Detected (scalarExtend K α) U :=
    (detected_scalarExtend_iff (K := K) α U).mpr hdetα
  have hdetβExt : Detected (scalarExtend K β) U :=
    (detected_iff_of_nondegeneratePartitionPair h hU).mpr hdetαExt
  have hdetβ : Detected β U :=
    (detected_scalarExtend_iff (K := K) β U).mp hdetβExt
  refine ⟨lam, ?_, hlam⟩
  intro hlamzero
  obtain ⟨σ, hσ⟩ := hdetβ
  have hzero := hlam σ
  rw [hlamzero, zero_mul] at hzero
  exact hσ hzero

/-- For vectors defined over the base field, scalar extension preserves and
reflects nondegeneracy, not merely the underlying partition relation. -/
theorem nondegeneratePartitionPair_scalarExtend_iff :
    NondegeneratePartitionPair (scalarExtend K α) (scalarExtend K β) d ↔
      NondegeneratePartitionPair α β d := by
  constructor
  · exact nondegeneratePartitionPair_of_scalarExtend
  · exact nondegeneratePartitionPair_scalarExtend

/-- The nondegenerate pure partition property descends through every field
extension.  Global proportionality over the extension descends by evaluating
at one nonzero source coefficient (or by the zero-source case). -/
theorem nondegeneratePartitionLemma_of_fieldExtension
    (h : NondegeneratePartitionLemma K d m) :
    NondegeneratePartitionLemma F d m := by
  intro α β hpair
  have hpairExt : NondegeneratePartitionPair
      (scalarExtend K α) (scalarExtend K β) d :=
    nondegeneratePartitionPair_scalarExtend hpair
  exact exists_smul_of_scalarExtend (h _ _ hpairExt)

/-- The nondegenerate zero-total partition property descends through every
field extension.  Scalar extension preserves both vanishing coefficient
totals as well as nondegeneracy. -/
theorem nondegenerateZeroTotalPartitionProperty_of_fieldExtension
    (h : NondegenerateZeroTotalPartitionProperty K d m) :
    NondegenerateZeroTotalPartitionProperty F d m := by
  intro α β hpair hαtotal hβtotal
  have hpairExt : NondegeneratePartitionPair
      (scalarExtend K α) (scalarExtend K β) d :=
    nondegeneratePartitionPair_scalarExtend hpair
  have hαtotalExt :
      (∑ σ : Equiv.Perm (Fin m), scalarExtend K α σ) = 0 :=
    sum_scalarExtend_eq_zero α hαtotal
  have hβtotalExt :
      (∑ σ : Equiv.Perm (Fin m), scalarExtend K β σ) = 0 :=
    sum_scalarExtend_eq_zero β hβtotal
  exact exists_smul_of_scalarExtend
    (h _ _ hpairExt hαtotalExt hβtotalExt)

/-- Infinite-field nondegenerate pure partition properties prove the same
property over an arbitrary field, by descent from its algebraic closure. -/
theorem nondegeneratePartitionLemma_of_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegeneratePartitionLemma L d m) :
    NondegeneratePartitionLemma F d m := by
  exact nondegeneratePartitionLemma_of_fieldExtension
    (K := AlgebraicClosure F) (h (AlgebraicClosure F))

/-- Infinite-field nondegenerate zero-total partition properties prove the
same property over an arbitrary field, again using the algebraic closure. -/
theorem nondegenerateZeroTotalPartitionProperty_of_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      NondegenerateZeroTotalPartitionProperty L d m) :
    NondegenerateZeroTotalPartitionProperty F d m := by
  exact nondegenerateZeroTotalPartitionProperty_of_fieldExtension
    (K := AlgebraicClosure F) (h (AlgebraicClosure F))

end Zpd.PaperM2.NondegenerateFieldExtension
