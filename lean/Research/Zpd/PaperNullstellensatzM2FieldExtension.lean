import Research.Zpd.PaperNullstellensatzM2Suspension

/-!
# Scalar extension of staircase detection

Staircase block sums commute with every field extension.  Injectivity of the
algebra map therefore shows that scalar extension creates no new detected sets
and destroys none.  The zero-total middle-connectivity predicate, and hence the
entire source problem, can consequently be proved after passing to an infinite
field.  This file proves only that reduction; it does not prove connectivity.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FieldExtension

open Zpd.PaperM2.PartitionKernel

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
variable {m d q u : ℕ}

/-- Extend every coefficient of a permutation vector along `algebraMap F K`. -/
noncomputable def scalarExtend (K : Type u) [Field K] [Algebra F K]
    (α : Equiv.Perm (Fin m) → F) : Equiv.Perm (Fin m) → K :=
  fun σ => algebraMap F K (α σ)

/-- Scalar extension commutes with every staircase block sum. -/
lemma partSum_scalarExtend (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (scalarExtend K α) U σ = algebraMap F K (partSum α U σ) := by
  unfold partSum scalarExtend
  exact (map_sum (algebraMap F K) (fun τ => α τ)
    (Finset.univ.filter (fun τ => SameBlock U σ τ))).symm

/-- The algebra map between fields is injective. -/
lemma algebraMap_injective : Function.Injective (algebraMap F K) :=
  FaithfulSMul.algebraMap_injective F K

/-- Scalar extension preserves and reflects detection of every label set. -/
lemma detected_scalarExtend_iff (α : Equiv.Perm (Fin m) → F)
    (U : Finset (Fin m)) :
    Detected (scalarExtend K α) U ↔ Detected α U := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    intro hzero
    apply hσ
    rw [partSum_scalarExtend, hzero, map_zero]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [partSum_scalarExtend]
    intro hmap
    apply hσ
    apply algebraMap_injective (F := F) (K := K)
    exact hmap.trans (map_zero (algebraMap F K)).symm

/-- Scalar extension preserves and reflects each middle-level edge. -/
lemma middleStep_scalarExtend_iff (α : Equiv.Perm (Fin m) → F)
    (T V : Finset (Fin m)) :
    MiddleStep (scalarExtend K α) q u T V ↔ MiddleStep α q u T V := by
  constructor
  · rintro ⟨hTcard, hVcard, hTdet, hVdet, hunion⟩
    exact ⟨hTcard, hVcard, (detected_scalarExtend_iff α T).mp hTdet,
      (detected_scalarExtend_iff α V).mp hVdet, hunion⟩
  · rintro ⟨hTcard, hVcard, hTdet, hVdet, hunion⟩
    exact ⟨hTcard, hVcard, (detected_scalarExtend_iff α T).mpr hTdet,
      (detected_scalarExtend_iff α V).mpr hVdet, hunion⟩

/-- Scalar extension preserves and reflects the whole detected middle graph. -/
lemma middleConnected_scalarExtend_iff (α : Equiv.Perm (Fin m) → F) :
    MiddleConnected (scalarExtend K α) q u ↔ MiddleConnected α q u := by
  have hstep : MiddleStep (scalarExtend K α) q u = MiddleStep α q u := by
    funext T V
    exact propext (middleStep_scalarExtend_iff α T V)
  unfold MiddleConnected
  rw [hstep]
  constructor
  · intro h T V hTcard hVcard hTdet hVdet
    exact h T V hTcard hVcard ((detected_scalarExtend_iff (K := K) α T).mpr hTdet)
      ((detected_scalarExtend_iff (K := K) α V).mpr hVdet)
  · intro h T V hTcard hVcard hTdet hVdet
    exact h T V hTcard hVcard ((detected_scalarExtend_iff (K := K) α T).mp hTdet)
      ((detected_scalarExtend_iff (K := K) α V).mp hVdet)

/-- Scalar extension commutes with the total coefficient sum. -/
lemma sum_scalarExtend (α : Equiv.Perm (Fin m) → F) :
    (∑ σ : Equiv.Perm (Fin m), scalarExtend K α σ) =
      algebraMap F K (∑ σ : Equiv.Perm (Fin m), α σ) := by
  unfold scalarExtend
  exact (map_sum (algebraMap F K) α Finset.univ).symm

/-- A zero-total vector remains zero-total after scalar extension. -/
lemma sum_scalarExtend_eq_zero (α : Equiv.Perm (Fin m) → F)
    (hzero : (∑ σ : Equiv.Perm (Fin m), α σ) = 0) :
    (∑ σ : Equiv.Perm (Fin m), scalarExtend K α σ) = 0 := by
  rw [sum_scalarExtend, hzero, map_zero]

/-- It suffices to prove zero-total middle connectivity after any field
extension.  The hypotheses on `d` and `m` are transported unchanged. -/
theorem sourceZeroTotalMiddleConnected_of_fieldExtension
    (h : Zpd.PaperM2.Integration.SourceZeroTotalMiddleConnected K d m) :
    Zpd.PaperM2.Integration.SourceZeroTotalMiddleConnected F d m := by
  intro hd hm hsource α hzero
  have hconn := h hd hm hsource (scalarExtend K α) (sum_scalarExtend_eq_zero α hzero)
  exact (middleConnected_scalarExtend_iff α).mp hconn

/-- In particular, the even-boundary predicate descends from any field
extension. -/
theorem evenBoundaryMiddleConnected_of_fieldExtension
    (h : Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected K d) :
    Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F d := by
  exact sourceZeroTotalMiddleConnected_of_fieldExtension h

/-- The even-boundary predicate over every field follows from its instances
over infinite fields, using the algebraic closure as the extension. -/
theorem evenBoundaryMiddleConnected_of_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L],
      Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected L d) :
    Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F d := by
  exact evenBoundaryMiddleConnected_of_fieldExtension (h (AlgebraicClosure F))

/-- The full source theorem for every field and every source-range pair
follows from the even-boundary connectivity predicate over infinite fields
alone. -/
theorem paper_thm_source_of_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L] (d : ℕ), 2 ≤ d →
      Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected L d) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  apply Zpd.PaperM2.Suspension.paper_thm_source_of_evenBoundaryMiddle
  intro L _ d hd
  exact evenBoundaryMiddleConnected_of_infiniteFields
    (fun M _ _ => h M d hd)

end Zpd.PaperM2.FieldExtension
