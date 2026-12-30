import Research.Zpd.PaperNullstellensatzM2DeficiencyTwoSecondRefinement

/-!
# A third refinement of the deficiency-two critical pair

P155's unequal-scalar exceptional branch produces a new deficiency-two
tripartition `(A, E, G)`, with `E` and `G` minimal for the residual at
`lamA`.  If the two new partner scalars agree, the canonical equal-scalar
large-witness theorem applies once more.  The resulting set `H` is distinct
from all three old sets `A,E,G`.  If its scalar differs from `lamA`, it is
also minimal for the original `lamA`-residual and satisfies the sharp rank
gap with `A`; otherwise its scalar equality with `lamA` is explicit.

The same-residual complement construction itself does not generate new
critical supports indefinitely.  If `A = (E ∪ G)ᶜ`, then any critical
complement partner `H` of `G` which is disjoint from `A` and has the same
rank as `E` is literally equal to `E`.  This is an exact period-two
obstruction to iterating P155's second refinement without new scalar input.

These are local normal-form results.  They do not handle unequal new partner
scalars, prove near-balance or residual nondegeneracy, or prove the source
theorem.  Source anchors: `papers/zpd-nullstellensatz-m2.tex`, items
`thm:source` and `rem:direction`.
-/

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DeficiencyTwoThirdRefinement

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- **A third large witness when the two new partner scalars agree.**
Starting with P155's replacement deficiency-two tripartition, the
equal-scalar refinement gives `H ⊆ E ∪ G` with the two sharp intersection
bounds.  The new set differs from `A`, `E`, and `G`.  In the unequal-scalar
alternative relative to `A`, it is minimal for the original residual at
`lamA` and its rank is within two of the critical rank. -/
theorem exists_third_large_residual_witness_of_second_critical_pair
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A E G : Finset (Fin (2 * q))}
    {lamA lamE lamG : F} (hq : 6 ≤ q)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hEmin : MinimalDetected α E) (hGmin : MinimalDetected α G)
    (hEG : Disjoint E G)
    (hEdef : E.card + 2 = q) (hGdef : G.card + 2 = q)
    (hAeq : A = (E ∪ G)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hG : ∀ σ, partSum β G σ = lamG * partSum α G σ)
    (hEne : lamE ≠ lamA) (heq : lamE = lamG) :
    8 ≤ q ∧
      ∃ (H : Finset (Fin (2 * q))) (lamH : F),
        H ⊆ E ∪ G ∧
        MinimalDetected (residual α β lamE) H ∧
        MinimalDetected α H ∧
        (∀ σ, partSum β H σ = lamH * partSum α H σ) ∧
        lamH ≠ lamE ∧ H ≠ A ∧ H ≠ E ∧ H ≠ G ∧
        8 ≤ H.card ∧ H.card ≤ q ∧
        4 + (H ∩ E).card ≤ H.card ∧
        4 + (H ∩ G).card ≤ H.card ∧
        Disjoint A H ∧
        (lamH = lamA ∨
          (MinimalDetected (residual α β lamA) H ∧ q ≤ H.card + 2)) := by
  obtain ⟨hq8, H, lamH, hHsub, hHminResE, hHmin, hH, hHneE, hHNE, hHNG,
    hHlarge, hHle, hHEgap, hHGgap⟩ :=
    Zpd.PaperM2.PairedResidualDeficiencyRefinement.exists_large_residual_witness_of_deficiencyTwo_tripartition_of_lam_eq
      hP hq hAmin hAcard hEmin hGmin hEG hEdef hGdef hAeq hA hE hG hEne heq
  have hHNA : H ≠ A := by
    intro hHA
    rw [hHA, hAcard] at hHlarge
    omega; done
  have hAH : Disjoint A H := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxH
    have hxnot : x ∉ E ∪ G := by
      rw [hAeq] at hxA
      exact Finset.mem_compl.mp hxA
    exact hxnot (hHsub hxH)
  have hHallowed : H.card < q + 2 := by omega; done
  refine ⟨hq8, H, lamH, hHsub, hHminResE, hHmin, hH, hHneE, hHNA, hHNE,
    hHNG, hHlarge, hHle, hHEgap, hHGgap, hAH, ?_⟩
  by_cases hHAscalar : lamH = lamA
  · exact Or.inl hHAscalar
  · apply Or.inr
    have hHminResA : MinimalDetected (residual α β lamA) H :=
      Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
        hP hHmin hHallowed hH hHAscalar
    have hgap := card_add_ge_of_scalars_ne
      hP hAmin.1 hHmin.1 hA hH (Ne.symm hHAscalar)
    rw [hAcard] at hgap
    have hrank : q ≤ H.card + 2 := by omega; done
    exact ⟨hHminResA, hrank⟩

/-- **Period-two obstruction for a third same-residual complement.**
In the critical alternative, the next complement partner of `G` is forced to
be the preceding set `E`.  Only the displayed geometry is needed: `H` lies
in `Aᶜ = E ∪ G`, disjointness from `G` puts it inside `E`, and equality of
the critical ranks gives equality of the sets. -/
theorem third_critical_complement_partner_eq_first
    {q : ℕ} {A E G H : Finset (Fin (2 * q))}
    (hAeq : A = (E ∪ G)ᶜ)
    (hEcard : E.card + 2 = q) (hHcard : H.card + 2 = q)
    (hGH : Disjoint G H) (hAH : Disjoint A H) :
    H = E := by
  have hHsubA : H ⊆ Aᶜ := by
    intro x hxH
    apply Finset.mem_compl.mpr
    intro hxA
    exact (Finset.disjoint_left.mp hAH hxA) hxH
  have hHsub : H ⊆ E ∪ G := by
    intro x hxH
    have hx := hHsubA hxH
    rw [hAeq, compl_compl] at hx
    exact hx
  have hHE : H ⊆ E := by
    intro x hxH
    rcases Finset.mem_union.mp (hHsub hxH) with hxE | hxG
    · exact hxE
    · exact (Finset.disjoint_left.mp hGH hxG hxH).elim
  have hcard : E.card ≤ H.card := by omega; done
  exact Finset.eq_of_subset_of_card_le hHE hcard

end Zpd.PaperM2.DeficiencyTwoThirdRefinement
