import Research.Zpd.PaperNullstellensatzM2PairedResidualComplement
import Research.Zpd.PaperNullstellensatzM2ComplementScalar

/-!
# Scalar synchronization for the paired residual complements

The two disjoint partners produced by `PairedResidualComplement` have a
complement-allowed scalar synchronization in every case except simultaneous
deficiency two.  If `C.card + 2 ≠ q`, the top-band bounds imply that `Cᶜ` is
an allowed partition.  The canonical disjoint-minimal complement theorem then
identifies the local scalars at `C` and `D`; the argument is symmetric in the
two partners.

Consequently, unequal partner scalars force
`C.card + 2 = D.card + 2 = q`, disjointness of `A` from both partners, and
`A = (C ∪ D)ᶜ`.  In that branch both individual partner complements have
cardinality exactly `q + 2`, so they lie precisely outside the hypothesis of
`PartitionProp α β (q + 2)`.  This is an exact case split, not a global scalar
equality or an exclusion of the remaining boundary configuration.

Source anchor: `papers/zpd-nullstellensatz-m2.tex`, item `thm:source`.
-/

/- Named arithmetic certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PairedResidualScalarDichotomy

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- Disjoint detected sets synchronize with a minimal detected set when the
latter's complement is allowed.  This is the specified-scalar form of
`ComplementScalar.exists_common_scalar_of_disjoint_minimalDetected`. -/
theorem lam_eq_of_disjoint_minimalDetected_of_compl_allowed
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {C D : Finset (Fin (2 * q))}
    {lamC lamD : F} (hCcard : C.card < q + 2) (hDcard : D.card < q + 2)
    (hCcompl : Cᶜ.card < q + 2) (hCmin : MinimalDetected α C)
    (hDdet : Detected α D) (hCD : Disjoint C D)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ) :
    lamC = lamD := by
  obtain ⟨lam, hCcommon, hDcommon⟩ :=
    Zpd.PaperM2.ComplementScalar.exists_common_scalar_of_disjoint_minimalDetected
      hP hCcard hDcard hCcompl hCmin hDdet hCD
  obtain ⟨σ, hσ⟩ := hCmin.1
  obtain ⟨τ, hτ⟩ := hDdet
  have hCeq : lamC = lam :=
    lam_eq_of_subset (Finset.Subset.refl C) hC hCcommon σ hσ
  have hDeq : lamD = lam :=
    lam_eq_of_subset (Finset.Subset.refl D) hD hDcommon τ hτ
  exact hCeq.trans hDeq.symm

/-- **Top-band scalar dichotomy.**  Two disjoint source-minimal top-band
partners either have equal original local scalars, or both have deficiency
two.  In the second alternative they and `A` form a tripartition, and each
partner's own complement has the exact disallowed cardinality `q + 2`. -/
theorem lam_eq_or_deficiencyTwo_tripartition_of_disjoint_topBand
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamC lamD : F} (hCmin : MinimalDetected α C)
    (hDmin : MinimalDetected α D) (hCD : Disjoint C D)
    (hCcard : C.card ≤ q) (hDcard : D.card ≤ q)
    (hCtop : q + 2 ≤ 4 + C.card) (hDtop : q + 2 ≤ 4 + D.card)
    (hCinter : q + 2 + (A ∩ C).card = 4 + C.card)
    (hDinter : q + 2 + (A ∩ D).card = 4 + D.card)
    (hWsub : (C ∪ D)ᶜ ⊆ A)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ) :
    lamC = lamD ∨
      (C.card + 2 = q ∧ D.card + 2 = q ∧
        Disjoint A C ∧ Disjoint A D ∧ A = (C ∪ D)ᶜ ∧
        Cᶜ.card = q + 2 ∧ Dᶜ.card = q + 2) := by
  by_cases hCdef : C.card + 2 = q
  · by_cases hDdef : D.card + 2 = q
    · have hACinter : (A ∩ C).card = 0 := by omega; done
      have hADinter : (A ∩ D).card = 0 := by omega; done
      have hACdisj : Disjoint A C :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hACinter)
      have hADdisj : Disjoint A D :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hADinter)
      have hAeq : A = (C ∪ D)ᶜ := by
        apply Finset.Subset.antisymm
        · intro x hxA
          apply Finset.mem_compl.mpr
          intro hxU
          rcases Finset.mem_union.mp hxU with hxC | hxD
          · exact (Finset.disjoint_left.mp hACdisj hxA) hxC
          · exact (Finset.disjoint_left.mp hADdisj hxA) hxD
        · exact hWsub
      have hCcompl : Cᶜ.card = q + 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega; done
      have hDcompl : Dᶜ.card = q + 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega; done
      exact Or.inr ⟨hCdef, hDdef, hACdisj, hADdisj, hAeq, hCcompl, hDcompl⟩
    · have hDallowed : D.card < q + 2 := by omega; done
      have hCallowed : C.card < q + 2 := by omega; done
      have hDcompl : Dᶜ.card < q + 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega; done
      have hDeq : lamD = lamC :=
        lam_eq_of_disjoint_minimalDetected_of_compl_allowed
          hP hDallowed hCallowed hDcompl hDmin hCmin.1 hCD.symm hD hC
      exact Or.inl hDeq.symm
  · have hCallowed : C.card < q + 2 := by omega; done
    have hDallowed : D.card < q + 2 := by omega; done
    have hCcompl : Cᶜ.card < q + 2 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega; done
    have hCeq : lamC = lamD :=
      lam_eq_of_disjoint_minimalDetected_of_compl_allowed
        hP hCallowed hDallowed hCcompl hCmin hDmin.1 hCD hC hD
    exact Or.inl hCeq

/-- Existential form attached directly to the P151 paired-residual normal
form.  All its geometric conclusions are retained, together with the new
scalar-versus-deficiency-two alternative. -/
theorem exists_disjoint_topBand_residual_pair_scalar_dichotomy_of_minimalDetected_four
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A : Finset (Fin (2 * q))}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (C D : Finset (Fin (2 * q))) (lamA lamC lamD : F),
      MinimalDetected (residual α β lamA) C ∧
      MinimalDetected (residual α β lamA) D ∧
      MinimalDetected α C ∧ MinimalDetected α D ∧ Disjoint C D ∧
      C.card ≤ q ∧ D.card ≤ q ∧
      q + 2 ≤ 4 + C.card ∧ q + 2 ≤ 4 + D.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (∀ σ, partSum β D σ = lamD * partSum α D σ) ∧
      lamC ≠ lamA ∧ lamD ≠ lamA ∧
      (C ∪ D)ᶜ ⊆ A ∧ A ∪ C ∪ D = Finset.univ ∧
      q + 2 + (A ∩ C).card = 4 + C.card ∧
      q + 2 + (A ∩ D).card = 4 + D.card ∧
      (lamC = lamD ∨
        (6 ≤ q ∧ C.card + 2 = q ∧ D.card + 2 = q ∧
          Disjoint A C ∧ Disjoint A D ∧ A = (C ∪ D)ᶜ ∧
          Cᶜ.card = q + 2 ∧ Dᶜ.card = q + 2)) := by
  obtain ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hCcard, hDcard, hCtop, hDtop, hA, hC, hD, hCne, hDne,
    hWsub, hcover, hCinter, hDinter⟩ :=
    Zpd.PaperM2.PairedResidualComplement.exists_disjoint_topBand_residual_pair_of_minimalDetected_four
      hP hAmin hAcard hnot
  have hdich := lam_eq_or_deficiencyTwo_tripartition_of_disjoint_topBand
    hP hCmin hDmin hCD hCcard hDcard hCtop hDtop hCinter hDinter hWsub hC hD
  have hdichSharp : lamC = lamD ∨
      (6 ≤ q ∧ C.card + 2 = q ∧ D.card + 2 = q ∧
        Disjoint A C ∧ Disjoint A D ∧ A = (C ∪ D)ᶜ ∧
        Cᶜ.card = q + 2 ∧ Dᶜ.card = q + 2) := by
    rcases hdich with heq | hdef
    · exact Or.inl heq
    · rcases hdef with ⟨hCdef, hDdef, hACdisj, hADdisj, hAeq,
        hCcompl, hDcompl⟩
      have hq : 6 ≤ q := by
        by_contra hqlarge
        have hqlt : q < 6 := Nat.lt_of_not_ge hqlarge
        have hAhalf : A.card ≤ q :=
          Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hAmin
        have hqfour : 4 ≤ q := by omega; done
        have hAallowed : A.card < q + 2 := by
          rw [hAcard]
          omega; done
        have hCallowed : C.card < q + 2 := by omega; done
        have hAcomplAllowed : Aᶜ.card < q + 2 := by
          rw [Finset.card_compl, Fintype.card_fin, hAcard]
          omega; done
        have hAeqC : lamA = lamC :=
          lam_eq_of_disjoint_minimalDetected_of_compl_allowed
            hP hAallowed hCallowed hAcomplAllowed hAmin hCmin.1 hACdisj hA hC
        exact hCne hAeqC.symm
      exact Or.inr ⟨hq, hCdef, hDdef, hACdisj, hADdisj, hAeq, hCcompl, hDcompl⟩
  exact ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hCcard, hDcard, hCtop, hDtop, hA, hC, hD, hCne, hDne,
    hWsub, hcover, hCinter, hDinter, hdichSharp⟩

end Zpd.PaperM2.PairedResidualScalarDichotomy
