import Research.Zpd.PaperNullstellensatzM2ResidualNearHalfPurification
import Research.Zpd.PaperNullstellensatzM2PairedResidualScalarDichotomy

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

/-!
# Scalar dichotomy for the two universal near-half residual partners

The two disjoint source-minimal partners in `ResidualNearHalfPurification`
have a common local scalar whenever either complement is allowed.  Thus, if
their scalars differ, both complements are disallowed.  Unlike the earlier
four-set/top-band dichotomy, this argument applies at an arbitrary
minimum-rank lower witness `A`.  It proves that both partners, and hence `A`,
have deficiency at least two, while retaining their near-half lower bounds.

In the equal-scalar alternative, the residual at the common partner scalar
vanishes on both partners.  This is coefficient information, not global
proportionality or residual nondegeneracy.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ResidualNearHalfPurification

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- If two disjoint source-detected sets have different local scalars and the
first is source-minimal, the first complement is disallowed.  At even length
this is exactly deficiency at least two for the first set. -/
theorem compl_card_ge_and_card_add_two_le_q_of_disjoint_lam_ne
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {C D : Finset (Fin (2 * q))}
    {lamC lamD : F} (hCcard : C.card ≤ q) (hDcard : D.card ≤ q)
    (hCmin : MinimalDetected α C) (hDdet : Detected α D)
    (hCD : Disjoint C D)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hne : lamC ≠ lamD) :
    q + 2 ≤ Cᶜ.card ∧ C.card + 2 ≤ q := by
  have hCallowed : C.card < q + 2 := by omega; done
  have hDallowed : D.card < q + 2 := by omega; done
  have hcompl : q + 2 ≤ Cᶜ.card := by
    by_contra hnot
    have hCcompl : Cᶜ.card < q + 2 := Nat.lt_of_not_ge hnot
    have heq : lamC = lamD :=
      Zpd.PaperM2.PairedResidualScalarDichotomy.lam_eq_of_disjoint_minimalDetected_of_compl_allowed
        hP hCallowed hDallowed hCcompl hCmin hDdet hCD hC hD
    exact hne heq
  have hcomplCard : Cᶜ.card = 2 * q - C.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hdef : C.card + 2 ≤ q := by omega; done
  exact ⟨hcompl, hdef⟩

/-- **Universal near-half scalar dichotomy.**  Equal partner scalars kill the
residual at their common scalar on both partners.  Unequal partner scalars
force `q ≥ 6`, put both partners in the near-half/deficiency-at-least-two
band, make both complements disallowed, and force the same deficiency bound
on the minimum-rank lower witness `A`. -/
theorem lam_eq_or_deficiencyTwo_le_of_disjoint_nearHalf
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    {A C D : Finset (Fin (2 * q))} {lamC lamD : F}
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D) (hCcard : C.card ≤ q) (hDcard : D.card ≤ q)
    (hACcard : A.card ≤ C.card)
    (hCnear : q + 2 ≤ 2 * C.card) (hDnear : q + 2 ≤ 2 * D.card)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ) :
    (lamC = lamD ∧
      (∀ σ, partSum (residual α β lamC) C σ = 0) ∧
      (∀ σ, partSum (residual α β lamC) D σ = 0)) ∨
    (lamC ≠ lamD ∧ 6 ≤ q ∧
      A.card + 2 ≤ q ∧ C.card + 2 ≤ q ∧ D.card + 2 ≤ q ∧
      q + 2 ≤ 2 * C.card ∧ q + 2 ≤ 2 * D.card ∧
      q + 2 ≤ Cᶜ.card ∧ q + 2 ≤ Dᶜ.card) := by
  by_cases heq : lamC = lamD
  · left
    refine ⟨heq, ?_, ?_⟩
    · intro σ
      calc
        partSum (residual α β lamC) C σ =
            partSum β C σ - lamC * partSum α C σ :=
          partSum_residual α β lamC C σ
        _ = 0 := by rw [hC σ]; ring
    · intro σ
      calc
        partSum (residual α β lamC) D σ =
            partSum β D σ - lamC * partSum α D σ :=
          partSum_residual α β lamC D σ
        _ = 0 := by rw [hD σ, ← heq]; ring
  · right
    obtain ⟨hCcompl, hCdef⟩ :=
      compl_card_ge_and_card_add_two_le_q_of_disjoint_lam_ne
        hP hCcard hDcard hCmin hDmin.1 hCD hC hD heq
    obtain ⟨hDcompl, hDdef⟩ :=
      compl_card_ge_and_card_add_two_le_q_of_disjoint_lam_ne
        hP hDcard hCcard hDmin hCmin.1 hCD.symm hD hC (Ne.symm heq)
    have hAdef : A.card + 2 ≤ q := by omega; done
    have hq : 6 ≤ q := by omega; done
    exact ⟨heq, hq, hAdef, hCdef, hDdef, hCnear, hDnear, hCcompl, hDcompl⟩

/-- **Zero-total existential form.**  Every non-proportional zero-total
partition pair supplies the complete P155 purified package and, in addition,
the new common-scalar/deficiency alternative.  All global hypotheses and all
P155 conclusions are retained. -/
theorem exists_disjoint_nearHalf_residual_zeroTotal_scalarDichotomy_of_not_exists_smul
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (A C D : Finset (Fin (2 * q))) (lamA lamC lamD : F),
      MinimalDetected α A ∧ A.card < q ∧
      (∀ T : Finset (Fin (2 * q)), MinimalDetected α T →
        T.card < q → A.card ≤ T.card) ∧
      MinimalDetected (residual α β lamA) C ∧
      MinimalDetected (residual α β lamA) D ∧
      MinimalDetected α C ∧ MinimalDetected α D ∧ Disjoint C D ∧
      A.card ≤ C.card ∧ A.card ≤ D.card ∧ C.card ≤ q ∧ D.card ≤ q ∧
      q + 2 ≤ 2 * C.card ∧ q + 2 ≤ 2 * D.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (∀ σ, partSum β D σ = lamD * partSum α D σ) ∧
      lamC ≠ lamA ∧ lamD ≠ lamA ∧
      lamC - lamA ≠ 0 ∧ lamD - lamA ≠ 0 ∧
      (∀ σ, partSum (residual α β lamA) C σ =
        (lamC - lamA) * partSum α C σ) ∧
      (∀ σ, partSum (residual α β lamA) D σ =
        (lamD - lamA) * partSum α D σ) ∧
      q + 2 ≤ (A ∪ C).card ∧ q + 2 ≤ (A ∪ D).card ∧
      q + 2 + (A ∩ C).card ≤ A.card + C.card ∧
      q + 2 + (A ∩ D).card ≤ A.card + D.card ∧
      (C ∪ D).card = C.card + D.card ∧ q + 2 ≤ (C ∪ D).card ∧
      (∑ σ, residual α β lamA σ) = 0 ∧
      ((lamC = lamD ∧
        (∀ σ, partSum (residual α β lamC) C σ = 0) ∧
        (∀ σ, partSum (residual α β lamC) D σ = 0)) ∨
      (lamC ≠ lamD ∧ 6 ≤ q ∧
        A.card + 2 ≤ q ∧ C.card + 2 ≤ q ∧ D.card + 2 ≤ q ∧
        q + 2 ≤ 2 * C.card ∧ q + 2 ≤ 2 * D.card ∧
        q + 2 ≤ Cᶜ.card ∧ q + 2 ≤ Dᶜ.card)) := by
  obtain ⟨A, C, D, lamA, lamC, lamD, hAmin, hAcard, hAleast,
    hCminRes, hDminRes, hCmin, hDmin, hCD, hACcard, hADcard,
    hChalf, hDhalf, hCnear, hDnear, hA, hC, hD, hCne, hDne,
    hCscalarGap, hDscalarGap, hCformula, hDformula,
    hCgap, hDgap, hCinter, hDinter, hCDcard, hCDgap, hsumRes⟩ :=
    exists_disjoint_nearHalf_residual_zeroTotal_of_not_exists_smul
      hq hP hsumα hsumβ hnot
  have hdich := lam_eq_or_deficiencyTwo_le_of_disjoint_nearHalf
    hP hCmin hDmin hCD hChalf hDhalf hACcard hCnear hDnear hC hD
  exact ⟨A, C, D, lamA, lamC, lamD, hAmin, hAcard, hAleast,
    hCminRes, hDminRes, hCmin, hDmin, hCD, hACcard, hADcard,
    hChalf, hDhalf, hCnear, hDnear, hA, hC, hD, hCne, hDne,
    hCscalarGap, hDscalarGap, hCformula, hDformula,
    hCgap, hDgap, hCinter, hDinter,
    hCDcard, hCDgap, hsumRes, hdich⟩

end Zpd.PaperM2.ResidualNearHalfPurification
