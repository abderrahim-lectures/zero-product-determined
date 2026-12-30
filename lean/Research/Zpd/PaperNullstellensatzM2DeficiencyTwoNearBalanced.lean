import Research.Zpd.PaperNullstellensatzM2PairedResidualDeficiencyRefinement
import Research.Zpd.PaperNullstellensatzM2NearBalancedZeroTotalDescent

/-!
# P154: near-balanced descent in the equal-scalar deficiency-two branch

P153 constructs a source/residual-minimal witness `E` when the two
deficiency-two partners have the same scalar.  This module adds the scalar gap
between `E` and the original four-set `A`.  Since `E ⊆ C ∪ D` and
`A = (C ∪ D)ᶜ`, the sets `A` and `E` are disjoint.  Consequently, if their
scalars differ, the canonical scalar-gap inequality gives
`q + 2 ≤ 4 + E.card`, or equivalently `q ≤ E.card + 2`.

Outside the near-balanced range this leaves exactly two exceptional shapes:
`lamE = lamA` and `E.card + 2 ≤ q`, or `lamE ≠ lamA` and
`E.card + 2 = q`.  In particular, P153's bounds `8 ≤ E.card ≤ q` rule out both
exceptional shapes for `q < 10`.  Thus equal-scalar deficiency two at `q = 8,9`
has a near-balanced source-minimal witness and admits the canonical strict
residual-support descent.  The already excluded `q = 6,7` cases need no new
argument.  Unequal partner scalars and equal scalars at `q ≥ 10` remain open.

No large-proper-support property, reverse residual partition relation,
residual nondegeneracy, or global proportionality is assumed or proved here.
Source anchors: `papers/zpd-nullstellensatz-m2.tex`, items `thm:source` and
`rem:direction`.
-/

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DeficiencyTwoNearBalanced

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.NearBalancedZeroTotalDescent

universe u

variable {F : Type u} [Field F]

/-- **Scalar/rank refinement of P153's large residual witness.**
The new facts are `Disjoint A E` and the alternative
`lamE = lamA ∨ q ≤ E.card + 2`.  If `E` is not near-balanced, these sharpen to
the two displayed exceptional configurations.  Every geometric and coefficient
premise of the P153 theorem remains explicit. -/
theorem exists_large_residual_witness_nearBalanced_or_exceptional_of_lam_eq
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamA lamC lamD : F} (hq : 6 ≤ q)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) (heq : lamC = lamD) :
    8 ≤ q ∧
      ∃ (E : Finset (Fin (2 * q))) (lamE : F),
        E ⊆ C ∪ D ∧
        MinimalDetected (residual α β lamC) E ∧
        MinimalDetected α E ∧ Disjoint A E ∧
        (∀ σ, partSum β E σ = lamE * partSum α E σ) ∧
        lamE ≠ lamC ∧ E ≠ C ∧ E ≠ D ∧
        8 ≤ E.card ∧ E.card ≤ q ∧
        (lamE = lamA ∨ q ≤ E.card + 2) ∧
        (q - 1 ≤ E.card ∨
          (lamE = lamA ∧ E.card + 2 ≤ q) ∨
          (lamE ≠ lamA ∧ E.card + 2 = q)) := by
  obtain ⟨hq8, E, lamE, hEsub, hEminRes, hEmin, hE, hEne, hEC, hED,
    hElarge, hEle, hECgap, hEDgap⟩ :=
    Zpd.PaperM2.PairedResidualDeficiencyRefinement.exists_large_residual_witness_of_deficiencyTwo_tripartition_of_lam_eq
      hP hq hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  -- The witness lies in the complement of the original four-set.
  have hAEdisj : Disjoint A E := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxE
    rw [hAeq] at hxA
    exact (Finset.mem_compl.mp hxA) (hEsub hxE)
  -- A different scalar on `E` forces the sharp rank gap with the four-set `A`.
  have hrank : lamE = lamA ∨ q ≤ E.card + 2 := by
    by_cases hEA : lamE = lamA
    · exact Or.inl hEA
    · apply Or.inr
      have hne : lamA ≠ lamE := Ne.symm hEA
      have hgap := card_add_ge_of_scalars_ne
        hP hAmin.1 hEmin.1 hA hE hne
      rw [hAcard] at hgap
      omega; done
  refine ⟨hq8, E, lamE, hEsub, hEminRes, hEmin, hAEdisj, hE, hEne,
    hEC, hED, hElarge, hEle, hrank, ?_⟩
  by_cases hnear : q - 1 ≤ E.card
  · exact Or.inl hnear
  · have hsmall : E.card + 2 ≤ q := by omega; done
    by_cases hEA : lamE = lamA
    · exact Or.inr (Or.inl ⟨hEA, hsmall⟩)
    · have hlarge : q ≤ E.card + 2 := hrank.resolve_left hEA
      have heqcard : E.card + 2 = q := by omega; done
      exact Or.inr (Or.inr ⟨hEA, heqcard⟩)

/-- **Near-balanced witness for equal partner scalars below `q = 10`.**
P153 gives `8 ≤ E.card ≤ q`; for `q < 10` this is exactly the rank interval
needed by the near-balanced deletion theorem. -/
theorem exists_nearBalancedMinimalDetected_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamA lamC lamD : F} (hq : 6 ≤ q) (hqlt : q < 10)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) (heq : lamC = lamD) :
    NearBalancedMinimalDetected α := by
  obtain ⟨hq8, E, lamE, hEsub, hEminRes, hEmin, hE, hEne, hEC, hED,
    hElarge, hEle, hECgap, hEDgap⟩ :=
    Zpd.PaperM2.PairedResidualDeficiencyRefinement.exists_large_residual_witness_of_deficiencyTwo_tripartition_of_lam_eq
      hP hq hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  have hnear : q - 1 ≤ E.card := by omega; done
  exact ⟨E, hEmin, hnear, hEle⟩

/-- **Unconditional strict residual-support descent at `q = 8,9`.**
In an equal-scalar deficiency-two configuration with `q < 10`, some residual
has support strictly contained in the source support.  No zero-total or
large-proper-support hypothesis is needed for this support statement. -/
theorem exists_residual_ssubset_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamA lamC lamD : F} (hq : 6 ≤ q) (hqlt : q < 10)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) (heq : lamC = lamD) :
    ∃ lam : F, wordSupport (residual α β lam) ⊂ wordSupport α := by
  obtain ⟨T, hTmin, hTlower, hTupper⟩ :=
    exists_nearBalancedMinimalDetected_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
      hP hq hqlt hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  have hq2 : 2 ≤ q := by omega; done
  exact exists_residual_ssubset_of_minimalDetected_nearBalanced
    hq2 hP hTmin hTlower hTupper

/-- **Zero-total residual package in the equal-scalar `q < 10` branch.**
The residual is nonzero, zero-total, non-proportional to the source, strictly
support-decreasing, and retains the forward depth-four interfaces.  The kernel
and both zero-total hypotheses are deliberately explicit. -/
theorem exists_zeroTotal_residual_descent_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {A C D : Finset (Fin (2 * q))} {lamA lamC lamD : F}
    (hq : 6 ≤ q) (hqlt : q < 10)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) (heq : lamC = lamD)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ (∑ σ, γ σ) = 0 ∧
      LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α := by
  obtain ⟨T, hTmin, hTlower, hTupper⟩ :=
    exists_nearBalancedMinimalDetected_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
      hP hq hqlt hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  have hq2 : 2 ≤ q := by omega; done
  exact exists_zeroTotal_residual_descent_of_minimalDetected_nearBalanced
    hq2 hP hK hTmin hTlower hTupper hsumα hsumβ hnot

/-- **Sharp alternative below `q = 10`.**
Equal partner scalars produce a near-balanced source witness.  Hence the only
way to remain in the deficiency-two branch without such a witness is to have
unequal partner scalars. -/
theorem nearBalanced_or_lam_ne_of_deficiencyTwo_tripartition_of_q_lt_ten
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamA lamC lamD : F} (hq : 6 ≤ q) (hqlt : q < 10)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) :
    NearBalancedMinimalDetected α ∨ lamC ≠ lamD := by
  by_cases heq : lamC = lamD
  · apply Or.inl
    exact exists_nearBalancedMinimalDetected_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
      hP hq hqlt hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  · exact Or.inr heq

/-- **Zero-total descent or unequal partner scalars below `q = 10`.**
This is the exact remaining split after the new equal-scalar descent.  It does
not assert that unequal scalars are impossible, and it does not discharge the
large-proper-support premise needed by the subsequent induction. -/
theorem zeroTotal_residual_descent_or_lam_ne_of_deficiencyTwo_tripartition_of_q_lt_ten
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {A C D : Finset (Fin (2 * q))} {lamA lamC lamD : F}
    (hq : 6 ≤ q) (hqlt : q < 10)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA)
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    (∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ (∑ σ, γ σ) = 0 ∧
      LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α) ∨ lamC ≠ lamD := by
  by_cases heq : lamC = lamD
  · apply Or.inl
    exact exists_zeroTotal_residual_descent_of_deficiencyTwo_tripartition_of_lam_eq_of_q_lt_ten
      hP hK hq hqlt hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq
      hA hC hD hCne heq hsumα hsumβ hnot
  · exact Or.inr heq

end Zpd.PaperM2.DeficiencyTwoNearBalanced
