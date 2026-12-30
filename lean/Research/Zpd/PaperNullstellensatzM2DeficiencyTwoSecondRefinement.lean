import Research.Zpd.PaperNullstellensatzM2DeficiencyTwoNearBalanced

/-!
# A second residual refinement in the deficiency-two branch

P154 constructs a source/residual-minimal witness `E` after subtracting the
common scalar of the two deficiency-two partners.  This module uses `E` a
second time, now after subtracting the scalar `lamA` of the original four-set.
In the exceptional case `lamE ≠ lamA`, the set `E` is minimal for this second
residual as well.  Its detected complement therefore contains a new
source/residual-minimal witness `F`.

The intersection gap between `A` and `F` is decisive.  Either `F` is
near-balanced, or `F.card + 2 = q`, `A` is disjoint from `F`, and the two sets
`E,F` partition `Aᶜ`.  Thus the exceptional unequal-scalar branch has either
strict support descent or a replacement deficiency-two tripartition whose
first partner is also minimal for the original common-partner residual.

This is a sharper normal form, not an exclusion of equal-scalar deficiency
two at arbitrary `q`, residual nondegeneracy, or the source theorem.
Source anchors: `papers/zpd-nullstellensatz-m2.tex`, items `thm:source` and
`rem:direction`.
-/

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DeficiencyTwoSecondRefinement

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.NearBalancedZeroTotalDescent

universe u

variable {F : Type u} [Field F]

/-- **Second complement refinement.**  Let `A` be a source-minimal four-set
and let `E` be a disjoint source-minimal set with a different scalar.  In the
critical rank case `E.card + 2 = q`, refining the complement of `E` in the
`lamA`-residual gives either a near-balanced source-minimal set or a new
critical partner `F`.  In the second alternative `E` and `F` are disjoint,
both are disjoint from `A`, and their union is exactly `Aᶜ`. -/
theorem exists_nearBalanced_or_critical_complement_partner
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A E : Finset (Fin (2 * q))}
    {lamA lamE : F}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hEmin : MinimalDetected α E) (hEle : E.card ≤ q)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hEA : lamE ≠ lamA) (hAE : Disjoint A E) (hEcard : E.card + 2 = q) :
    NearBalancedMinimalDetected α ∨
      ∃ (G : Finset (Fin (2 * q))) (lamG : F),
        MinimalDetected (residual α β lamA) G ∧ MinimalDetected α G ∧
        (∀ σ, partSum β G σ = lamG * partSum α G σ) ∧ lamG ≠ lamA ∧
        Disjoint E G ∧ Disjoint A G ∧ G.card + 2 = q ∧ A = (E ∪ G)ᶜ := by
  -- The different scalar makes `E` minimal for the residual at `lamA`.
  have hqrange : q < q + 2 := by omega; done
  have hEallowed : E.card < q + 2 := lt_of_le_of_lt hEle hqrange
  have hEminRes : MinimalDetected (residual α β lamA) E :=
    Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
      hP hEmin hEallowed hE hEA
  -- Minimal detection detects the complement; refine it a second time.
  have hEcomplDet : Detected (residual α β lamA) Eᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hEminRes
  obtain ⟨G, hGsub, hGminRes⟩ := exists_minimalDetected_subset hEcomplDet
  have hGle : G.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hGminRes
  have hGallowed : G.card < q + 2 := by omega; done
  have hPres : PartitionProp α (residual α β lamA) (q + 2) :=
    partitionProp_residual hP lamA
  have hGmin : MinimalDetected α G :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hGallowed hGminRes
  obtain ⟨lamG, hG⟩ := hP G hGallowed
  have hGne : lamG ≠ lamA :=
    (detected_residual_iff_scalar_ne hGmin.1 hG).mp hGminRes.1
  -- The complement refinement is disjoint from `E`.
  have hEG : Disjoint E G := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxG
    exact (Finset.mem_compl.mp (hGsub hxG)) hxE
  -- The different scalars on `A` and `G` give an intersection-sensitive gap.
  have hAGgap := card_inter_add_le_of_scalars_ne
    hP hAmin.1 hGmin.1 hA hG (Ne.symm hGne)
  rw [hAcard] at hAGgap
  by_cases hnear : q - 1 ≤ G.card
  · exact Or.inl ⟨G, hGmin, hnear, hGle⟩
  · apply Or.inr
    -- Outside near-balance the gap forces both the exact rank and disjointness.
    have hGtop : q ≤ G.card + 2 := by omega; done
    have hGcard : G.card + 2 = q := by omega; done
    have hAGinter : (A ∩ G).card = 0 := by omega; done
    have hAG : Disjoint A G :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hAGinter)
    -- Both critical sets lie in the complement of the four-set `A`.
    have hEsub : E ⊆ Aᶜ := by
      intro x hxE
      apply Finset.mem_compl.mpr
      intro hxA
      exact (Finset.disjoint_left.mp hAE hxA) hxE
    have hGsubA : G ⊆ Aᶜ := by
      intro x hxG
      apply Finset.mem_compl.mpr
      intro hxA
      exact (Finset.disjoint_left.mp hAG hxA) hxG
    have hUnionSub : E ∪ G ⊆ Aᶜ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxE | hxG
      · exact hEsub hxE
      · exact hGsubA hxG
    -- Cardinalities turn the displayed inclusion into the exact partition.
    have hAcomplCard : Aᶜ.card = 2 * q - 4 := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]
    have hUnionCard : (E ∪ G).card = Aᶜ.card := by
      rw [Finset.card_union_of_disjoint hEG, hAcomplCard]
      omega; done
    have hUnion : E ∪ G = Aᶜ :=
      Finset.eq_of_subset_of_card_le hUnionSub hUnionCard.ge
    refine ⟨G, lamG, hGminRes, hGmin, hG, hGne, hEG, hAG, hGcard, ?_⟩
    rw [hUnion, compl_compl]

/-- **Equal-partner deficiency two after a second refinement.**  Starting
with all the geometric and coefficient premises of P154, there are three
possibilities.  The first supplies near-balance directly.  The second is the
old same-scalar small-witness obstruction, retained with its original
`lamC`-residual minimality.  In the third, the unequal-scalar exceptional
witness `E` has a new critical complement partner `G`; both are minimal for
the `lamA`-residual and partition `Aᶜ`, while `E` remains minimal for the
original `lamC`-residual.  No branch is asserted to be impossible. -/
theorem nearBalanced_or_sameScalar_small_or_second_critical_pair_of_lam_eq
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
    NearBalancedMinimalDetected α ∨
      (∃ (E : Finset (Fin (2 * q))) (lamE : F),
        E ⊆ C ∪ D ∧ MinimalDetected (residual α β lamC) E ∧
        MinimalDetected α E ∧
        (∀ σ, partSum β E σ = lamE * partSum α E σ) ∧
        lamE = lamA ∧ 8 ≤ E.card ∧ E.card + 2 ≤ q) ∨
      (∃ (E G : Finset (Fin (2 * q))) (lamE lamG : F),
        MinimalDetected (residual α β lamC) E ∧
        MinimalDetected (residual α β lamA) E ∧
        MinimalDetected (residual α β lamA) G ∧
        MinimalDetected α E ∧ MinimalDetected α G ∧
        (∀ σ, partSum β E σ = lamE * partSum α E σ) ∧
        (∀ σ, partSum β G σ = lamG * partSum α G σ) ∧
        lamE ≠ lamA ∧ lamG ≠ lamA ∧
        Disjoint E G ∧ Disjoint A E ∧ Disjoint A G ∧
        E.card + 2 = q ∧ G.card + 2 = q ∧ A = (E ∪ G)ᶜ) := by
  -- Recover P154's witness together with its exact exceptional alternatives.
  obtain ⟨hq8, E, lamE, hEsub, hEminRes, hEmin, hAE, hE, hEne, hEC, hED,
    hElarge, hEle, hrank, hexceptional⟩ :=
    Zpd.PaperM2.DeficiencyTwoNearBalanced.exists_large_residual_witness_nearBalanced_or_exceptional_of_lam_eq
      hP hq hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  by_cases hnear : q - 1 ≤ E.card
  · exact Or.inl ⟨E, hEmin, hnear, hEle⟩
  -- Away from near-balance, P154 leaves only same-scalar smallness or the
  -- unequal-scalar critical rank.  The latter admits the second refinement.
  rcases hexceptional.resolve_left hnear with hsame | hunequal
  · apply Or.inr
    apply Or.inl
    exact ⟨E, lamE, hEsub, hEminRes, hEmin, hE, hsame.1, hElarge, hsame.2⟩
  · have hEA : lamE ≠ lamA := hunequal.1
    have hEcard : E.card + 2 = q := hunequal.2
    rcases exists_nearBalanced_or_critical_complement_partner
        hP hAmin hAcard hA hEmin hEle hE hEA hAE hEcard with hnew | hcritical
    · exact Or.inl hnew
    · obtain ⟨G, lamG, hGminRes, hGmin, hG, hGne, hEG, hAG, hGcard,
        hAnew⟩ := hcritical
      -- Retain explicitly that `E` is minimal in both residual viewpoints.
      have hqrange : q < q + 2 := by omega; done
      have hEallowed : E.card < q + 2 := lt_of_le_of_lt hEle hqrange
      have hEminResA : MinimalDetected (residual α β lamA) E :=
        Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
          hP hEmin hEallowed hE hEA
      apply Or.inr
      apply Or.inr
      exact ⟨E, G, lamE, lamG, hEminRes, hEminResA, hGminRes, hEmin, hGmin,
        hE, hG, hEA, hGne, hEG, hAE, hAG, hEcard, hGcard, hAnew⟩

/-- **Zero-total descent or a sharper residual normal form.**  With the
canonical low-margin kernel and zero totals, the near-balanced alternative of
the preceding theorem becomes strict residual-support descent.  The other two
alternatives retain every coefficient hypothesis: same-scalar smallness, or
the new doubly-residual-minimal critical pair. -/
theorem zeroTotal_descent_or_sameScalar_small_or_second_critical_pair_of_lam_eq
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    {A C D : Finset (Fin (2 * q))} {lamA lamC lamD : F}
    (hq : 6 ≤ q)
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
    (∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧ (∑ σ, γ σ) = 0 ∧
      LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α) ∨
      (∃ (E : Finset (Fin (2 * q))) (lamE : F),
        E ⊆ C ∪ D ∧ MinimalDetected (residual α β lamC) E ∧
        MinimalDetected α E ∧
        (∀ σ, partSum β E σ = lamE * partSum α E σ) ∧
        lamE = lamA ∧ 8 ≤ E.card ∧ E.card + 2 ≤ q) ∨
      (∃ (E G : Finset (Fin (2 * q))) (lamE lamG : F),
        MinimalDetected (residual α β lamC) E ∧
        MinimalDetected (residual α β lamA) E ∧
        MinimalDetected (residual α β lamA) G ∧
        MinimalDetected α E ∧ MinimalDetected α G ∧
        (∀ σ, partSum β E σ = lamE * partSum α E σ) ∧
        (∀ σ, partSum β G σ = lamG * partSum α G σ) ∧
        lamE ≠ lamA ∧ lamG ≠ lamA ∧
        Disjoint E G ∧ Disjoint A E ∧ Disjoint A G ∧
        E.card + 2 = q ∧ G.card + 2 = q ∧ A = (E ∪ G)ᶜ) := by
  -- Apply the geometric trichotomy and use near-balance only in its branch.
  rcases nearBalanced_or_sameScalar_small_or_second_critical_pair_of_lam_eq
      hP hq hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq with
    hnear | hsame | hcritical
  · obtain ⟨T, hTmin, hTlower, hTupper⟩ := hnear
    apply Or.inl
    have hqtwo : 2 ≤ q := by omega; done
    exact exists_zeroTotal_residual_descent_of_minimalDetected_nearBalanced
      hqtwo hP hK hTmin hTlower hTupper hsumα hsumβ hnot
  · exact Or.inr (Or.inl hsame)
  · exact Or.inr (Or.inr hcritical)

end Zpd.PaperM2.DeficiencyTwoSecondRefinement
