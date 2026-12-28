import Research.Zpd.PaperNullstellensatzM2ComplementSync
import Research.Zpd.PaperNullstellensatzM2TargetIncidence

/-!
# Elimination of a new nonzero-scalar four-set in the `B4` bridge case

Let `A,B,C` be inclusion-minimal detected four-sets.  Suppose `B ⊆ Aᶜ`,
`A,B` have the same local scalar, and `C` has a different local scalar.
Every minimal detected refinement `D` of `Cᶜ` has the scalar of `C`.
The unequal-scalar intersection rules force both `B` and `D` to contain
`R = (A ∪ C)ᶜ`.  Since `R` has three elements, this gives
`|B ∪ D| ≤ 6`, hence a short link and the forbidden scalar equality.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NonzeroFourElimination

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.CubeFiltrationKernel

variable {F : Type*} [Field F]

/-- In the four-label complement-bridge case, no source-minimal four-set can
have scalar different from the scalar of the bridge. -/
theorem not_exists_different_scalar_four_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C : Finset (Fin 10)} {lamA lamC : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C)
    (hAcard : A.card = 4) (hBcard : B.card = 4) (hCcard : C.card = 4)
    (hBAc : B ⊆ Aᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hne : lamC ≠ lamA) : False := by
  have hBA : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxA
    exact (Finset.mem_compl.mp (hBAc hxB)) hxA
  have hACnear : ¬ NearOrDisjoint A C := by
    intro hnear
    exact hne (scalar_eq_of_shortLink hP hK hAmin hCmin hnear hA hC).symm
  have hACone : (A ∩ C).card = 1 :=
    card_inter_eq_one_of_not_nearOrDisjoint hAcard hCcard hACnear
  have hBCnear : ¬ NearOrDisjoint B C := by
    intro hnear
    exact hne (scalar_eq_of_shortLink hP hK hBmin hCmin hnear hB hC).symm
  have hBCone : (B ∩ C).card = 1 :=
    card_inter_eq_one_of_not_nearOrDisjoint hBcard hCcard hBCnear
  let R : Finset (Fin 10) := (A ∪ C)ᶜ
  have hRB : R ⊆ B := by
    dsimp only [R]
    exact compl_union_subset_of_card_four hAcard hCcard hBcard
      hACone hBA.symm hBCone
  have hUnionCard : (A ∪ C).card = 7 := by
    have hc := Finset.card_union_add_card_inter A C
    rw [hAcard, hCcard, hACone] at hc
    exact by omega
  have hRcard : R.card = 3 := by
    dsimp only [R]
    rw [Finset.card_compl, Fintype.card_fin, hUnionCard]
  have hCCdet : Detected α Cᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hCmin
  obtain ⟨D, hDCc, hDmin⟩ := exists_minimalDetected_subset hCCdet
  obtain ⟨hDlower, hDupper⟩ := card_bounds_of_lowMarginKernel_four hK hDmin
  have hDallowed : D.card < 7 := by omega
  obtain ⟨lamD, hD⟩ := hP D hDallowed
  have hDC : Disjoint D C := by
    apply Finset.disjoint_left.mpr
    intro x hxD hxC
    exact (Finset.mem_compl.mp (hDCc hxD)) hxC
  have hDlam : lamD = lamC :=
    scalar_eq_of_shortLink hP hK hDmin hCmin (Or.inl hDC) hD hC
  have hAneD : lamA ≠ lamD := by
    intro heq
    exact hne (heq.trans hDlam).symm
  have hADcard : (A ∩ D).card + 3 = D.card := by
    by_cases hDfive : D.card = 5
    · have hADtwo : (A ∩ D).card = 2 := by
        by_contra hnot
        exact hAneD (scalar_eq_of_card_inter_ne_two hP hAmin hDmin
          hAcard hDfive hnot hA hD)
      have hfinal : (A ∩ D).card + 3 = D.card := by omega
      exact hfinal
    · have hDfour : D.card = 4 := by omega
      have hADnear : ¬ NearOrDisjoint A D := by
        intro hnear
        exact hAneD (scalar_eq_of_shortLink hP hK hAmin hDmin hnear hA hD)
      have hADone := card_inter_eq_one_of_not_nearOrDisjoint
        hAcard hDfour hADnear
      have hfinal : (A ∩ D).card + 3 = D.card := by omega
      exact hfinal
  have hDiffEq : D \ R = A ∩ D := by
    ext x
    dsimp only [R]
    constructor
    · intro hx
      have hxD := (Finset.mem_sdiff.mp hx).1
      have hxR := (Finset.mem_sdiff.mp hx).2
      have hxC : x ∉ C := by
        intro hxC
        exact (Finset.mem_compl.mp (hDCc hxD)) hxC
      have hxA : x ∈ A := by
        by_contra hxA
        apply hxR
        apply Finset.mem_compl.mpr
        intro hxUnion
        rcases Finset.mem_union.mp hxUnion with hxA' | hxC'
        · exact hxA hxA'
        · exact hxC hxC'
      exact Finset.mem_inter.mpr ⟨hxA, hxD⟩
    · intro hx
      have hxA := (Finset.mem_inter.mp hx).1
      have hxD := (Finset.mem_inter.mp hx).2
      apply Finset.mem_sdiff.mpr
      refine ⟨hxD, ?_⟩
      intro hxR
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union_left C hxA)
  have hDRcard : (D ∩ R).card = 3 := by
    have hc := Finset.card_sdiff_add_card_inter D R
    rw [hDiffEq] at hc
    have hfinal : (D ∩ R).card = 3 := by omega
    exact hfinal
  have hRD : R ⊆ D := by
    have hEq : D ∩ R = R := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      rw [hDRcard, hRcard]
    rw [← hEq]
    exact Finset.inter_subset_left
  have hRinter : R ⊆ B ∩ D := Finset.subset_inter hRB hRD
  have hinterThree : 3 ≤ (B ∩ D).card := by
    rw [← hRcard]
    exact Finset.card_le_card hRinter
  have hunion := Finset.card_union_add_card_inter B D
  have hunionLe : (B ∪ D).card ≤ 6 := by omega
  exact hAneD (scalar_eq_of_shortLink hP hK hBmin hDmin
    (Or.inr hunionLe) hB hD)

open Zpd.PaperM2.ComplementSync

/-- **Synchronized self-dual complement reduction without a four-set
alternative.**  This sharpens
`ComplementSync.complement_four_five_nonzero_four_or_synchronized` by
eliminating its first disjunct with the finite short-link argument above. -/
theorem complement_four_five_synchronized
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B W : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hBmin : MinimalDetected α B) (hWmin : MinimalDetected α W)
    (hAcard : A.card = 4) (hTcard : T.card = 5) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ) (hWC : W ⊆ Tᶜ) (hWcard : W.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hW : ∀ σ, partSum β W σ = lamT * partSum α W σ)
    (hne : lamA ≠ lamT) :
    ∃ (VA VB : Finset (Fin 10)),
      MinimalDetected (residual α β lamA) VA ∧ MinimalDetected α VA ∧
      MinimalDetected (residual α β lamA) VAᶜ ∧ MinimalDetected α VAᶜ ∧
      MinimalDetected (residual α β lamA) VB ∧ MinimalDetected α VB ∧
      MinimalDetected (residual α β lamA) VBᶜ ∧ MinimalDetected α VBᶜ ∧
      (∀ σ, partSum β VA σ = lamT * partSum α VA σ) ∧
      (∀ σ, partSum β VB σ = lamT * partSum α VB σ) := by
  rcases complement_four_five_nonzero_four_or_synchronized hP hK hAmin hTmin
    hBmin hWmin hAcard hTcard hBcard hBC hWC hWcard hA hT hB hW hne with
    hnew | hsync
  · obtain ⟨C, lamC, hCmin, hCcard, hCne, hC⟩ := hnew
    exact (not_exists_different_scalar_four_of_complement_four hP hK
      hAmin hBmin hCmin hAcard hBcard hCcard hBC hA hB hC hCne).elim
  · exact hsync

/-- In a normalized zero-four/nonzero-five configuration, a four-label
complement partner of the zero four-set forces the target to have no minimal
detected four-set. -/
theorem target_no_minimalDetected_card_four_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ) :
    ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4 := by
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  intro C hCmin hCcard
  obtain ⟨lamC, hCminα, hC, hCne⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCmin hCcard
  exact not_exists_different_scalar_four_of_complement_four hP hK
    hAmin hBmin hCminα hAcard hBcard hCcard hBC hA hB hC hCne

/-- The target top-stratum connectivity theorem applies in the normalized
four-label complement case. -/
theorem target_middleConnected_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ) :
    MiddleConnected β 5 6 := by
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hK
  exact Zpd.PaperM2.TargetIncidence.middleConnected_target_of_no_target_four hKβ
    (target_no_minimalDetected_card_four_of_complement_four hP hK hconfig
      hBmin hBcard hBC hB)

/-- Every target-detected five-set has the normalized scalar `mu` in the
four-label complement case. -/
theorem target_scalar_eq_mu_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    {V : Finset (Fin 10)} (hVcard : V.card = 5) (hVdet : Detected β V)
    {lamV : F} (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamV = mu := by
  exact Zpd.PaperM2.ScalarCocycle.lam_eq_mu_of_zeroFourFive_of_no_target_minimalDetected_card_four
    hP hK hconfig
    (target_no_minimalDetected_card_four_of_complement_four hP hK hconfig
      hBmin hBcard hBC hB) hVcard hVdet hV

/-- Exact structure of a target-detected middle set in the normalized
four-label complement case: double minimality, scalar `mu`, and split-two
intersection with each of the two disjoint zero-scalar four-sets. -/
theorem target_detected_five_structure_of_complement_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B V : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 4)
    (hBC : B ⊆ Aᶜ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hVcard : V.card = 5) (hVdet : Detected β V) :
    MinimalDetected α V ∧ MinimalDetected β V ∧
      (∀ σ, partSum β V σ = mu * partSum α V σ) ∧
      (A ∩ V).card = 2 ∧ (B ∩ V).card = 2 := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, hmu, _hinter⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hno := target_no_minimalDetected_card_four_of_complement_four
    hP hK hconfig0 hBmin hBcard hBC hB
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hK
  have hVminβ : MinimalDetected β V :=
    Zpd.PaperM2.TargetIncidence.minimalDetected_target_of_source_minimalDetected_card_five
      hKβ hno hVcard hVdet
  have hVallowed : V.card < 7 := by
    rw [hVcard]
    exact of_decide_eq_true rfl
  have hVminα : MinimalDetected α V :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target hP hVallowed hVminβ
  obtain ⟨lamV, hV0⟩ := hP V hVallowed
  have hlam : lamV = mu := target_scalar_eq_mu_of_complement_four
    hP hK hconfig0 hBmin hBcard hBC hB hVcard hVdet hV0
  have hV : ∀ σ, partSum β V σ = mu * partSum α V σ := by
    intro σ
    rw [hV0 σ, hlam]
  have hAV : (A ∩ V).card = 2 := by
    by_contra hnot
    have heq := scalar_eq_of_card_inter_ne_two hP hAmin hVminα
      hAcard hVcard hnot hA hV
    exact hmu heq.symm
  have hBV : (B ∩ V).card = 2 := by
    by_contra hnot
    have heq := scalar_eq_of_card_inter_ne_two hP hBmin hVminα
      hBcard hVcard hnot hB hV
    exact hmu heq.symm
  exact ⟨hVminα, hVminβ, hV, hAV, hBV⟩

end Zpd.PaperM2.NonzeroFourElimination

