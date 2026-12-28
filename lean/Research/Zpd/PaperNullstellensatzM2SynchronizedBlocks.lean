import Research.Zpd.PaperNullstellensatzM2MixedRankScalar
import Research.Zpd.PaperNullstellensatzM2MixedRankExact

/-!
# Synchronized complement blocks in the mixed depth-four case

This member module sharpens the split-two certificate without assuming any
connectivity or residual-support hypothesis.  Unequal scalars at a minimal
four-set `A` and a minimal balanced set `T` produce minimal detected blocks in
`Aᶜ` and `Tᶜ`, synchronized with `A` and `T` respectively.  Their possible
ranks and intersections are recorded exactly.  No assertion of global
proportionality is made here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SynchronizedBlocks

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.MixedRankExact

variable {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- A split-two unequal-scalar pair has a minimal detected block inside `Tᶜ`
with the same scalar as `T`.  A four-label block meets `A` once; a five-label
block is all of `Tᶜ` and meets `A` twice. -/
theorem exists_synchronized_targetCompl_block_of_scalar_ne
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ (W : Finset (Fin 10)) (lamW : F),
      W ⊆ Tᶜ ∧ MinimalDetected α W ∧ (W.card = 4 ∨ W.card = 5) ∧
      (∀ σ, partSum β W σ = lamW * partSum α W σ) ∧
      lamW = lamT ∧ Disjoint W T ∧
      (W.card = 4 → (A ∩ W).card = 1) ∧
      (W.card = 5 → W = Tᶜ ∧ (A ∩ W).card = 2) := by
  have hinter : (A ∩ T).card = 2 := by
    by_contra hnot
    exact hne (scalar_eq_of_card_inter_ne_two hP hAmin hTmin
      hAcard hTcard hnot hA hT)
  have hCdet : Detected α Tᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
  obtain ⟨W, hWC, hWmin⟩ := exists_minimalDetected_subset hCdet
  obtain ⟨hWlower, hWupper⟩ := card_bounds_of_lowMarginKernel_four hK hWmin
  have hWcards : W.card = 4 ∨ W.card = 5 := by exact by omega
  have hWallowed : W.card < 7 := by exact by omega
  obtain ⟨lamW, hW⟩ := hP W hWallowed
  have hdisj : Disjoint W T := by
    apply Finset.disjoint_left.mpr
    intro x hxW hxT
    exact (Finset.mem_compl.mp (hWC hxW)) hxT
  have hWlam : lamW = lamT :=
    scalar_eq_of_shortLink hP hK hWmin hTmin (Or.inl hdisj) hW hT
  have hAneW : lamA ≠ lamW := by
    intro heq
    exact hne (heq.trans hWlam)
  have hCcard : Tᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  have hACcard : (A ∩ Tᶜ).card = 2 := by
    have hsplit := Finset.card_sdiff_add_card_inter A T
    rw [Finset.sdiff_eq_inter_compl, hAcard, hinter] at hsplit
    exact by omega
  refine ⟨W, lamW, hWC, hWmin, hWcards, hW, hWlam, hdisj, ?_, ?_⟩
  · intro hWfour
    have hnear : ¬ NearOrDisjoint A W := by
      intro hnear
      exact hAneW (scalar_eq_of_shortLink hP hK hAmin hWmin hnear hA hW)
    exact card_inter_eq_one_of_not_nearOrDisjoint hAcard hWfour hnear
  · intro hWfive
    have hWeq : W = Tᶜ := by
      apply Finset.eq_of_subset_of_card_le hWC
      rw [hCcard, hWfive]
    exact ⟨hWeq, by rw [hWeq, hACcard]⟩

/-- The dual minimal detected block inside `Aᶜ` has the scalar of `A`.
Its four-label case meets the original balanced set `T` in exactly two
labels. -/
theorem exists_synchronized_sourceCompl_block_of_scalar_ne
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (_hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ (B : Finset (Fin 10)) (lamB : F),
      B ⊆ Aᶜ ∧ MinimalDetected α B ∧ (B.card = 4 ∨ B.card = 5) ∧
      (∀ σ, partSum β B σ = lamB * partSum α B σ) ∧
      lamB = lamA ∧ Disjoint B A ∧
      (B.card = 4 → (B ∩ T).card = 2) := by
  have hCdet : Detected α Aᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hAmin
  obtain ⟨B, hBC, hBmin⟩ := exists_minimalDetected_subset hCdet
  obtain ⟨hBlower, hBupper⟩ := card_bounds_of_lowMarginKernel_four hK hBmin
  have hBcards : B.card = 4 ∨ B.card = 5 := by exact by omega
  have hBallowed : B.card < 7 := by exact by omega
  obtain ⟨lamB, hB⟩ := hP B hBallowed
  have hdisj : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxA
    exact (Finset.mem_compl.mp (hBC hxB)) hxA
  have hBlam : lamB = lamA :=
    scalar_eq_of_shortLink hP hK hBmin hAmin (Or.inl hdisj) hB hA
  have hBneT : lamB ≠ lamT := by
    intro heq
    exact hne (hBlam.symm.trans heq)
  refine ⟨B, lamB, hBC, hBmin, hBcards, hB, hBlam, hdisj, ?_⟩
  intro hBfour
  by_contra hnot
  exact hBneT (scalar_eq_of_card_inter_ne_two hP hBmin hTmin
    hBfour hTcard hnot hB hT)

/-- Two synchronized complement blocks cannot both have four labels.  Geometrically,
the `W` block contains all of `(A ∪ T)ᶜ`, while the `B` block contains two
labels of that three-set; this contradicts the forced singleton `B ∩ W`. -/
theorem card_eq_five_or_card_eq_five_of_synchronized_complement_bridges
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T B W : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT lamB lamW : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT)
    (hBC : B ⊆ Aᶜ) (hWC : W ⊆ Tᶜ)
    (hBmin : MinimalDetected α B) (hWmin : MinimalDetected α W)
    (hB : ∀ σ, partSum β B σ = lamB * partSum α B σ)
    (hW : ∀ σ, partSum β W σ = lamW * partSum α W σ)
    (hBlam : lamB = lamA) (hWlam : lamW = lamT)
    (hBT : B.card = 4 → (B ∩ T).card = 2)
    (hAW : W.card = 4 → (A ∩ W).card = 1) :
    B.card = 5 ∨ W.card = 5 := by
  obtain ⟨hBlower, hBupper⟩ := card_bounds_of_lowMarginKernel_four hK hBmin
  obtain ⟨hWlower, hWupper⟩ := card_bounds_of_lowMarginKernel_four hK hWmin
  by_cases hBfive : B.card = 5
  · exact Or.inl hBfive
  by_cases hWfive : W.card = 5
  · exact Or.inr hWfive
  have hBfour : B.card = 4 := by exact by omega
  have hWfour : W.card = 4 := by exact by omega
  exfalso
  have hinter : (A ∩ T).card = 2 := by
    by_contra hnot
    exact hne (scalar_eq_of_card_inter_ne_two hP hAmin hTmin
      hAcard hTcard hnot hA hT)
  have hBneW : lamB ≠ lamW := by
    intro heq
    exact hne (hBlam.symm.trans (heq.trans hWlam))
  have hnear : ¬ NearOrDisjoint B W := by
    intro hnear
    exact hBneW (scalar_eq_of_shortLink hP hK hBmin hWmin hnear hB hW)
  have hBWone : (B ∩ W).card = 1 :=
    card_inter_eq_one_of_not_nearOrDisjoint hBfour hWfour hnear
  let R : Finset (Fin 10) := (A ∪ T)ᶜ
  have hUnionCard : (A ∪ T).card = 7 := by
    have hc := Finset.card_union_add_card_inter A T
    rw [hAcard, hTcard, hinter] at hc
    exact by omega
  have hRcard : R.card = 3 := by
    dsimp only [R]
    rw [Finset.card_compl, Fintype.card_fin, hUnionCard]
  have hWAR : W ⊆ A ∪ R := by
    intro x hxW
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left R hxA
    · apply Finset.mem_union_right A
      apply Finset.mem_compl.mpr
      intro hxUnion
      have hxT : x ∈ T := (Finset.mem_union.mp hxUnion).resolve_left hxA
      exact (Finset.mem_compl.mp (hWC hxW)) hxT
  have hWdecomp : (A ∩ W) ∪ (W ∩ R) = W := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxAW | hxWR
      · exact (Finset.mem_inter.mp hxAW).2
      · exact (Finset.mem_inter.mp hxWR).1
    · intro hxW
      rcases Finset.mem_union.mp (hWAR hxW) with hxA | hxR
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, hxW⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxW, hxR⟩)
  have hWpieces : Disjoint (A ∩ W) (W ∩ R) := by
    apply Finset.disjoint_left.mpr
    intro x hxAW hxWR
    have hxA := (Finset.mem_inter.mp hxAW).1
    have hxR := (Finset.mem_inter.mp hxWR).2
    exact (Finset.mem_compl.mp hxR) (Finset.mem_union_left T hxA)
  have hWRcard : (W ∩ R).card = 3 := by
    have hc := congrArg Finset.card hWdecomp
    rw [Finset.card_union_of_disjoint hWpieces, hAW hWfour, hWfour] at hc
    exact by omega
  have hRW : R ⊆ W := by
    have hEq : W ∩ R = R := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      rw [hWRcard, hRcard]
    rw [← hEq]
    exact Finset.inter_subset_left
  have hBTR : B ⊆ T ∪ R := by
    intro x hxB
    by_cases hxT : x ∈ T
    · exact Finset.mem_union_left R hxT
    · apply Finset.mem_union_right T
      apply Finset.mem_compl.mpr
      intro hxUnion
      have hxA : x ∈ A := (Finset.mem_union.mp hxUnion).resolve_right hxT
      exact (Finset.mem_compl.mp (hBC hxB)) hxA
  have hBdecomp : (B ∩ T) ∪ (B ∩ R) = B := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxBT | hxBR
      · exact (Finset.mem_inter.mp hxBT).1
      · exact (Finset.mem_inter.mp hxBR).1
    · intro hxB
      rcases Finset.mem_union.mp (hBTR hxB) with hxT | hxR
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxB, hxT⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxB, hxR⟩)
  have hBpieces : Disjoint (B ∩ T) (B ∩ R) := by
    apply Finset.disjoint_left.mpr
    intro x hxBT hxBR
    have hxT := (Finset.mem_inter.mp hxBT).2
    have hxR := (Finset.mem_inter.mp hxBR).2
    exact (Finset.mem_compl.mp hxR) (Finset.mem_union_right A hxT)
  have hBRcard : (B ∩ R).card = 2 := by
    have hc := congrArg Finset.card hBdecomp
    rw [Finset.card_union_of_disjoint hBpieces, hBT hBfour, hBfour] at hc
    exact by omega
  have hBRsub : B ∩ R ⊆ B ∩ W := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      hRW (Finset.mem_inter.mp hx).2⟩
  have htwo : 2 ≤ (B ∩ W).card := by
    rw [← hBRcard]
    exact Finset.card_le_card hBRsub
  exact by omega

/-- **Complement-block reduction.**  Unequal scalars at a split-two mixed pair
produce synchronized minimal detected blocks in the two complements, and at
least one of these blocks is balanced.  The residual and short-connectivity
premises are not used. -/
theorem exists_complement_bridges_one_five_of_scalar_ne
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ (B W : Finset (Fin 10)) (lamB lamW : F),
      B ⊆ Aᶜ ∧ W ⊆ Tᶜ ∧ MinimalDetected α B ∧ MinimalDetected α W ∧
      (∀ σ, partSum β B σ = lamB * partSum α B σ) ∧
      (∀ σ, partSum β W σ = lamW * partSum α W σ) ∧
      lamB = lamA ∧ lamW = lamT ∧ (B.card = 5 ∨ W.card = 5) := by
  obtain ⟨W, lamW, hWC, hWmin, hWcards, hW, hWlam, hWTdisj, hAW, hWfive⟩ :=
    exists_synchronized_targetCompl_block_of_scalar_ne hP hK hAmin hTmin
      hAcard hTcard hA hT hne
  obtain ⟨B, lamB, hBC, hBmin, hBcards, hB, hBlam, hBAdisj, hBT⟩ :=
    exists_synchronized_sourceCompl_block_of_scalar_ne hP hK hAmin hTmin
      hAcard hTcard hA hT hne
  have hone := card_eq_five_or_card_eq_five_of_synchronized_complement_bridges
    hP hK hAmin hTmin hAcard hTcard hA hT hne hBC hWC hBmin hWmin
    hB hW hBlam hWlam hBT hAW
  exact ⟨B, W, lamB, lamW, hBC, hWC, hBmin, hWmin, hB, hW, hBlam, hWlam, hone⟩

end Zpd.PaperM2.SynchronizedBlocks
