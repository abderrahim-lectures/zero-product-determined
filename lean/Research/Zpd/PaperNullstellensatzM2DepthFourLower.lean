import Research.Zpd.PaperNullstellensatzM2DepthFourReduction
import Research.Zpd.PaperNullstellensatzM2MinimalComplement
import Research.Zpd.PaperNullstellensatzM2TopExpansion

/-!
# The lower detected stratum at the ten-label boundary

At word length ten, inclusion-minimal detected four-sets have two kinds of
scalar links: a union of size at most six, or disjointness.  The second link
uses the detected complement, which has size six and is therefore still in
the `d = 7` partition budget.  A finite cardinality argument shows that these
links connect every pair of minimal four-sets, provided every minimal detected
set has cardinality four.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourLower

open Zpd.PaperM2.PartitionKernel

/-- A short link between four-subsets of a ten-element type. -/
def NearOrDisjoint {α : Type*} [DecidableEq α]
    (A B : Finset α) : Prop :=
  Disjoint A B ∨ (A ∪ B).card ≤ 6

lemma nearOrDisjoint_comm {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : NearOrDisjoint A B) : NearOrDisjoint B A := by
  rcases h with hdisj | hunion
  · exact Or.inl hdisj.symm
  · exact Or.inr (by simpa only [Finset.union_comm] using hunion)

/-- Two four-sets that neither are disjoint nor have union size at most six
meet in exactly one label. -/
lemma card_inter_eq_one_of_not_nearOrDisjoint {A B : Finset (Fin 10)}
    (hA : A.card = 4) (hB : B.card = 4)
    (h : ¬ NearOrDisjoint A B) : (A ∩ B).card = 1 := by
  have hdisj : ¬ Disjoint A B := fun hd => h (Or.inl hd)
  have hunion : ¬ (A ∪ B).card ≤ 6 := fun hu => h (Or.inr hu)
  have hcard := Finset.card_union_add_card_inter A B
  rw [hA, hB] at hcard
  have hinterpos : 0 < (A ∩ B).card := by
    apply Finset.card_pos.mpr
    by_contra hempty
    have hi : A ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    exact hdisj (Finset.disjoint_iff_inter_eq_empty.mpr hi)
  have hfinal : (A ∩ B).card = 1 := by omega
  exact hfinal

/-- If `A` and `B` meet in one label, `C` is disjoint from `A`, and `C`
meets `B` in one label, then `C` contains all three labels outside `A ∪ B`. -/
lemma compl_union_subset_of_card_four {A B C : Finset (Fin 10)}
    (hA : A.card = 4) (hB : B.card = 4) (hC : C.card = 4)
    (hAB : (A ∩ B).card = 1) (hAC : Disjoint A C)
    (hCB : (C ∩ B).card = 1) : (A ∪ B)ᶜ ⊆ C := by
  have hUnionCard : (A ∪ B).card = 7 := by
    have hcard := Finset.card_union_add_card_inter A B
    rw [hA, hB, hAB] at hcard
    exact by omega
  have hOutsideCard : (A ∪ B)ᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hUnionCard]
  have hDiffCard : (C \ B).card = 3 := by
    have hcard := Finset.card_sdiff_add_card_inter C B
    rw [hC, hCB] at hcard
    exact by omega
  have hDiffSub : C \ B ⊆ (A ∪ B)ᶜ := by
    intro x hx
    have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    have hxA : x ∉ A := Finset.disjoint_right.mp hAC hxC
    exact Finset.mem_compl.mpr (by simpa only [Finset.mem_union, not_or] using And.intro hxA hxB)
  have hEq : C \ B = (A ∪ B)ᶜ := by
    apply Finset.eq_of_subset_of_card_le hDiffSub
    rw [hOutsideCard, hDiffCard]
  rw [← hEq]
  exact Finset.sdiff_subset

/-- The finite lower-stratum connector.  Given disjoint partners `C` and `D`
of `A` and `B`, one of the displayed short links is present. -/
lemma nearOrDisjoint_chain_four {A B C D : Finset (Fin 10)}
    (hA : A.card = 4) (hB : B.card = 4)
    (hC : C.card = 4) (hD : D.card = 4)
    (hAC : Disjoint A C) (hBD : Disjoint B D) :
    NearOrDisjoint A B ∨ NearOrDisjoint C B ∨
      NearOrDisjoint A D ∨ NearOrDisjoint C D := by
  by_cases hAB : NearOrDisjoint A B
  · exact Or.inl hAB
  by_cases hCB : NearOrDisjoint C B
  · exact Or.inr (Or.inl hCB)
  by_cases hAD : NearOrDisjoint A D
  · exact Or.inr (Or.inr (Or.inl hAD))
  · have hABone := card_inter_eq_one_of_not_nearOrDisjoint hA hB hAB
    have hCBone := card_inter_eq_one_of_not_nearOrDisjoint hC hB hCB
    have hADone := card_inter_eq_one_of_not_nearOrDisjoint hA hD hAD
    have hXC : (A ∪ B)ᶜ ⊆ C :=
      compl_union_subset_of_card_four hA hB hC hABone hAC hCBone
    have hXD : (B ∪ A)ᶜ ⊆ D := by
      apply compl_union_subset_of_card_four hB hA hD
      · rw [Finset.inter_comm]
        exact hABone
      · exact hBD
      · rw [Finset.inter_comm]
        exact hADone
    have hXsame : (B ∪ A)ᶜ = (A ∪ B)ᶜ := by
      rw [Finset.union_comm]
    rw [hXsame] at hXD
    have hXinter : (A ∪ B)ᶜ ⊆ C ∩ D :=
      Finset.subset_inter hXC hXD
    have hOutsideCard : (A ∪ B)ᶜ.card = 3 := by
      have hUnionCard : (A ∪ B).card = 7 := by
        have hcard := Finset.card_union_add_card_inter A B
        rw [hA, hB, hABone] at hcard
        exact by omega
      rw [Finset.card_compl, Fintype.card_fin, hUnionCard]
    have hInterLarge : 3 ≤ (C ∩ D).card := by
      have hle := Finset.card_le_card hXinter
      rw [hOutsideCard] at hle
      exact hle
    have hCD : (C ∪ D).card ≤ 6 := by
      have hcard := Finset.card_union_add_card_inter C D
      rw [hC, hD] at hcard
      exact by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr hCD)))


variable {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- A short link synchronizes the two local partition scalars.  A union link
is a canonical `UnionStep`; a disjoint link goes through the complement of
the left four-set. -/
lemma scalar_eq_of_nearOrDisjoint {T V : Finset (Fin 10)}
    (hP : PartitionProp α β 7) (hTmin : MinimalDetected α T)
    (hVmin : MinimalDetected α V) (hTcard : T.card = 4)
    (hVcard : V.card = 4) (hnear : NearOrDisjoint T V)
    {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) : lamT = lamV := by
  rcases hnear with hdisj | hunion
  · have hTCdet : Detected α Tᶜ :=
      Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
    have hTCcard : Tᶜ.card < 7 := by
      rw [Finset.card_compl, Fintype.card_fin, hTcard]
      exact of_decide_eq_true rfl
    obtain ⟨lamC, hC⟩ := hP Tᶜ hTCcard
    have hminErase : ∀ a ∈ T, ¬ Detected α (T.erase a) :=
      Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin
    have hTlamC : lamT = lamC :=
      Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected
        hTmin.1 hminErase hT hC
    have hVsub : V ⊆ Tᶜ := by
      intro x hxV
      exact Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hxV)
    obtain ⟨σ, hσ⟩ := hVmin.1
    have hVlamC : lamV = lamC := lam_eq_of_subset hVsub hV hC σ hσ
    exact hTlamC.trans hVlamC.symm
  · have hTallowed : T.card < 7 := by
      rw [hTcard]
      exact of_decide_eq_true rfl
    have hVallowed : V.card < 7 := by
      rw [hVcard]
      exact of_decide_eq_true rfl
    have hstep : UnionStep α 7 T V :=
      ⟨hTallowed, hVallowed, hTmin.1, hVmin.1, lt_of_le_of_lt hunion
        (of_decide_eq_true rfl : 6 < 7)⟩
    exact lam_eq_of_unionStep hP hstep hT hV

/-- Any two inclusion-minimal detected four-sets have the same local scalar,
provided the whole minimal family is concentrated at cardinality four. -/
lemma scalar_eq_of_minimalDetected_card_four {A B : Finset (Fin 10)}
    (hP : PartitionProp α β 7)
    (honly : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card = 4)
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    {lamA lamB : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamB * partSum α B σ) : lamA = lamB := by
  obtain ⟨C, hCmin, hAC, _⟩ :=
    Zpd.PaperM2.MinimalComplement.exists_disjoint_minimalDetected_of_MinimalDetected_even
      (q := 5) hAmin
  obtain ⟨D, hDmin, hBD, _⟩ :=
    Zpd.PaperM2.MinimalComplement.exists_disjoint_minimalDetected_of_MinimalDetected_even
      (q := 5) hBmin
  have hAcard : A.card = 4 := honly A hAmin
  have hBcard : B.card = 4 := honly B hBmin
  have hCcard : C.card = 4 := honly C hCmin
  have hDcard : D.card = 4 := honly D hDmin
  have hCallowed : C.card < 7 := by
    rw [hCcard]
    exact of_decide_eq_true rfl
  have hDallowed : D.card < 7 := by
    rw [hDcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamC, hC⟩ := hP C hCallowed
  obtain ⟨lamD, hD⟩ := hP D hDallowed
  have hAClam : lamA = lamC :=
    scalar_eq_of_nearOrDisjoint hP hAmin hCmin hAcard hCcard
      (Or.inl hAC) hA hC
  have hBDlam : lamB = lamD :=
    scalar_eq_of_nearOrDisjoint hP hBmin hDmin hBcard hDcard
      (Or.inl hBD) hB hD
  rcases nearOrDisjoint_chain_four hAcard hBcard hCcard hDcard hAC hBD with
    hAB | hCB | hAD | hCD
  · exact scalar_eq_of_nearOrDisjoint hP hAmin hBmin hAcard hBcard hAB hA hB
  · have hCBlam : lamC = lamB :=
      scalar_eq_of_nearOrDisjoint hP hCmin hBmin hCcard hBcard hCB hC hB
    exact hAClam.trans hCBlam
  · have hADlam : lamA = lamD :=
      scalar_eq_of_nearOrDisjoint hP hAmin hDmin hAcard hDcard hAD hA hD
    exact hADlam.trans hBDlam.symm
  · have hCDlam : lamC = lamD :=
      scalar_eq_of_nearOrDisjoint hP hCmin hDmin hCcard hDcard hCD hC hD
    exact hAClam.trans (hCDlam.trans hBDlam.symm)

/-- The lower-only case of the depth-four partition property at `q = 5`.
If every inclusion-minimal detected set has four labels, then partition
proportionality at `d = 7` implies global proportionality. -/
theorem exists_smul_of_partitionProp_of_all_minimalDetected_card_four
    (hP : PartitionProp α β 7)
    (honly : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card = 4) :
    ∃ lam : F, β = lam • α := by
  have hcover : SingletonCover 10 (min (7 - 1) 10) :=
    singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  have hu : min (7 - 1) 10 < 7 := of_decide_eq_true rfl
  by_cases hsome : ∃ T : Finset (Fin 10), MinimalDetected α T
  · obtain ⟨A, hAmin⟩ := hsome
    have hAcard : A.card = 4 := honly A hAmin
    have hAallowed : A.card < 7 := by
      rw [hAcard]
      exact of_decide_eq_true rfl
    obtain ⟨lamA, hA⟩ := hP A hAallowed
    apply exists_smul_of_uniformDetectedScalar hcover hu hP lamA
    intro U hUcard hUdet
    obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
    have hTcard : T.card = 4 := honly T hTmin
    have hTallowed : T.card < 7 := by
      rw [hTcard]
      exact of_decide_eq_true rfl
    obtain ⟨lamT, hT⟩ := hP T hTallowed
    obtain ⟨lamU, hU⟩ := hP U hUcard
    obtain ⟨σ, hσ⟩ := hTmin.1
    have hTUlam : lamT = lamU := lam_eq_of_subset hTU hT hU σ hσ
    have hTAlam : lamT = lamA :=
      scalar_eq_of_minimalDetected_card_four hP honly hTmin hAmin hT hA
    have hUAlam : lamU = lamA := hTUlam.symm.trans hTAlam
    intro τ
    rw [hU τ, hUAlam]
  · apply exists_smul_of_uniformDetectedScalar hcover hu hP 0
    intro U _hUcard hUdet
    obtain ⟨T, _hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
    exact (hsome ⟨T, hTmin⟩).elim


/-- The other extreme at `q = 5`: if the depth-four kernel vector has no
inclusion-minimal detected four-set, it actually lies in the top stratum and
is therefore middle-connected by the canonical top-cube expansion theorem. -/
theorem exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
    (hP : PartitionProp α β 7)
    (hK : Zpd.PaperM2.CubeFiltrationKernel.LowMarginKernel α 4)
    (hno : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card ≠ 4) :
    ∃ lam : F, β = lam • α := by
  have hsmall : ∀ U : Finset (Fin (2 * 5)), U.card < 5 → ¬ Detected α U := by
    intro U hUcard hUdet
    obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
    have hTle : T.card ≤ 5 :=
      Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
        (q := 5) hTmin
    have hTlt : T.card < 5 :=
      lt_of_le_of_lt (Finset.card_le_card hTU) hUcard
    have hTnotSmall : ¬ T.card < 4 := by
      intro hTsmall
      obtain ⟨σ, hσ⟩ := hTmin.1
      exact hσ (hK T hTsmall σ)
    have hTeq : T.card = 4 := by omega
    exact hno T hTmin hTeq
  have hmid : MiddleConnected α 5 (5 + 1) :=
    Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt hsmall
  have hactive : ActiveConnected α (5 + 1) :=
    activeConnected_of_middleConnected_even (q := 5)
      (of_decide_eq_true rfl) hmid
  have hcover : SingletonCover 10 (min (7 - 1) 10) :=
    singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  have hu : min (7 - 1) 10 < 7 := of_decide_eq_true rfl
  have hmin : min (7 - 1) 10 = 5 + 1 := of_decide_eq_true rfl
  have hcover' : SingletonCover 10 (5 + 1) := by
    rw [← hmin]
    exact hcover
  have hu' : 5 + 1 < 7 := of_decide_eq_true rfl
  exact exists_smul_of_activeConnected hu' hcover' hactive hP

end Zpd.PaperM2.DepthFourLower
