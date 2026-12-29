import Research.Zpd.PaperNullstellensatzM2TargetFourThirdScalar

/-
Arithmetic facts are isolated in named steps with an explicit terminal `done`.
-/
set_option linter.unusedTactic false

/-!
# Exact arbitrary-label geometry of the third scalar class at `(7,10)`

P149 proves that all source-minimal detected four-sets outside the zero and
distinguished nonzero scalar classes carry one common scalar.  This module
sharpens the underlying label geometry.  In the self-dual four/five-block
configuration, put

* `P = A \ (C ∪ D)` and `Q = C \ (A ∪ B)`, the two private singletons;
* `R = (A ∪ C)ᶜ`, the three-label outer region.

Every third-profile four-set is `P ∪ Q ∪ (R.erase r)` for some `r ∈ R`.
Consequently at most three label sets, hence at most three source-minimal
four-sets, can carry the third scalar.  This is an unconditional finite
geometric theorem, not an exclusion of the two remaining scalar classes.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourThirdGeometry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourThirdScalar

/-- The unique private label on the left four-set. -/
def privateLeft (A C D : Finset (Fin 10)) : Finset (Fin 10) := A \ (C ∪ D)

/-- The unique private label on the right four-set. -/
def privateRight (A B C : Finset (Fin 10)) : Finset (Fin 10) := C \ (A ∪ B)

/-- The three labels outside the two distinguished four-sets. -/
def outerRegion (A C : Finset (Fin 10)) : Finset (Fin 10) := (A ∪ C)ᶜ

/-- The four intersection equations forced on a four-set carrying a scalar
outside the zero and distinguished nonzero classes. -/
def ThirdClassProfile (A B C D E : Finset (Fin 10)) : Prop :=
  E.card = 4 ∧ (A ∩ E).card = 1 ∧ (B ∩ E).card = 2 ∧
    (C ∩ E).card = 1 ∧ (D ∩ E).card = 2

/-- The three explicit candidate sets obtained by omitting one outer label. -/
def thirdClassCandidateImage (A B C D : Finset (Fin 10)) :
    Finset (Finset (Fin 10)) :=
  (outerRegion A C).image (fun r =>
    privateLeft A C D ∪ privateRight A B C ∪ (outerRegion A C).erase r)

/-- The outer region has exactly three labels in the self-dual geometry. -/
lemma card_outerRegion {A C : Finset (Fin 10)}
    (hAcard : A.card = 4) (hCcard : C.card = 4)
    (hAC : (A ∩ C).card = 1) : (outerRegion A C).card = 3 := by
  have hunion : (A ∪ C).card = 7 := by
    have hc := Finset.card_union_add_card_inter A C
    rw [hAcard, hCcard, hAC] at hc
    have hfinal : (A ∪ C).card = 7 := by omega; done
    exact hfinal
  unfold outerRegion
  rw [Finset.card_compl, Fintype.card_fin, hunion]

/-- **Exact third-profile normal form.**  The two private singletons occur in
`E`; the other two elements are the outer region with one label omitted. -/
theorem exists_outer_erase_of_thirdClassProfile
    {A B C D E : Finset (Fin 10)}
    (hAcard : A.card = 4) (hCcard : C.card = 4)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hAD : (A ∩ D).card = 2) (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ)
    (hE : ThirdClassProfile A B C D E) :
    ∃ r ∈ outerRegion A C,
      E = privateLeft A C D ∪ privateRight A B C ∪ (outerRegion A C).erase r := by
  obtain ⟨hEcard, hAE, hBE, hCE, hDE⟩ := hE
  have hPcard : (privateLeft A C D).card = 1 := by
    unfold privateLeft
    exact card_private_left_eq_one hAcard hAC hAD hDC
  have hQcard : (privateRight A B C).card = 1 := by
    unfold privateRight
    exact card_private_right_eq_one hCcard hAC hCB hBA
  obtain ⟨hPE, hQE⟩ := card_private_inter_eq_one hBA hDC hBD hEcard
    hPcard hQcard hAE hBE hCE hDE
  have hPsub : privateLeft A C D ⊆ E := subset_of_card_inter_eq hPcard hPE
  have hQsub : privateRight A B C ⊆ E := subset_of_card_inter_eq hQcard hQE
  have hPAE : privateLeft A C D = A ∩ E := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hPsub hx⟩
    · rw [hPcard, hAE]
  have hQCE : privateRight A B C = C ∩ E := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hQsub hx⟩
    · rw [hQcard, hCE]
  have hdecomp : E = privateLeft A C D ∪ privateRight A B C ∪
      (E ∩ outerRegion A C) := by
    apply Finset.Subset.antisymm
    · intro x hxE
      by_cases hxAC : x ∈ A ∪ C
      · rcases Finset.mem_union.mp hxAC with hxA | hxC
        · have hxP : x ∈ privateLeft A C D := by
            rw [hPAE]
            exact Finset.mem_inter.mpr ⟨hxA, hxE⟩
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxP)))
        · have hxQ : x ∈ privateRight A B C := by
            rw [hQCE]
            exact Finset.mem_inter.mpr ⟨hxC, hxE⟩
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxQ)))
      · have hxR : x ∈ outerRegion A C := by
          exact Finset.mem_compl.mpr hxAC
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxE, hxR⟩))
    · intro x hx
      rcases Finset.mem_union.mp hx with hxPQ | hxER
      · rcases Finset.mem_union.mp hxPQ with hxP | hxQ
        · exact hPsub hxP
        · exact hQsub hxQ
      · exact (Finset.mem_inter.mp hxER).1
  have hPQ : Disjoint (privateLeft A C D) (privateRight A B C) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    have hxC : x ∈ C := (Finset.mem_sdiff.mp hxQ).1
    have hxNotC : x ∉ C := by
      intro h
      exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_union.mpr (Or.inl h))
    exact hxNotC hxC
  have hPQR : Disjoint (privateLeft A C D ∪ privateRight A B C)
      (E ∩ outerRegion A C) := by
    apply Finset.disjoint_left.mpr
    intro x hxPQ hxER
    have hxR := (Finset.mem_inter.mp hxER).2
    have hxAC : x ∈ A ∪ C := by
      rcases Finset.mem_union.mp hxPQ with hxP | hxQ
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hxP).1)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hxQ).1)
    exact (Finset.mem_compl.mp hxR) hxAC
  have hScard : (E ∩ outerRegion A C).card = 2 := by
    have hc := congrArg Finset.card hdecomp
    rw [Finset.card_union_of_disjoint hPQR, Finset.card_union_of_disjoint hPQ,
      hPcard, hQcard, hEcard] at hc
    have hfinal : (E ∩ outerRegion A C).card = 2 := by omega; done
    exact hfinal
  have hRcard : (outerRegion A C).card = 3 := card_outerRegion hAcard hCcard hAC
  have hdiffcard : (outerRegion A C \ (E ∩ outerRegion A C)).card = 1 := by
    have hinter : (E ∩ outerRegion A C) ∩ outerRegion A C =
        E ∩ outerRegion A C := Finset.inter_eq_left.mpr Finset.inter_subset_right
    rw [Finset.card_sdiff, hinter, hRcard, hScard]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hdiffcard
  have hrmem : r ∈ outerRegion A C \ (E ∩ outerRegion A C) := by
    rw [hr]
    exact Finset.mem_singleton_self r
  have hrR : r ∈ outerRegion A C := (Finset.mem_sdiff.mp hrmem).1
  have hSeq : E ∩ outerRegion A C = (outerRegion A C).erase r := by
    ext x
    constructor
    · intro hx
      have hxR : x ∈ outerRegion A C := Finset.inter_subset_right hx
      have hxne : x ≠ r := by
        intro hxr
        subst x
        exact (Finset.mem_sdiff.mp hrmem).2 hx
      exact Finset.mem_erase.mpr ⟨hxne, hxR⟩
    · intro hx
      obtain ⟨hxne, hxR⟩ := Finset.mem_erase.mp hx
      by_contra hxnot
      have hxdiff : x ∈ outerRegion A C \ (E ∩ outerRegion A C) :=
        Finset.mem_sdiff.mpr ⟨hxR, hxnot⟩
      rw [hr] at hxdiff
      exact hxne (Finset.mem_singleton.mp hxdiff)
  exact ⟨r, hrR, hdecomp.trans (congrArg (fun S =>
    privateLeft A C D ∪ privateRight A B C ∪ S) hSeq)⟩

/-- Membership form of the exact normal form. -/
theorem mem_thirdClassCandidateImage_of_profile
    {A B C D E : Finset (Fin 10)}
    (hAcard : A.card = 4) (hCcard : C.card = 4)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hAD : (A ∩ D).card = 2) (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ)
    (hE : ThirdClassProfile A B C D E) :
    E ∈ thirdClassCandidateImage A B C D := by
  obtain ⟨r, hr, hEq⟩ := exists_outer_erase_of_thirdClassProfile
    hAcard hCcard hAC hCB hAD hBA hDC hBD hE
  exact Finset.mem_image.mpr ⟨r, hr, hEq.symm⟩

/-- Any family of third-profile sets has at most three members. -/
theorem card_le_three_of_thirdClassProfile
    {A B C D : Finset (Fin 10)} (S : Finset (Finset (Fin 10)))
    (hAcard : A.card = 4) (hCcard : C.card = 4)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hAD : (A ∩ D).card = 2) (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ)
    (hS : ∀ E ∈ S, ThirdClassProfile A B C D E) : S.card ≤ 3 := by
  have hsub : S ⊆ thirdClassCandidateImage A B C D := by
    intro E hE
    exact mem_thirdClassCandidateImage_of_profile hAcard hCcard hAC hCB hAD
      hBA hDC hBD (hS E hE)
  calc
    S.card ≤ (thirdClassCandidateImage A B C D).card := Finset.card_le_card hsub
    _ ≤ (outerRegion A C).card := Finset.card_image_le
    _ = 3 := card_outerRegion hAcard hCcard hAC

universe u

/-- The source-minimal four-sets carrying a nonzero scalar different from the
distinguished scalar `lamC`. -/
noncomputable def thirdScalarFourSets {F : Type u} [Field F]
    (α β : Equiv.Perm (Fin 10) → F) (lamC : F) : Finset (Finset (Fin 10)) :=
  Finset.univ.filter (fun E =>
    MinimalDetected α E ∧ E.card = 4 ∧
      ∃ lamE : F, lamE ≠ 0 ∧ lamE ≠ lamC ∧
        ∀ σ, partSum β E σ = lamE * partSum α E σ)

/-- Every member of the coefficient-level third-scalar family has the exact
third-class intersection profile. -/
theorem thirdClassProfile_of_mem_thirdScalarFourSets
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C D E : Finset (Fin 10)} {lamC : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hAcard : A.card = 4) (hBcard : B.card = 5)
    (hCcard : C.card = 4) (hDcard : D.card = 5)
    (hA : ∀ σ, partSum β A σ = 0 * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamC * partSum α D σ)
    (hEmem : E ∈ thirdScalarFourSets α β lamC) :
    ThirdClassProfile A B C D E := by
  obtain ⟨hEmin, hEcard, lamE, hE0, hEC, hE⟩ :=
    (Finset.mem_filter.mp hEmem).2
  have hAE : (A ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hEmin hnear hA hE
    exact hE0 heq.symm
  have hCE : (C ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hEmin hnear hC hE
    exact hEC heq.symm
  have hEB : (E ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hBmin
      hEcard hBcard hne hE hB
    exact hE0 heq
  have hED : (E ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hDmin
      hEcard hDcard hne hE hD
    exact hEC heq
  have hBE : (B ∩ E).card = 2 := by
    rw [Finset.inter_comm]
    exact hEB
  have hDE : (D ∩ E).card = 2 := by
    rw [Finset.inter_comm]
    exact hED
  exact ⟨hEcard, hAE, hBE, hCE, hDE⟩

/-- **Three-set bound in the self-dual configuration.**  This strengthens
P149's scalar uniqueness by bounding the actual label family as well. -/
theorem card_thirdScalarFourSets_le_three_of_selfDual
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C D : Finset (Fin 10)} {lamC : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hAcard : A.card = 4) (hBcard : B.card = 5)
    (hCcard : C.card = 4) (hDcard : D.card = 5)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hAD : (A ∩ D).card = 2) (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ)
    (hA : ∀ σ, partSum β A σ = 0 * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamC * partSum α D σ) :
    (thirdScalarFourSets α β lamC).card ≤ 3 := by
  apply card_le_three_of_thirdClassProfile (thirdScalarFourSets α β lamC)
    hAcard hCcard hAC hCB hAD hBA hDC hBD
  intro E hE
  exact thirdClassProfile_of_mem_thirdScalarFourSets hP hK hAmin hBmin hCmin
    hDmin hAcard hBcard hCcard hDcard hA hB hC hD hE

/-- **Target-four specialization.**  In the actual normalized `(7,10)`
residual, the third nonzero scalar can occur on at most three source-minimal
four-label sets.  The two scalar classes themselves are not excluded here. -/
theorem exists_thirdScalar_card_bound_of_target_minimalDetected_four
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (thirdScalarFourSets α β lamC).card ≤ 3 := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨B, D, lamC, hBA, hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, _hBDcard, hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hAC : (A ∩ C).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hCcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hCmin hnear hA hC
    exact hlamC heq.symm
  have hCB : (C ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hCmin hBmin
      hCcard hBcard hne hC hB
    exact hlamC heq
  have hAD : (A ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hAmin hDmin
      hAcard hDcard hne hA hD
    exact hlamC heq.symm
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  exact card_thirdScalarFourSets_le_three_of_selfDual hP hK hAmin hBmin hCmin
    hDmin hAcard hBcard hCcard hDcard hAC hCB hAD hBA hDC hBD hA hB hC hD

end Zpd.PaperM2.TargetFourThirdGeometry
