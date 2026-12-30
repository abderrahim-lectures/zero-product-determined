import Research.Zpd.PaperNullstellensatzM2TargetFourUnsaturatedCoefficientBase

/-
This member-local module removes the inessential zero normalization from the
third-scalar argument and packages the complementary balanced run-cover
certificate. It does not modify any canonical P111--P152 module.
-/

open scoped BigOperators
open Classical

set_option linter.unusedTactic false

namespace Zpd.PaperM2.ThirdScalarClosure

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourComplementPartner
open Zpd.PaperM2.TargetFourUnsaturatedCoefficient
open Zpd.PaperM2.RunGap

universe u

/-- A third-class four-set has the same intersection profile when the two
reference scalar classes are arbitrary, not necessarily zero and nonzero.
Only the two scalar separations are used. -/
theorem thirdProfile_of_scalar_ne_of_general_base
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C D E : Finset (Fin 10)} {lamA lamC lamE : F}
    (hgeom : TargetFourGeometry A B C D)
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hEmin : MinimalDetected α E) (hBcard : B.card = 5) (hDcard : D.card = 5)
    (hEcard : E.card = 4)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamC * partSum α D σ)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hEA : lamE ≠ lamA) (hEC : lamE ≠ lamC) :
    ThirdProfile A B C D E := by
  obtain ⟨hAcard, hCcard, _hAC, _hCB, _hAD, _hBA, _hDC, _hBD⟩ := hgeom
  have hAE : (A ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hEmin hnear hA hE
    exact hEA heq.symm
  have hCE : (C ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hEmin hnear hC hE
    exact hEC heq.symm
  have hEB : (E ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hBmin
      hEcard hBcard hne hE hB
    exact hEA heq
  have hED : (E ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hDmin
      hEcard hDcard hne hE hD
    exact hEC heq
  exact ⟨hEcard, hAE, hCE, hEB, hED⟩

/-- **Arbitrary-base third-scalar uniqueness.** In the self-dual geometry,
any two four-set scalars outside both reference classes coincide. The P149
statement is the specialization `lamA = 0`; no detection or nonzero premise
is hidden in this more general version. -/
theorem scalar_eq_of_thirdClass_geometry_general
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C D E G : Finset (Fin 10)} {lamA lamC lamE lamG : F}
    (hgeom : TargetFourGeometry A B C D)
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hEmin : MinimalDetected α E) (hGmin : MinimalDetected α G)
    (hBcard : B.card = 5) (hDcard : D.card = 5)
    (hEcard : E.card = 4) (hGcard : G.card = 4)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamC * partSum α D σ)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hG : ∀ σ, partSum β G σ = lamG * partSum α G σ)
    (hEA : lamE ≠ lamA) (hEC : lamE ≠ lamC)
    (hGA : lamG ≠ lamA) (hGC : lamG ≠ lamC) : lamE = lamG := by
  have hEprofile : ThirdProfile A B C D E :=
    thirdProfile_of_scalar_ne_of_general_base hP hK hgeom hAmin hBmin hCmin
      hDmin hEmin hBcard hDcard hEcard hA hB hC hD hE hEA hEC
  have hGprofile : ThirdProfile A B C D G :=
    thirdProfile_of_scalar_ne_of_general_base hP hK hgeom hAmin hBmin hCmin
      hDmin hGmin hBcard hDcard hGcard hA hB hC hD hG hGA hGC
  by_contra hscalar
  have hEGone : (E ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hEcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hEmin hGmin hnear hE hG
    exact hscalar heq
  have hEGtwo : 2 ≤ (E ∩ G).card := by
    apply two_le_card_inter_of_third_geometry hgeom.1 hgeom.2.1
      hgeom.2.2.1 hgeom.2.2.2.1 hgeom.2.2.2.2.1 hgeom.2.2.2.2.2.1
      hgeom.2.2.2.2.2.2.1 hgeom.2.2.2.2.2.2.2 hEcard hGcard
    · exact hEprofile.2.1
    · rw [Finset.inter_comm]
      exact hEprofile.2.2.2.1
    · exact hEprofile.2.2.1
    · rw [Finset.inter_comm]
      exact hEprofile.2.2.2.2
    · exact hGprofile.2.1
    · rw [Finset.inter_comm]
      exact hGprofile.2.2.2.1
    · exact hGprofile.2.2.1
    · rw [Finset.inter_comm]
      exact hGprofile.2.2.2.2
  have hfinal : False := by omega; done
  exact hfinal.elim

/-- Two distinct two-element subsets of a three-element set meet in exactly
one label. This elementary cardinality fact avoids any label enumeration. -/
lemma card_inter_eq_one_of_distinct_pairs_in_triple
    {ι : Type*} [DecidableEq ι] {R S T : Finset ι}
    (hR : R.card = 3) (hSsub : S ⊆ R) (hTsub : T ⊆ R)
    (hScard : S.card = 2) (hTcard : T.card = 2) (hST : S ≠ T) :
    (S ∩ T).card = 1 := by
  have hsub : S ∪ T ⊆ R := Finset.union_subset hSsub hTsub
  have hlower : 2 ≤ (S ∪ T).card := by
    rw [← hScard]
    exact Finset.card_le_card Finset.subset_union_left
  have hupper : (S ∪ T).card ≤ 3 := by
    rw [← hR]
    exact Finset.card_le_card hsub
  have hneTwo : (S ∪ T).card ≠ 2 := by
    intro hcard
    have hUS : S ∪ T = S := by
      symm
      apply Finset.eq_of_subset_of_card_le Finset.subset_union_left
      rw [hScard, hcard]
    have hTS : T ⊆ S := by
      rw [← hUS]
      exact Finset.subset_union_right
    have hTS' : T = S := by
      apply Finset.eq_of_subset_of_card_le hTS
      rw [hScard, hTcard]
    exact hST hTS'.symm
  have hunion : (S ∪ T).card = 3 := by omega; done
  have hsum := Finset.card_union_add_card_inter S T
  rw [hScard, hTcard, hunion] at hsum
  have hfinal : (S ∩ T).card = 1 := by omega; done
  exact hfinal

/-- Distinct third profiles meet in exactly three labels. This sharpens the
P149 lower bound `2 ≤ |E ∩ G|` and is purely finite label geometry. -/
theorem card_inter_eq_three_of_two_thirdProfiles
    {A B C D E G : Finset (Fin 10)}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hG : ThirdProfile A B C D G)
    (hEG : E ≠ G) : (E ∩ G).card = 3 := by
  obtain ⟨p, q, hP, hQ, hRE, hEnorm⟩ := thirdProfile_normal_form hgeom hE
  obtain ⟨p', q', hPF, hQF, hRG, hGnorm⟩ := thirdProfile_normal_form hgeom hG
  have hp : p' = p := by
    rw [hP] at hPF
    exact (Finset.singleton_inj.mp hPF).symm
  have hq : q' = q := by
    rw [hQ] at hQF
    exact (Finset.singleton_inj.mp hQF).symm
  subst p'
  subst q'
  have hST : E ∩ (A ∪ C)ᶜ ≠ G ∩ (A ∪ C)ᶜ := by
    intro heq
    apply hEG
    rw [hEnorm, hGnorm, heq]
  have hACunion : (A ∪ C).card = 7 := by
    have hc := Finset.card_union_add_card_inter A C
    rw [hgeom.1, hgeom.2.1, hgeom.2.2.1] at hc
    have hfinal : (A ∪ C).card = 7 := by omega; done
    exact hfinal
  have hR : ((A ∪ C)ᶜ).card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hACunion]
  have houter : ((E ∩ (A ∪ C)ᶜ) ∩ (G ∩ (A ∪ C)ᶜ)).card = 1 :=
    card_inter_eq_one_of_distinct_pairs_in_triple hR
      Finset.inter_subset_right Finset.inter_subset_right hRE hRG hST
  have hinterform : E ∩ G =
      {p, q} ∪ ((E ∩ (A ∪ C)ᶜ) ∩ (G ∩ (A ∪ C)ᶜ)) := by
    rw [hEnorm, hGnorm]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto; done
  have hpR : p ∉ (A ∪ C)ᶜ := by
    intro hpcompl
    have hpP : p ∈ A \ (C ∪ D) := by
      rw [hP]
      exact Finset.mem_singleton_self p
    have hpA : p ∈ A := (Finset.mem_sdiff.mp hpP).1
    exact (Finset.mem_compl.mp hpcompl) (Finset.mem_union.mpr (Or.inl hpA))
  have hqR : q ∉ (A ∪ C)ᶜ := by
    intro hqcompl
    have hqQ : q ∈ C \ (A ∪ B) := by
      rw [hQ]
      exact Finset.mem_singleton_self q
    have hqC : q ∈ C := (Finset.mem_sdiff.mp hqQ).1
    exact (Finset.mem_compl.mp hqcompl) (Finset.mem_union.mpr (Or.inr hqC))
  have hpq : p ≠ q := by
    intro heq
    subst q
    have hpP : p ∈ A \ (C ∪ D) := by
      rw [hP]
      exact Finset.mem_singleton_self p
    have hpQ : p ∈ C \ (A ∪ B) := by
      rw [hQ]
      exact Finset.mem_singleton_self p
    exact (Finset.mem_sdiff.mp hpP).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hpQ).1))
  have hdisj : Disjoint ({p, q} : Finset (Fin 10))
      ((E ∩ (A ∪ C)ᶜ) ∩ (G ∩ (A ∪ C)ᶜ)) := by
    apply Finset.disjoint_left.mpr
    intro x hxpair hxouter
    have hxR : x ∈ (A ∪ C)ᶜ :=
      (Finset.mem_inter.mp (Finset.mem_inter.mp hxouter).1).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
    rcases hxpair with rfl | rfl
    · exact hpR hxR
    · exact hqR hxR
  rw [hinterform, Finset.card_union_of_disjoint hdisj, houter,
    Finset.card_pair hpq]

/-- Two detected, distinct third profiles form one actual middle-level edge:
their four-label sets have union cardinality five. -/
theorem middleStep_of_two_thirdProfiles
    {F : Type u} [Field F] {α : Equiv.Perm (Fin 10) → F}
    {A B C D E G : Finset (Fin 10)}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hG : ThirdProfile A B C D G)
    (hEG : E ≠ G) (hEmin : MinimalDetected α E)
    (hGmin : MinimalDetected α G) : MiddleStep α 4 5 E G := by
  have hinter := card_inter_eq_three_of_two_thirdProfiles hgeom hE hG hEG
  have hunion : (E ∪ G).card = 5 := by
    have hc := Finset.card_union_add_card_inter E G
    rw [hE.1, hG.1, hinter] at hc
    have hfinal : (E ∪ G).card = 5 := by omega; done
    exact hfinal
  refine ⟨hE.1, hG.1, hEmin.1, hGmin.1, ?_⟩
  rw [hunion]

/-- Residual block sums at a translated scalar, written in the form needed by
`scalar_eq_of_thirdClass_geometry_general`. -/
lemma partSum_residual_of_scalar
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    {T : Finset (Fin 10)} {lamT lam : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ) :
    ∀ σ, partSum (residual α β lam) T σ =
      (lamT - lam) * partSum α T σ := by
  intro σ
  rw [partSum_residual, hT σ]
  ring

/-- **Translation-invariant third-scalar uniqueness.** Subtracting any common
multiple of `α` preserves the conclusion and the exact self-dual support
geometry. The four separations are the unshifted scalar separations. -/
theorem scalar_eq_of_thirdClass_geometry_residual
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C D E G : Finset (Fin 10)} {lamA lamC lamE lamG lam : F}
    (hgeom : TargetFourGeometry A B C D)
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hEmin : MinimalDetected α E) (hGmin : MinimalDetected α G)
    (hBcard : B.card = 5) (hDcard : D.card = 5)
    (hEcard : E.card = 4) (hGcard : G.card = 4)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = lamA * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamC * partSum α D σ)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hG : ∀ σ, partSum β G σ = lamG * partSum α G σ)
    (hEA : lamE ≠ lamA) (hEC : lamE ≠ lamC)
    (hGA : lamG ≠ lamA) (hGC : lamG ≠ lamC) : lamE = lamG := by
  have hPres : PartitionProp α (residual α β lam) 7 := partitionProp_residual hP lam
  have hsub : ∀ {x y : F}, x ≠ y → x - lam ≠ y - lam := by
    intro x y hxy heq
    exact hxy (sub_left_inj.mp heq)
  have hmain := scalar_eq_of_thirdClass_geometry_general hPres hK hgeom
    hAmin hBmin hCmin hDmin hEmin hGmin hBcard hDcard hEcard hGcard
    (partSum_residual_of_scalar hA) (partSum_residual_of_scalar hB)
    (partSum_residual_of_scalar hC) (partSum_residual_of_scalar hD)
    (partSum_residual_of_scalar hE) (partSum_residual_of_scalar hG)
    (hsub hEA) (hsub hEC) (hsub hGA) (hsub hGC)
  exact sub_left_inj.mp hmain

/-- Boolean-algebra normal form for the complement of the P151 partner. -/
lemma compl_sdiff_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E X : Finset ι) : (Eᶜ \ X)ᶜ = E ∪ X := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union]
  tauto; done

/-- At the first open boundary, a minimal detected four-set has a detected
six-set complement carrying the same local scalar. -/
theorem scalar_on_compl_of_minimalDetected_four
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7)
    {E : Finset (Fin 10)} {lamE : F}
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ) :
    Detected α Eᶜ ∧ Eᶜ.card = 6 ∧
      ∀ σ, partSum β Eᶜ σ = lamE * partSum α Eᶜ σ := by
  have hCdet : Detected α Eᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hEmin
  have hCcard : Eᶜ.card = 6 := by
    rw [Finset.card_compl, Fintype.card_fin, hEcard]
  have hCallowed : Eᶜ.card < 7 := by
    rw [hCcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamC, hC⟩ := hP Eᶜ hCallowed
  have heq : lamE = lamC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected hEmin.1
      (Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hEmin)
      hE hC
  refine ⟨hCdet, hCcard, ?_⟩
  intro σ
  rw [hC σ, ← heq]

/-- A nonzero residual at the scalar of a minimal detected four-set leaves
exactly two complementary six-set parity alternatives. Neither alternative is
an exclusion: the run-cover lower bound is seven, the parity upper bound is
eight, and the exact identity is `2 * run + oddGap = 16`. -/
theorem runCover_and_oddGap_compl_four_alternatives_of_residual_ne_zero
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7)
    {E : Finset (Fin 10)} {lamE : F} {σ : Equiv.Perm (Fin 10)}
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ τ, partSum β E τ = lamE * partSum α E τ)
    (hσ : residual α β lamE σ ≠ 0) :
    (runCoverBound σ Eᶜ = 7 ∧ oddGapCount Eᶜ σ = 2) ∨
      (runCoverBound σ Eᶜ = 8 ∧ oddGapCount Eᶜ σ = 0) := by
  obtain ⟨hCdet, hCcard, hC⟩ := scalar_on_compl_of_minimalDetected_four
    hP hEmin hEcard hE
  have hlower : 7 ≤ runCoverBound σ Eᶜ :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hCdet hC hσ
  have hupper := runCoverBound_le_parity σ Eᶜ
  rw [hCcard] at hupper
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount σ Eᶜ
  rw [hCcard] at hid
  have hfinal :
      (runCoverBound σ Eᶜ = 7 ∧ oddGapCount Eᶜ σ = 2) ∨
        (runCoverBound σ Eᶜ = 8 ∧ oddGapCount Eᶜ σ = 0) := by
    omega; done
  exact hfinal

/-- At the first open boundary, a minimal detected balanced set and its
complement have the same local scalar. This packages the existing complement
transport with the actual scalar supplied for the complement. -/
theorem scalar_on_compl_of_minimalDetected_five
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {T : Finset (Fin 10)} {lam : F}
    (hTmin : MinimalDetected α T) (hTcard : T.card = 5)
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ) :
    Detected α Tᶜ ∧ Tᶜ.card = 5 ∧
      ∀ σ, partSum β Tᶜ σ = lam * partSum α Tᶜ σ := by
  have hCdet : Detected α Tᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
  have hCcard : Tᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  have hCallowed : Tᶜ.card < 7 := by
    rw [hCcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamC, hC⟩ := hP Tᶜ hCallowed
  have heq : lam = lamC :=
    Zpd.PaperM2.ComplementScalar.scalar_eq_compl_of_depthFour_five
      hK hP hTcard hTmin.1 hCdet hT hC
  refine ⟨hCdet, hCcard, ?_⟩
  intro σ
  rw [hC σ, ← heq]

/-- The complement of a third-scalar partner is an explicit detected five-set
with the same scalar. This extends the third scalar from the four-set `E` and
its P151 partner to the expanded support `E ∪ (A ∩ C)`. -/
theorem scalar_on_expanded_thirdScalar_partner
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A C E : Finset (Fin 10)} {lamE : F}
    (hPEmin : MinimalDetected α (Eᶜ \ (A ∩ C)))
    (hPEcard : (Eᶜ \ (A ∩ C)).card = 5)
    (hPE : ∀ σ, partSum β (Eᶜ \ (A ∩ C)) σ =
      lamE * partSum α (Eᶜ \ (A ∩ C)) σ) :
    Detected α (E ∪ (A ∩ C)) ∧ (E ∪ (A ∩ C)).card = 5 ∧
      ∀ σ, partSum β (E ∪ (A ∩ C)) σ =
        lamE * partSum α (E ∪ (A ∩ C)) σ := by
  obtain ⟨hCdet, hCcard, hC⟩ := scalar_on_compl_of_minimalDetected_five
    hP hK hPEmin hPEcard hPE
  have hset := compl_sdiff_compl E (A ∩ C)
  rw [hset] at hCdet hCcard hC
  exact ⟨hCdet, hCcard, hC⟩

/-- **Two-sided balanced run-cover certificate.** A nonzero residual at the
local scalar of a minimal detected five-set forces run-cover seven and one odd
gap both on the set and on its complement. The complement is detected but is
not asserted to be minimal. -/
theorem runCover_and_oddGap_compl_pair_of_residual_ne_zero
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {T : Finset (Fin 10)} {lam : F} {σ : Equiv.Perm (Fin 10)}
    (hTmin : MinimalDetected α T) (hTcard : T.card = 5)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) :
    (runCoverBound σ T = 7 ∧ oddGapCount T σ = 1) ∧
      (runCoverBound σ Tᶜ = 7 ∧ oddGapCount Tᶜ σ = 1) := by
  obtain ⟨hCdet, hCcard, hC⟩ := scalar_on_compl_of_minimalDetected_five
    hP hK hTmin hTcard hT
  have hmain := runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
    hP hTmin.1 hTcard hT hσ
  have hcomp := runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
    hP hCdet hCcard hC hσ
  exact ⟨hmain, hcomp⟩

/-- The two-sided certificate applies literally to a P151 third-scalar
partner `Eᶜ \ (A ∩ C)`. -/
theorem runCover_and_oddGap_thirdScalar_partner_compl_pair
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A C E : Finset (Fin 10)} {lamE : F} {σ : Equiv.Perm (Fin 10)}
    (hPEmin : MinimalDetected α (Eᶜ \ (A ∩ C)))
    (hPEcard : (Eᶜ \ (A ∩ C)).card = 5)
    (hPE : ∀ τ, partSum β (Eᶜ \ (A ∩ C)) τ =
      lamE * partSum α (Eᶜ \ (A ∩ C)) τ)
    (hσ : residual α β lamE σ ≠ 0) :
    (runCoverBound σ (Eᶜ \ (A ∩ C)) = 7 ∧
      oddGapCount (Eᶜ \ (A ∩ C)) σ = 1) ∧
    (runCoverBound σ (Eᶜ \ (A ∩ C))ᶜ = 7 ∧
      oddGapCount (Eᶜ \ (A ∩ C))ᶜ σ = 1) := by
  exact runCover_and_oddGap_compl_pair_of_residual_ne_zero
    hP hK hPEmin hPEcard hPE hσ

/-- **Third-scalar complement-support package in the actual target-four
configuration.** Every third-class four-set `E` has both a detected six-set
complement and the explicit detected five-set `E ∪ (A ∩ C)`, all carrying its
third scalar. These conclusions use only the original target-four hypotheses;
P151 supplies the minimal partner used internally. -/
theorem exists_thirdScalar_complement_supports_of_target_minimalDetected_four
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      ∀ {E : Finset (Fin 10)} {lamE : F},
        MinimalDetected α E → E.card = 4 →
        (∀ σ, partSum β E σ = lamE * partSum α E σ) →
        lamE ≠ 0 → lamE ≠ lamC →
        (Detected α Eᶜ ∧ Eᶜ.card = 6 ∧
          (∀ σ, partSum β Eᶜ σ = lamE * partSum α Eᶜ σ)) ∧
        (Detected α (E ∪ (A ∩ C)) ∧ (E ∪ (A ∩ C)).card = 5 ∧
          (∀ σ, partSum β (E ∪ (A ∩ C)) σ =
            lamE * partSum α (E ∪ (A ∩ C)) σ)) := by
  obtain ⟨lamC, hlamC, hCmin, hC, hpartner⟩ :=
    exists_thirdScalar_complement_partner_of_target_minimalDetected_four
      hP hK hconfig hCminβ hCcard
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro E lamE hEmin hEcard hE hlamE0 hlamEC
  have hEc := scalar_on_compl_of_minimalDetected_four hP hEmin hEcard hE
  obtain ⟨hPEmin, hPEcard, _hPEsub, hPE, _hPEunique⟩ :=
    hpartner hEmin hEcard hE hlamE0 hlamEC
  have hExpanded := scalar_on_expanded_thirdScalar_partner
    hP hK hPEmin hPEcard hPE
  exact ⟨hEc, hExpanded⟩

end Zpd.PaperM2.ThirdScalarClosure
