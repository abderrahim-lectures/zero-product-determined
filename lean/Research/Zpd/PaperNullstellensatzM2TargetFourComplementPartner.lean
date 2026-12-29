import Research.Zpd.PaperNullstellensatzM2TargetFourFiveScalar

/-
Arithmetic side conditions are proved in named steps.  In particular, no
finite label enumeration is used in the general uniqueness argument below.
-/
set_option linter.unusedTactic false

/-!
# Explicit complement partners of third-class four-sets

P150 controls five-set scalars only when the third four-set class is saturated.
This module supplies a different, unsaturated normal form.  For a single
third-profile four-set `E`, every five-set in its complement having split-two
intersections with `A` and `C` is exactly `Eᶜ \ (A ∩ C)`.

The coefficient theorem combines this finite uniqueness with the canonical
existence of a minimal detected five-set in `Eᶜ`.  The mixed-rank scalar rule
then identifies its scalar with that of `E`.  Thus every third-class four-set
has one explicit minimal detected five-set partner with the same scalar,
without assuming that the third class has two or three representatives.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourComplementPartner

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourStratum
open Zpd.PaperM2.TargetFourFiveScalar

/-- **Uniqueness of a third-profile complement partner.**  If `V` is a
five-set disjoint from the third-profile four-set `E`, and `V` meets both
distinguished four-sets in two labels, then `V` is obtained by deleting the
unique common label of `A` and `C` from the six-set `Eᶜ`.

The proof is cardinal, not enumerative.  If the common label belonged to `V`,
the two split-two equations would leave room for two outer labels.  But `E`
already contains two of the three outer labels, so its complement leaves only
one for `V`. -/
theorem eq_compl_sdiff_inter_of_thirdProfile
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = 10)
    {A B C D E V : Finset ι}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E)
    (hVcard : V.card = 5) (hVE : V ⊆ Eᶜ)
    (hAV : (A ∩ V).card = 2) (hCV : (C ∩ V).card = 2) :
    V = Eᶜ \ (A ∩ C) := by
  have hgeom0 := hgeom
  obtain ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩ := hgeom
  obtain ⟨p, q, hP, hQ, hRE, hEnorm⟩ := thirdProfile_normal_form hgeom0 hE
  obtain ⟨x, hX⟩ := Finset.card_eq_one.mp hAC
  have hxAC : x ∈ A ∩ C := by
    rw [hX]
    exact Finset.mem_singleton_self x
  have hxA : x ∈ A := (Finset.mem_inter.mp hxAC).1
  have hxC : x ∈ C := (Finset.mem_inter.mp hxAC).2
  -- The common label of `A` and `C` cannot occur in a third-profile set.
  have hxE : x ∈ Eᶜ := by
    apply Finset.mem_compl.mpr
    intro hxEmem
    rw [hEnorm] at hxEmem
    rcases Finset.mem_union.mp hxEmem with hxpq | hxouter
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxpq
      rcases hxpq with rfl | rfl
      · have hp : x ∈ A \ (C ∪ D) := by
          rw [hP]
          exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hp).2
          (Finset.mem_union.mpr (Or.inl hxC))
      · have hq : x ∈ C \ (A ∪ B) := by
          rw [hQ]
          exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.mp hq).2
          (Finset.mem_union.mpr (Or.inl hxA))
    · have hxR := (Finset.mem_inter.mp hxouter).2
      exact (Finset.mem_compl.mp hxR)
        (Finset.mem_union.mpr (Or.inl hxA))
  by_cases hxV : x ∈ V
  · exfalso
    have hVA : (V ∩ A).card = 2 := by
      rw [Finset.inter_comm]
      exact hAV
    have hVC : (V ∩ C).card = 2 := by
      rw [Finset.inter_comm]
      exact hCV
    have hinter : (V ∩ A) ∩ (V ∩ C) = V ∩ A ∩ C := by
      ext y
      simp only [Finset.mem_inter]
      constructor
      · intro hy
        exact ⟨⟨hy.1.1, hy.1.2⟩, hy.2.2⟩
      · intro hy
        exact ⟨⟨hy.1.1, hy.1.2⟩, hy.1.1, hy.2⟩
    have hVXC : V ∩ A ∩ C = {x} := by
      rw [Finset.inter_assoc, hX]
      apply Finset.inter_eq_right.mpr
      intro y hy
      rw [Finset.mem_singleton] at hy
      subst y
      exact hxV
    have hACVsum : (V ∩ (A ∪ C)).card + (V ∩ A ∩ C).card = 4 := by
      have hc := Finset.card_union_add_card_inter (V ∩ A) (V ∩ C)
      rw [hVA, hVC, ← Finset.inter_union_distrib_left, hinter] at hc
      exact hc
    have hACV : (V ∩ (A ∪ C)).card = 3 := by
      rw [hVXC, Finset.card_singleton] at hACVsum
      omega; done
    have hRsplit : ((A ∪ C)ᶜ ∩ V).card + (V ∩ (A ∪ C)).card = 5 := by
      have hc := Finset.card_sdiff_add_card_inter V (A ∪ C)
      rw [Finset.sdiff_eq_inter_compl, hVcard] at hc
      rw [Finset.inter_comm]
      exact hc
    have hRVcard : ((A ∪ C)ᶜ ∩ V).card = 2 := by
      rw [hACV] at hRsplit
      omega; done
    have hACunion : (A ∪ C).card = 7 := by
      have hc := Finset.card_union_add_card_inter A C
      rw [hAcard, hCcard, hAC] at hc
      omega; done
    have hRcard : ((A ∪ C)ᶜ).card = 3 := by
      rw [Finset.card_compl, hcard, hACunion]
    have hRE' : ((A ∪ C)ᶜ ∩ E).card = 2 := by
      rw [Finset.inter_comm]
      exact hRE
    have hRdiff : ((A ∪ C)ᶜ \ E).card = 1 := by
      have hc := Finset.card_sdiff_add_card_inter ((A ∪ C)ᶜ) E
      rw [hRcard, hRE'] at hc
      omega; done
    have hsub : (A ∪ C)ᶜ ∩ V ⊆ (A ∪ C)ᶜ \ E := by
      intro y hy
      have hyR := (Finset.mem_inter.mp hy).1
      have hyV := (Finset.mem_inter.mp hy).2
      apply Finset.mem_sdiff.mpr
      refine ⟨hyR, ?_⟩
      intro hyE
      exact (Finset.mem_compl.mp (hVE hyV)) hyE
    have hle : ((A ∪ C)ᶜ ∩ V).card ≤ 1 := by
      rw [← hRdiff]
      exact Finset.card_le_card hsub
    have hnot : ¬ ((A ∪ C)ᶜ ∩ V).card ≤ 1 := by
      rw [hRVcard]
      omega; done
    exact hnot hle
  · apply Finset.eq_of_subset_of_card_le
    · intro y hyV
      apply Finset.mem_sdiff.mpr
      refine ⟨hVE hyV, ?_⟩
      rw [hX, Finset.mem_singleton]
      intro hyx
      subst y
      exact hxV hyV
    · have htarget : (Eᶜ \ (A ∩ C)).card = 5 := by
        rw [hX, Finset.sdiff_singleton_eq_erase,
          Finset.card_erase_of_mem hxE, Finset.card_compl, hcard, hE.1]
      rw [htarget, hVcard]

universe u

/-- **An explicit same-scalar five-set partner for every third-class
four-set.**  In the actual normalized `(7,10)` target-four configuration,
let `E` be source-minimal with a nonzero scalar different from the
distinguished scalar `lamC`.  Then `Eᶜ \ (A ∩ C)` is a source-minimal detected
five-set carrying that same scalar.  Moreover, it is the unique source-minimal
detected five-set contained in `Eᶜ`.

No saturation hypothesis on the third scalar class is used.  The conclusion
is a label and scalar normal form, not an exclusion of the third class or of
any further five-set scalar. -/
theorem exists_thirdScalar_complement_partner_of_target_minimalDetected_four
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
        MinimalDetected α (Eᶜ \ (A ∩ C)) ∧
        (Eᶜ \ (A ∩ C)).card = 5 ∧
        Eᶜ \ (A ∩ C) ⊆ Eᶜ ∧
        (∀ σ, partSum β (Eᶜ \ (A ∩ C)) σ =
          lamE * partSum α (Eᶜ \ (A ∩ C)) σ) ∧
        ∀ {V : Finset (Fin 10)}, MinimalDetected α V → V.card = 5 →
          V ⊆ Eᶜ → V = Eᶜ \ (A ∩ C) := by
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
  have hgeom : TargetFourGeometry A B C D :=
    ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro E lamE hEmin hEcard hE hlamE0 hlamEC
  -- The third-scalar hypotheses give the exact four intersection equations.
  have hAE : (A ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hEmin hnear hA hE
    exact hlamE0 heq.symm
  have hCE : (C ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hEmin hnear hC hE
    exact hlamEC heq.symm
  have hEB : (E ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hBmin
      hEcard hBcard hne hE hB
    exact hlamE0 heq
  have hED : (E ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hDmin
      hEcard hDcard hne hE hD
    exact hlamEC heq
  have hEprofile : ThirdProfile A B C D E := ⟨hEcard, hAE, hCE, hEB, hED⟩
  -- Every minimal five-set in `Eᶜ` has the same scalar as `E`, hence it has
  -- split-two intersections with both distinguished four-sets.
  have hpartner : ∀ {V : Finset (Fin 10)}, MinimalDetected α V →
      V.card = 5 → V ⊆ Eᶜ →
      V = Eᶜ \ (A ∩ C) ∧
        (∀ σ, partSum β V σ = lamE * partSum α V σ) := by
    intro V hVmin hVcard hVE
    have hVallowed : V.card < 7 := by
      rw [hVcard]
      exact of_decide_eq_true rfl
    obtain ⟨lamV, hV⟩ := hP V hVallowed
    have hEVdisj : Disjoint E V := by
      apply Finset.disjoint_left.mpr
      intro x hxE hxV
      exact (Finset.mem_compl.mp (hVE hxV)) hxE
    have hEVcard : (E ∩ V).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hEVdisj, Finset.card_empty]
    have hEVne : (E ∩ V).card ≠ 2 := by
      rw [hEVcard]
      exact of_decide_eq_true rfl
    have hlamEV : lamE = lamV := scalar_eq_of_card_inter_ne_two
      hP hEmin hVmin hEcard hVcard hEVne hE hV
    have hlamV0 : lamV ≠ 0 := hlamEV ▸ hlamE0
    have hlamVC : lamV ≠ lamC := hlamEV ▸ hlamEC
    have hAV : (A ∩ V).card = 2 := by
      by_contra hne
      have heq := scalar_eq_of_card_inter_ne_two hP hAmin hVmin
        hAcard hVcard hne hA hV
      exact hlamV0 heq.symm
    have hCV : (C ∩ V).card = 2 := by
      by_contra hne
      have heq := scalar_eq_of_card_inter_ne_two hP hCmin hVmin
        hCcard hVcard hne hC hV
      exact hlamVC heq.symm
    have hVeq : V = Eᶜ \ (A ∩ C) :=
      eq_compl_sdiff_inter_of_thirdProfile (Fintype.card_fin 10)
        hgeom hEprofile hVcard hVE hAV hCV
    have hVscalar : ∀ σ, partSum β V σ = lamE * partSum α V σ := by
      intro σ
      rw [hV σ, ← hlamEV]
    exact ⟨hVeq, hVscalar⟩
  -- Canonical target-four geometry supplies at least one such five-set.
  obtain ⟨V, hVE, hVmin, hVcard⟩ :=
    exists_minimalDetected_card_five_subset_compl_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard hEmin hEcard
  obtain ⟨hVeq, hVscalar⟩ := hpartner hVmin hVcard hVE
  subst V
  refine ⟨hVmin, hVcard, hVE, hVscalar, ?_⟩
  intro W hWmin hWcard hWE
  exact (hpartner hWmin hWcard hWE).1

end Zpd.PaperM2.TargetFourComplementPartner
