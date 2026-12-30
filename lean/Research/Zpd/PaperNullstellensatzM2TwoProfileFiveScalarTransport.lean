import Research.Zpd.PaperNullstellensatzM2TargetFourUnsaturatedCoefficient
import Research.Zpd.PaperNullstellensatzM2TwoProfileFiveScalar

/-!
# Arbitrary-label transport of the two-profile parity obstruction

The finite two-profile certificate uses four canonical label sets.  This module
constructs the missing label permutation from the arbitrary-label coordinate
normal form and transports the common-word parity data.  No coefficient
hypothesis is strengthened: the coefficient input remains the existing
arbitrary-label common-word theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoProfileFiveScalarTransport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourStratum
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourComplementDescent
open Zpd.PaperM2.TargetFourComplementPartner
open Zpd.PaperM2.TargetFourUnsaturatedCoefficient
open Zpd.PaperM2.SupportedParityPath
open Zpd.PaperM2.RunGap

universe u

/-- Intersection cardinalities are preserved by an equivalence acting on both
sets. -/
lemma card_inter_image_relabel {m : ℕ} (ρ : Equiv.Perm (Fin m))
    (S T : Finset (Fin m)) :
    ((S.image ρ) ∩ (T.image ρ)).card = (S ∩ T).card := by
  rw [← Finset.image_inter _ _ ρ.injective,
    Finset.card_image_of_injective _ ρ.injective]

/-- The ordered coordinate list of two distinct third profiles exhausts all ten
labels without repetition. -/
lemma exists_ordered_coordinates_of_two_thirdProfiles
    {A B C D E G : Finset (Fin 10)}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hG : ThirdProfile A B C D G)
    (hEG : E ≠ G) :
    ∃ x a b p c d q r f e : Fin 10,
      A = {x, p} ∪ {a, b} ∧ C = {x, q} ∪ {c, d} ∧
      E = {p, q, r, f} ∧ G = {p, q, r, e} ∧
      ([x, a, b, p, c, d, q, r, f, e] : List (Fin 10)).Nodup := by
  obtain ⟨x, p, q, r, e, f, hX, hP, hQ, hAform, hCform, hRform,
    hEform, hGform, hre, hrf, hef⟩ :=
    Zpd.PaperM2.TwoProfileFiveScalar.exists_twoProfile_coordinates
      hgeom hE hG hEG
  obtain ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩ := hgeom
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hAD
  obtain ⟨c, d, hcd, hU⟩ := Finset.card_eq_two.mp hCB
  have hAform' : A = {x, p} ∪ {a, b} := by
    calc
      A = {x, p} ∪ (A ∩ D) := hAform
      _ = {x, p} ∪ {a, b} := by rw [hS]
  have hCform' : C = {x, q} ∪ {c, d} := by
    calc
      C = {x, q} ∪ (C ∩ B) := hCform
      _ = {x, q} ∪ {c, d} := by rw [hU]
  let L : List (Fin 10) := [x, a, b, p, c, d, q, r, f, e]
  have hLmem : ∀ y, y ∈ L := by
    intro y
    by_cases hy : y ∈ A ∪ C
    · have hy' : y ∈ (({x, p} ∪ {a, b}) ∪ ({x, q} ∪ {c, d}) :
          Finset (Fin 10)) := by
        rw [← hAform', ← hCform']
        exact hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy'
      simp only [L, List.mem_cons, List.mem_singleton]
      tauto <;> done
    · have hycomp : y ∈ (A ∪ C)ᶜ := Finset.mem_compl.mpr hy
      rw [hRform] at hycomp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hycomp
      simp only [L, List.mem_cons, List.mem_singleton]
      tauto <;> done
  have hLto : L.toFinset = Finset.univ := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hLmem y
  have hLcard : L.toFinset.card = L.length := by
    rw [hLto]
    exact Fintype.card_fin 10
  have hLnodup : L.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp hLcard
  refine ⟨x, a, b, p, c, d, q, r, f, e, hAform', hCform', hEform, hGform, ?_⟩
  exact hLnodup

/-- **Explicit arbitrary-label normalization.**  Two distinct third profiles
in the self-dual geometry are simultaneously the images of the canonical four
sets under one permutation of the ten labels. -/
theorem exists_canonical_relabelling_of_two_thirdProfiles
    {A B C D E G : Finset (Fin 10)}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hG : ThirdProfile A B C D G)
    (hEG : E ≠ G) :
    ∃ ρ : Equiv.Perm (Fin 10),
      canonicalA.image ρ = A ∧ canonicalC.image ρ = C ∧
      canonicalE.image ρ = E ∧ canonicalG.image ρ = G := by
  obtain ⟨x, a, b, p, c, d, q, r, f, e, hAform, hCform, hEform, hGform,
    hLnodup⟩ := exists_ordered_coordinates_of_two_thirdProfiles hgeom hE hG hEG
  let L : List (Fin 10) := [x, a, b, p, c, d, q, r, f, e]
  have hLmem : ∀ y, y ∈ L := by
    intro y
    have hLto : L.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hLnodup]
      exact Fintype.card_fin 10
    have hy : y ∈ L.toFinset := by rw [hLto]; exact Finset.mem_univ y
    exact List.mem_toFinset.mp hy
  let ρ : Equiv.Perm (Fin 10) := hLnodup.getEquivOfForallMemList L hLmem
  have hρ0 : ρ 0 = x := rfl
  have hρ1 : ρ 1 = a := rfl
  have hρ2 : ρ 2 = b := rfl
  have hρ3 : ρ 3 = p := rfl
  have hρ4 : ρ 4 = c := rfl
  have hρ5 : ρ 5 = d := rfl
  have hρ6 : ρ 6 = q := rfl
  have hρ7 : ρ 7 = r := rfl
  have hρ8 : ρ 8 = f := rfl
  have hρ9 : ρ 9 = e := rfl
  have hAset : canonicalA.image ρ = {x, a, b, p} := by
    unfold canonicalA
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hρ0, hρ1, hρ2, hρ3]
  have hCset : canonicalC.image ρ = {x, c, d, q} := by
    unfold canonicalC
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hρ0, hρ4, hρ5, hρ6]
  have hEset : canonicalE.image ρ = {p, q, r, f} := by
    unfold canonicalE
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hρ3, hρ6, hρ7, hρ8]
  have hGset : canonicalG.image ρ = {p, q, r, e} := by
    unfold canonicalG
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hρ3, hρ6, hρ7, hρ9]
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · calc
      canonicalA.image ρ = {x, a, b, p} := hAset
      _ = A := by
        rw [hAform]
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        tauto <;> done
  · calc
      canonicalC.image ρ = {x, c, d, q} := hCset
      _ = C := by
        rw [hCform]
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        tauto <;> done
  · exact hEset.trans hEform.symm
  · exact hGset.trans hGform.symm

/-- Parity covers commute with simultaneous relabelling of labels and words. -/
lemma parityCover_image_relabel {q : ℕ} (ρ σ : Equiv.Perm (Fin (2 * q)))
    (k : ℕ) :
    (parityCover σ k).image ρ = parityCover (q := q) (ρ * σ) k := by
  unfold parityCover
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  rfl

/-- Odd-gap counts in the original word equal those of the inverse-relabelled
word on the original label set. -/
lemma oddGapCount_image_relabel {m : ℕ} (ρ σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    oddGapCount (T.image ρ) σ = oddGapCount T (ρ.symm * σ) := by
  have h := Zpd.PaperM2.SeparatorTransport.oddGapCount_relabel ρ (ρ.symm * σ) T
  rw [Zpd.PaperM2.SeparatorTransport.mul_symm_relabel] at h
  exact h

/-- Relabelling the first canonical partner gives its arbitrary-label formula. -/
lemma firstPartner_image_relabel {A C E : Finset (Fin 10)}
    (ρ : Equiv.Perm (Fin 10)) (hA : canonicalA.image ρ = A)
    (hC : canonicalC.image ρ = C) (hE : canonicalE.image ρ = E) :
    canonicalPE.image ρ = Eᶜ \ (A ∩ C) := by
  rw [← canonicalPE_eq, Finset.image_sdiff _ _ ρ.injective,
    Zpd.PaperM2.SeparatorTransport.image_compl_relabel,
    Finset.image_inter _ _ ρ.injective, hA, hC, hE]

/-- Relabelling the second canonical partner gives its arbitrary-label formula. -/
lemma secondPartner_image_relabel {A C G : Finset (Fin 10)}
    (ρ : Equiv.Perm (Fin 10)) (hA : canonicalA.image ρ = A)
    (hC : canonicalC.image ρ = C) (hG : canonicalG.image ρ = G) :
    canonicalPG.image ρ = Gᶜ \ (A ∩ C) := by
  rw [← canonicalPG_eq, Finset.image_sdiff _ _ ρ.injective,
    Zpd.PaperM2.SeparatorTransport.image_compl_relabel,
    Finset.image_inter _ _ ρ.injective, hA, hC, hG]

/-- **Arbitrary-label parity obstruction.**  The canonical finite certificate
applies after the explicit label normalization, including both derived
five-set partners and the endpoint parity cover. -/
theorem false_of_twoThirdProfiles_of_parityEndpoint
    {A B C D E G V : Finset (Fin 10)}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hG : ThirdProfile A B C D G)
    (hEG : E ≠ G) {σ : Equiv.Perm (Fin 10)}
    (hVcard : V.card = 5)
    (hend : V = parityCover (q := 5) σ 0 ∨ V = parityCover (q := 5) σ 5)
    (hoddA : oddGapCount A σ = 0) (hoddC : oddGapCount C σ = 0)
    (hoddE : oddGapCount E σ = 0) (hoddG : oddGapCount G σ = 0)
    (hoddPE : oddGapCount (Eᶜ \ (A ∩ C)) σ = 1)
    (hoddPG : oddGapCount (Gᶜ \ (A ∩ C)) σ = 1)
    (hAV : (A ∩ V).card = 2) (hCV : (C ∩ V).card = 2)
    (hEV : (E ∩ V).card = 2) (hGV : (G ∩ V).card = 2) : False := by
  obtain ⟨ρ, hA, hC, hE, hG⟩ :=
    exists_canonical_relabelling_of_two_thirdProfiles hgeom hE hG hEG
  let τ : Equiv.Perm (Fin 10) := ρ.symm * σ
  let W : Finset (Fin 10) := V.image ρ.symm
  have hAback : A.image ρ.symm = canonicalA := by
    rw [← hA, Zpd.PaperM2.SeparatorTransport.image_image_symm]
  have hCback : C.image ρ.symm = canonicalC := by
    rw [← hC, Zpd.PaperM2.SeparatorTransport.image_image_symm]
  have hEback : E.image ρ.symm = canonicalE := by
    rw [← hE, Zpd.PaperM2.SeparatorTransport.image_image_symm]
  have hGback : G.image ρ.symm = canonicalG := by
    rw [← hG, Zpd.PaperM2.SeparatorTransport.image_image_symm]
  have hWcard : W.card = 5 := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ ρ.symm.injective, hVcard]
  have hoddA' : oddGapCount canonicalA τ = 0 := by
    have h := oddGapCount_image_relabel ρ σ canonicalA
    rw [hA, hoddA] at h
    exact h.symm
  have hoddC' : oddGapCount canonicalC τ = 0 := by
    have h := oddGapCount_image_relabel ρ σ canonicalC
    rw [hC, hoddC] at h
    exact h.symm
  have hoddE' : oddGapCount canonicalE τ = 0 := by
    have h := oddGapCount_image_relabel ρ σ canonicalE
    rw [hE, hoddE] at h
    exact h.symm
  have hoddG' : oddGapCount canonicalG τ = 0 := by
    have h := oddGapCount_image_relabel ρ σ canonicalG
    rw [hG, hoddG] at h
    exact h.symm
  have hoddPE' : oddGapCount canonicalPE τ = 1 := by
    have h := oddGapCount_image_relabel ρ σ canonicalPE
    rw [firstPartner_image_relabel ρ hA hC hE, hoddPE] at h
    exact h.symm
  have hoddPG' : oddGapCount canonicalPG τ = 1 := by
    have h := oddGapCount_image_relabel ρ σ canonicalPG
    rw [secondPartner_image_relabel ρ hA hC hG, hoddPG] at h
    exact h.symm
  have hend' : W = parityCover (q := 5) τ 0 ∨ W = parityCover (q := 5) τ 5 := by
    rcases hend with hend | hend
    · apply Or.inl
      calc
        W = (parityCover (q := 5) σ 0).image ρ.symm :=
          congrArg (fun S : Finset (Fin 10) => S.image ρ.symm) hend
        _ = parityCover (q := 5) τ 0 := parityCover_image_relabel (q := 5) ρ.symm σ 0
    · apply Or.inr
      calc
        W = (parityCover (q := 5) σ 5).image ρ.symm :=
          congrArg (fun S : Finset (Fin 10) => S.image ρ.symm) hend
        _ = parityCover (q := 5) τ 5 := parityCover_image_relabel (q := 5) ρ.symm σ 5
  have hAV' : (canonicalA ∩ W).card = 2 := by
    have h := card_inter_image_relabel ρ.symm A V
    rw [hAback, hAV] at h
    exact h
  have hCV' : (canonicalC ∩ W).card = 2 := by
    have h := card_inter_image_relabel ρ.symm C V
    rw [hCback, hCV] at h
    exact h
  have hEV' : (canonicalE ∩ W).card = 2 := by
    have h := card_inter_image_relabel ρ.symm E V
    rw [hEback, hEV] at h
    exact h
  have hGV' : (canonicalG ∩ W).card = 2 := by
    have h := card_inter_image_relabel ρ.symm G V
    rw [hGback, hGV] at h
    exact h
  exact false_of_canonical_twoProfileCandidate_of_parityEndpoint
    ⟨hWcard, hAV', hCV', hEV', hGV'⟩ hend'
    hoddA' hoddC' hoddE' hoddG' hoddPE' hoddPG'

/-- A partition scalar on a minimal detected set is unique: detection supplies
a nonzero partial sum on which the two scalar equations can be cancelled. -/
lemma partitionScalar_unique_of_minimalDetected
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    {C : Finset (Fin 10)} {lam₀ lam₁ : F}
    (hCmin : MinimalDetected α C)
    (h₀ : ∀ σ, partSum β C σ = lam₀ * partSum α C σ)
    (h₁ : ∀ σ, partSum β C σ = lam₁ * partSum α C σ) : lam₀ = lam₁ := by
  obtain ⟨σ, hσ⟩ := hCmin.1
  have hmul : lam₀ * partSum α C σ = lam₁ * partSum α C σ :=
    (h₀ σ).symm.trans (h₁ σ)
  exact mul_right_cancel₀ hσ hmul

/-- **Arbitrary-label coefficient-level two-profile exclusion.**  This is the
transported form of `not_new_five_scalar_of_canonical_two_thirdProfiles`.
The two third profiles must be distinct; this is the hypothesis that separates
the present result from the still-open one-profile case. -/
theorem not_new_five_scalar_of_two_thirdProfiles
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E G V : Finset (Fin 10)} {mu lam3 lamV : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ σ, partSum β E σ = lam3 * partSum α E σ)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4)
    (hG : ∀ σ, partSum β G σ = lam3 * partSum α G σ)
    (hEG : E ≠ G)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hlam30 : lam3 ≠ 0) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (lam3 ≠ lamC → lamV ≠ 0 → lamV ≠ lamC → lamV ≠ lam3 → False) := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨B, D, lamC, hBA, hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, _hBDcard, hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  obtain ⟨lamC', hlamC', hCmin', hC', hdata⟩ :=
    exists_commonWord_data_of_two_thirdProfiles_of_new_five_scalar
      hP hK hconfig0 hCminβ hCcard hEmin hEcard hE hGmin hGcard hG
      hVmin hVcard hV hlam30
  have hlamCC' : lamC = lamC' :=
    partitionScalar_unique_of_minimalDetected hCmin hC hC'
  subst lamC'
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
  have thirdProfile_of_scalar_ne : ∀ {S : Finset (Fin 10)} {lamS : F},
      MinimalDetected α S → S.card = 4 →
      (∀ σ, partSum β S σ = lamS * partSum α S σ) →
      lamS ≠ 0 → lamS ≠ lamC → ThirdProfile A B C D S := by
    intro S lamS hSmin hScard hS hS0 hSC
    have hAS : (A ∩ S).card = 1 := by
      apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hScard
      intro hnear
      have heq := scalar_eq_of_shortLink hP hK hAmin hSmin hnear hA hS
      exact hS0 heq.symm
    have hCS : (C ∩ S).card = 1 := by
      apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hScard
      intro hnear
      have heq := scalar_eq_of_shortLink hP hK hCmin hSmin hnear hC hS
      exact hSC heq.symm
    have hSB : (S ∩ B).card = 2 := by
      by_contra hne
      have heq := scalar_eq_of_card_inter_ne_two hP hSmin hBmin
        hScard hBcard hne hS hB
      exact hS0 heq
    have hSD : (S ∩ D).card = 2 := by
      by_contra hne
      have heq := scalar_eq_of_card_inter_ne_two hP hSmin hDmin
        hScard hDcard hne hS hD
      exact hSC heq
    exact ⟨hScard, hAS, hCS, hSB, hSD⟩
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro hlam3C hlamV0 hlamVC hlamV3
  have hEprofile : ThirdProfile A B C D E :=
    thirdProfile_of_scalar_ne hEmin hEcard hE hlam30 hlam3C
  have hGprofile : ThirdProfile A B C D G :=
    thirdProfile_of_scalar_ne hGmin hGcard hG hlam30 hlam3C
  obtain ⟨σ, _hασ, _hβσ, hend, hoddA, hoddC, hoddE, hoddG,
    hoddPE, hoddPG, hAV, hCV, hEV, hGV⟩ :=
    hdata hlam3C hlamV0 hlamVC hlamV3
  exact false_of_twoThirdProfiles_of_parityEndpoint hgeom hEprofile hGprofile hEG
    hVcard hend hoddA hoddC hoddE hoddG hoddPE hoddPG hAV hCV hEV hGV

end Zpd.PaperM2.TwoProfileFiveScalarTransport
