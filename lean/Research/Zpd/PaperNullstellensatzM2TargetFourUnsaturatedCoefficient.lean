import Research.Zpd.PaperNullstellensatzM2TargetFourUnsaturatedCoefficientBase

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourUnsaturatedCoefficient

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourStratum
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourComplementDescent
open Zpd.PaperM2.TargetFourComplementPartner
open Zpd.PaperM2.SupportedParityPath
open Zpd.PaperM2.RunGap

attribute [-instance] Classical.propDecidable

/-- The complement of the forward even-position cover is the odd-position
cover. -/
lemma baseForward_compl (σ : Equiv.Perm (Fin 10)) :
    (baseForward σ)ᶜ = baseOdd σ := by
  ext x
  simp only [Finset.mem_compl]
  rw [mem_baseForward_symm, mem_baseOdd_symm]
  omega; done

/-- The complement of the odd-position cover is the forward cover. -/
lemma baseOdd_compl (σ : Equiv.Perm (Fin 10)) :
    (baseOdd σ)ᶜ = baseForward σ := by
  rw [← baseForward_compl σ, compl_compl]

/-- Apply a Boolean alternating-word certificate to an actual permutation.
The two explicit lists represent the endpoint parity class `V` and its
complement, respectively. -/
theorem not_goodTwoProfileWord_of_parityEndpoint
    {A C E G PE PG V : Finset (Fin 10)} {left right : List (Fin 10)}
    (hcert : noGoodTwoProfileWord A C E G PE PG left right = true)
    (hleftnodup : left.Nodup) (hrightnodup : right.Nodup)
    (hleftmem : ∀ x, x ∈ left ↔ x ∈ V) (hrightmem : ∀ x, x ∈ right ↔ x ∈ Vᶜ)
    {σ : Equiv.Perm (Fin 10)}
    (hend : V = parityCover (q := 5) σ 0 ∨ V = parityCover (q := 5) σ 5)
    (hA : oddGapCount A σ = 0) (hC : oddGapCount C σ = 0)
    (hE : oddGapCount E σ = 0) (hG : oddGapCount G σ = 0)
    (hPE : oddGapCount PE σ = 1) (hPG : oddGapCount PG σ = 1) : False := by
  have hdecomp := alternate_evenWord_oddWord σ
  have hA' : oddRunCount A (List.ofFn σ) 0 = 0 := by
    rw [oddRunCount_ofFn]
    exact hA
  have hC' : oddRunCount C (List.ofFn σ) 0 = 0 := by
    rw [oddRunCount_ofFn]
    exact hC
  have hE' : oddRunCount E (List.ofFn σ) 0 = 0 := by
    rw [oddRunCount_ofFn]
    exact hE
  have hG' : oddRunCount G (List.ofFn σ) 0 = 0 := by
    rw [oddRunCount_ofFn]
    exact hG
  have hPE' : oddRunCount PE (List.ofFn σ) 0 = 1 := by
    rw [oddRunCount_ofFn]
    exact hPE
  have hPG' : oddRunCount PG (List.ofFn σ) 0 = 1 := by
    rw [oddRunCount_ofFn]
    exact hPG
  rcases hend with hzero | hodd
  · have hxs : (evenWord σ).Perm left := by
      apply perm_of_nodup_of_mem_iff (nodup_evenWord σ) hleftnodup
      intro x
      rw [mem_evenWord, hleftmem x, hzero, parityCover_zero]
    have hys : (oddWord σ).Perm right := by
      apply perm_of_nodup_of_mem_iff (nodup_oddWord σ) hrightnodup
      intro x
      rw [mem_oddWord, hrightmem x, hzero, parityCover_zero, baseForward_compl]
    exact not_goodTwoProfileWord_of_certificate hcert hxs hys
      (Or.inl hdecomp.symm) hA' hC' hE' hG' hPE' hPG'
  · have hxs : (oddWord σ).Perm left := by
      apply perm_of_nodup_of_mem_iff (nodup_oddWord σ) hleftnodup
      intro x
      rw [mem_oddWord, hleftmem x, hodd, parityCover_baseOdd]
    have hys : (evenWord σ).Perm right := by
      apply perm_of_nodup_of_mem_iff (nodup_evenWord σ) hrightnodup
      intro x
      rw [mem_evenWord, hrightmem x, hodd, parityCover_baseOdd, baseOdd_compl]
    exact not_goodTwoProfileWord_of_certificate hcert hxs hys
      (Or.inr hdecomp.symm) hA' hC' hE' hG' hPE' hPG'

/-- The incidence conditions on a two-profile fifth-profile candidate. -/
def TwoProfileCandidate (V : Finset (Fin 10)) : Prop :=
  V.card = 5 ∧ (canonicalA ∩ V).card = 2 ∧ (canonicalC ∩ V).card = 2 ∧
    (canonicalE ∩ V).card = 2 ∧ (canonicalG ∩ V).card = 2

instance decidableTwoProfileCandidate (V : Finset (Fin 10)) :
    Decidable (TwoProfileCandidate V) := by
  unfold TwoProfileCandidate
  infer_instance

/-- The finite two-profile candidate family. -/
def twoProfileCandidates : Finset (Finset (Fin 10)) :=
  Finset.univ.filter TwoProfileCandidate

/-- Exact enumeration of the eight unsaturated survivors. -/
theorem twoProfileCandidates_eq : twoProfileCandidates =
    {{0, 1, 6, 8, 9}, {0, 2, 6, 8, 9}, {0, 3, 4, 8, 9}, {0, 3, 5, 8, 9},
      {2, 3, 4, 5, 7}, {1, 3, 4, 5, 7}, {1, 2, 5, 6, 7}, {1, 2, 4, 6, 7}} :=
  of_decide_eq_true rfl

/-- One direction of the alternating-word list symmetry. -/
theorem mem_alternatingWords_swap_aux {left right : List (Fin 10)} {w : List (Fin 10)} :
    w ∈ alternatingWords left right → w ∈ alternatingWords right left := by
  intro hw
  rw [alternatingWords, List.mem_flatMap] at hw
  obtain ⟨xs, hxs, hw⟩ := hw
  rw [List.mem_flatMap] at hw
  obtain ⟨ys, hys, hw⟩ := hw
  rw [alternatingWords, List.mem_flatMap]
  refine ⟨ys, hys, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨xs, hxs, ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  rcases hw with hw | hw
  · exact Or.inr hw
  · exact Or.inl hw

/-- Swapping the two parity-class lists only swaps the order in which their
words are generated. -/
theorem mem_alternatingWords_swap {left right : List (Fin 10)} {w : List (Fin 10)} :
    w ∈ alternatingWords left right ↔ w ∈ alternatingWords right left := by
  constructor
  · exact mem_alternatingWords_swap_aux
  · exact mem_alternatingWords_swap_aux

/-- The absence certificate is symmetric in the two parity-class lists. -/
theorem noGoodTwoProfileWord_swap_true
    {A C E G PE PG : Finset (Fin 10)} {left right : List (Fin 10)}
    (h : noGoodTwoProfileWord A C E G PE PG left right = true) :
    noGoodTwoProfileWord A C E G PE PG right left = true := by
  apply List.all_eq_true.mpr
  intro w hw
  exact (List.all_eq_true.mp h) w (mem_alternatingWords_swap.mpr hw)

/-- Every candidate supplies its two explicit parity-class lists and the
appropriate kernel-checked certificate. -/
theorem exists_certificate_of_mem_twoProfileCandidates {V : Finset (Fin 10)}
    (hV : V ∈ twoProfileCandidates) :
    ∃ left right : List (Fin 10), left.Nodup ∧ right.Nodup ∧
      (∀ x, x ∈ left ↔ x ∈ V) ∧ (∀ x, x ∈ right ↔ x ∈ Vᶜ) ∧
      noGoodTwoProfileWord canonicalA canonicalC canonicalE canonicalG canonicalPE canonicalPG
        left right = true := by
  rw [twoProfileCandidates_eq] at hV
  simp only [Finset.mem_insert, Finset.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[0, 1, 6, 8, 9], [2, 3, 4, 5, 7], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_01689⟩
  · exact ⟨[0, 2, 6, 8, 9], [1, 3, 4, 5, 7], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_02689⟩
  · exact ⟨[0, 3, 4, 8, 9], [1, 2, 5, 6, 7], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_03489⟩
  · exact ⟨[0, 3, 5, 8, 9], [1, 2, 4, 6, 7], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_03589⟩
  · exact ⟨[2, 3, 4, 5, 7], [0, 1, 6, 8, 9], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_swap_true noGoodTwoProfileWord_01689⟩
  · exact ⟨[1, 3, 4, 5, 7], [0, 2, 6, 8, 9], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_swap_true noGoodTwoProfileWord_02689⟩
  · exact ⟨[1, 2, 5, 6, 7], [0, 3, 4, 8, 9], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_swap_true noGoodTwoProfileWord_03489⟩
  · exact ⟨[1, 2, 4, 6, 7], [0, 3, 5, 8, 9], of_decide_eq_true rfl,
      of_decide_eq_true rfl, of_decide_eq_true rfl, of_decide_eq_true rfl,
      noGoodTwoProfileWord_swap_true noGoodTwoProfileWord_03589⟩

/-- **Canonical two-profile parity obstruction.**  None of the eight
unsaturated incidence survivors has an endpoint-parity word satisfying the
six coefficient-forced odd-gap conditions. -/
theorem false_of_canonical_twoProfileCandidate_of_parityEndpoint
    {V : Finset (Fin 10)} (hV : TwoProfileCandidate V)
    {σ : Equiv.Perm (Fin 10)}
    (hend : V = parityCover (q := 5) σ 0 ∨ V = parityCover (q := 5) σ 5)
    (hA : oddGapCount canonicalA σ = 0) (hC : oddGapCount canonicalC σ = 0)
    (hE : oddGapCount canonicalE σ = 0) (hG : oddGapCount canonicalG σ = 0)
    (hPE : oddGapCount canonicalPE σ = 1) (hPG : oddGapCount canonicalPG σ = 1) :
    False := by
  have hmem : V ∈ twoProfileCandidates := Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩
  obtain ⟨left, right, hleftnodup, hrightnodup, hleftmem, hrightmem, hcert⟩ :=
    exists_certificate_of_mem_twoProfileCandidates hmem
  exact not_goodTwoProfileWord_of_parityEndpoint hcert hleftnodup hrightnodup
    hleftmem hrightmem hend hA hC hE hG hPE hPG


/-- The first displayed partner is the canonical complement formula. -/
theorem canonicalPE_eq : canonicalEᶜ \ (canonicalA ∩ canonicalC) = canonicalPE :=
  of_decide_eq_true rfl

/-- The second displayed partner is the canonical complement formula. -/
theorem canonicalPG_eq : canonicalGᶜ \ (canonicalA ∩ canonicalC) = canonicalPG :=
  of_decide_eq_true rfl

/-- **Canonical coefficient-level two-profile exclusion.**  The general
common-word theorem and the finite parity obstruction compose directly. -/
theorem not_new_five_scalar_of_canonical_two_thirdProfiles
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {T V : Finset (Fin 10)} {mu lam3 lamV : F}
    (hconfig : ZeroFourFiveConfigurationAt α β canonicalA T mu)
    (hCminβ : MinimalDetected β canonicalC) (hCcard : canonicalC.card = 4)
    (hEmin : MinimalDetected α canonicalE) (hEcard : canonicalE.card = 4)
    (hE : ∀ σ, partSum β canonicalE σ = lam3 * partSum α canonicalE σ)
    (hGmin : MinimalDetected α canonicalG) (hGcard : canonicalG.card = 4)
    (hG : ∀ σ, partSum β canonicalG σ = lam3 * partSum α canonicalG σ)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hlam30 : lam3 ≠ 0) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α canonicalC ∧
      (∀ σ, partSum β canonicalC σ = lamC * partSum α canonicalC σ) ∧
      (lam3 ≠ lamC → lamV ≠ 0 → lamV ≠ lamC → lamV ≠ lam3 → False) := by
  obtain ⟨lamC, hlamC, hCmin, hC, hdata⟩ :=
    exists_commonWord_data_of_two_thirdProfiles_of_new_five_scalar
      hP hK hconfig hCminβ hCcard hEmin hEcard hE hGmin hGcard hG
      hVmin hVcard hV hlam30
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro hlam3C hlamV0 hlamVC hlamV3
  obtain ⟨σ, _hασ, _hβσ, hend, hoddA, hoddC, hoddE, hoddG,
    hoddPE, hoddPG, hAV, hCV, hEV, hGV⟩ :=
    hdata hlam3C hlamV0 hlamVC hlamV3
  rw [canonicalPE_eq] at hoddPE
  rw [canonicalPG_eq] at hoddPG
  exact false_of_canonical_twoProfileCandidate_of_parityEndpoint
    ⟨hVcard, hAV, hCV, hEV, hGV⟩ hend hoddA hoddC hoddE hoddG hoddPE hoddPG

end Zpd.PaperM2.TargetFourUnsaturatedCoefficient

-- Restore ordinary classical computation for downstream modules.
attribute [instance] Classical.propDecidable
