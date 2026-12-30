import Research.Zpd.PaperNullstellensatzM2ThirdScalarClosure
import Research.Zpd.PaperNullstellensatzM2TwoProfileFiveScalarTransport
import Research.Zpd.PaperNullstellensatzM2OneProfileCoefficient

/-!
# P154: simultaneous residual data on third-class complement partners

The main theorem is coefficient-level: three nonzero residual evaluations at
one word give ten exact odd-gap conditions, including the two expanded
complement supports introduced in P153.  It does not assert a finite-word
exclusion or proportionality.
-/

open scoped BigOperators
open Classical

set_option linter.unusedTactic false

namespace Zpd.PaperM2.ThirdComplementCoefficients

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourStratum
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourComplementPartner
open Zpd.PaperM2.TargetFourUnsaturatedCoefficient
open Zpd.PaperM2.ThirdScalarClosure
open Zpd.PaperM2.TwoProfileFiveScalarTransport
open Zpd.PaperM2.RunGap

universe u

/-- **Simultaneous complement-residual data.** In the actual target-four
configuration, let two source-minimal four-sets carry the common third scalar
`lam3`. At one word supporting the residuals at `0`, `lamC`, and `lam3`, both
self-dual five-blocks, both original third-profile partners, and both expanded
complement supports have odd-gap count one, while all four displayed
four-sets have odd-gap count zero.

The three residual nonvanishing assumptions are explicit. They are precisely
what a source-supported ratio outside `{0,lamC,lam3}` supplies. -/
theorem exists_runData_of_two_thirdProfiles
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E G : Finset (Fin 10)} {mu lam3 : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ σ, partSum β E σ = lam3 * partSum α E σ)
    (hGmin : MinimalDetected α G) (hGcard : G.card = 4)
    (hG : ∀ σ, partSum β G σ = lam3 * partSum α G σ)
    (hlam30 : lam3 ≠ 0) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (lam3 ≠ lamC → ∀ {σ : Equiv.Perm (Fin 10)},
        residual α β 0 σ ≠ 0 → residual α β lamC σ ≠ 0 →
        residual α β lam3 σ ≠ 0 →
        oddGapCount A σ = 0 ∧ oddGapCount C σ = 0 ∧
        oddGapCount E σ = 0 ∧ oddGapCount G σ = 0 ∧
        ∃ B D : Finset (Fin 10),
          MinimalDetected α B ∧ B.card = 5 ∧
          (∀ τ, partSum β B τ = 0 * partSum α B τ) ∧
          MinimalDetected α D ∧ D.card = 5 ∧
          (∀ τ, partSum β D τ = lamC * partSum α D τ) ∧
          oddGapCount B σ = 1 ∧ oddGapCount D σ = 1 ∧
          oddGapCount (Eᶜ \ (A ∩ C)) σ = 1 ∧
          oddGapCount (Gᶜ \ (A ∩ C)) σ = 1 ∧
          oddGapCount (E ∪ (A ∩ C)) σ = 1 ∧
          oddGapCount (G ∪ (A ∩ C)) σ = 1) := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨B, D, lamC, _hBA, _hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, _hBDcard, _hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  obtain ⟨lamC', hlamC', hCmin', hC', hpartner⟩ :=
    exists_thirdScalar_complement_partner_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  have hlamEq : lamC' = lamC := by
    obtain ⟨τ, hτ⟩ := hCmin.1
    exact mul_right_cancel₀ hτ ((hC' τ).symm.trans (hC τ))
  subst lamC'
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro hlam3C σ hres0 hresC hres3
  have hA : ∀ τ, partSum β A τ = 0 * partSum α A τ := by
    intro τ
    rw [hAzero τ, zero_mul]
  obtain ⟨hPEmin, hPEcard, _hPEsub, hPE, _hPEunique⟩ :=
    hpartner hEmin hEcard hE hlam30 hlam3C
  obtain ⟨hPGmin, hPGcard, _hPGsub, hPG, _hPGunique⟩ :=
    hpartner hGmin hGcard hG hlam30 hlam3C
  obtain ⟨hHEdet, hHEcard, hHE⟩ := scalar_on_expanded_thirdScalar_partner
    hP hK hPEmin hPEcard hPE
  obtain ⟨hHGdet, hHGcard, hHG⟩ := scalar_on_expanded_thirdScalar_partner
    hP hK hPGmin hPGcard hPG
  have hoddA : oddGapCount A σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hAmin.1 hAcard hA hres0).2
  have hoddC : oddGapCount C σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hCmin.1 hCcard hC hresC).2
  have hoddE : oddGapCount E σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hEmin.1 hEcard hE hres3).2
  have hoddG : oddGapCount G σ = 0 :=
    (Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hGmin.1 hGcard hG hres3).2
  have hoddB : oddGapCount B σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hBmin.1 hBcard hB hres0).2
  have hoddD : oddGapCount D σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hDmin.1 hDcard hD hresC).2
  have hoddPE : oddGapCount (Eᶜ \ (A ∩ C)) σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hPEmin.1 hPEcard hPE hres3).2
  have hoddPG : oddGapCount (Gᶜ \ (A ∩ C)) σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hPGmin.1 hPGcard hPG hres3).2
  have hoddHE : oddGapCount (E ∪ (A ∩ C)) σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hHEdet hHEcard hHE hres3).2
  have hoddHG : oddGapCount (G ∪ (A ∩ C)) σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hHGdet hHGcard hHG hres3).2
  exact ⟨hoddA, hoddC, hoddE, hoddG, B, D, hBmin, hBcard, hB,
    hDmin, hDcard, hD, hoddB, hoddD, hoddPE, hoddPG, hoddHE, hoddHG⟩

/-- The six third-class and complement conditions shared by both explicit
local words below. -/
def ThirdComplementRunData (σ : Equiv.Perm (Fin 10)) : Prop :=
  oddGapCount canonicalE σ = 0 ∧ oddGapCount canonicalG σ = 0 ∧
    oddGapCount canonicalPE σ = 1 ∧ oddGapCount canonicalPG σ = 1 ∧
    oddGapCount (canonicalE ∪ (canonicalA ∩ canonicalC)) σ = 1 ∧
    oddGapCount (canonicalG ∪ (canonicalA ∩ canonicalC)) σ = 1

attribute [-instance] Classical.propDecidable

/-- A word with list `[1,2,4,0,6,3,8,5,9,7]`, used for the ratio-zero
local obstruction. -/
def ratioZeroLocalWord : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 1, 2, 4, 6, 8, 9, 7, 5, 3]

/-- A word with list `[1,0,3,2,4,6,7,8,5,9]`, used for the ratio-`lamC`
local obstruction. -/
def ratioCLocalWord : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 1] * List.formPerm [2, 3] * List.formPerm [5, 6, 7, 8]

theorem list_ofFn_ratioZeroLocalWord :
    List.ofFn ratioZeroLocalWord = [1, 2, 4, 0, 6, 3, 8, 5, 9, 7] := by
  exact of_decide_eq_true rfl

theorem list_ofFn_ratioCLocalWord :
    List.ofFn ratioCLocalWord = [1, 0, 3, 2, 4, 6, 7, 8, 5, 9] := by
  exact of_decide_eq_true rfl

/-- **Ratio-zero scoped obstruction.** The full third-class complement
package is compatible with the additional constraints on the `lamC` blocks.
The zero-scalar four-block has two odd gaps, so these data do not force the
zero residual to vanish. This is a word-level obstruction, not a global
`PartitionProp` model. -/
theorem ratioZero_third_complement_run_obstruction :
    ThirdComplementRunData ratioZeroLocalWord ∧
      oddGapCount canonicalA ratioZeroLocalWord = 2 ∧
      oddGapCount canonicalC ratioZeroLocalWord = 0 ∧
      oddGapCount canonicalB ratioZeroLocalWord = 1 ∧
      oddGapCount canonicalD ratioZeroLocalWord = 1 := by
  have hE := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalE) (n := 0) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hG := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalG) (n := 0) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hPE := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalPE) (n := 1) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hPG := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalPG) (n := 1) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hHE := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalE ∪ (canonicalA ∩ canonicalC)) (n := 1)
    list_ofFn_ratioZeroLocalWord (of_decide_eq_true rfl)
  have hHG := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalG ∪ (canonicalA ∩ canonicalC)) (n := 1)
    list_ofFn_ratioZeroLocalWord (of_decide_eq_true rfl)
  have hA := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalA) (n := 2) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hC := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalC) (n := 0) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hB := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalB) (n := 1) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  have hD := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalD) (n := 1) list_ofFn_ratioZeroLocalWord
    (of_decide_eq_true rfl)
  exact ⟨⟨hE, hG, hPE, hPG, hHE, hHG⟩, hA, hC, hB, hD⟩

/-- **Ratio-`lamC` scoped obstruction.** The complementary one-sided pattern
is also realized: the zero-scalar blocks have their usual zero/one gap counts,
while the distinguished four-block has two odd gaps. -/
theorem ratioC_third_complement_run_obstruction :
    ThirdComplementRunData ratioCLocalWord ∧
      oddGapCount canonicalA ratioCLocalWord = 0 ∧
      oddGapCount canonicalC ratioCLocalWord = 2 ∧
      oddGapCount canonicalB ratioCLocalWord = 1 ∧
      oddGapCount canonicalD ratioCLocalWord = 1 := by
  have hE := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalE) (n := 0) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hG := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalG) (n := 0) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hPE := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalPE) (n := 1) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hPG := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalPG) (n := 1) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hHE := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalE ∪ (canonicalA ∩ canonicalC)) (n := 1)
    list_ofFn_ratioCLocalWord (of_decide_eq_true rfl)
  have hHG := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalG ∪ (canonicalA ∩ canonicalC)) (n := 1)
    list_ofFn_ratioCLocalWord (of_decide_eq_true rfl)
  have hA := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalA) (n := 0) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hC := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalC) (n := 2) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hB := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalB) (n := 1) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  have hD := Zpd.PaperM2.OneProfileCoefficient.oddGapCount_of_list_ofFn
    (T := canonicalD) (n := 1) list_ofFn_ratioCLocalWord
    (of_decide_eq_true rfl)
  exact ⟨⟨hE, hG, hPE, hPG, hHE, hHG⟩, hA, hC, hB, hD⟩

attribute [instance] Classical.propDecidable

end Zpd.PaperM2.ThirdComplementCoefficients
