import Research.Zpd.PaperNullstellensatzM2TargetFourUnsaturatedCoefficient
import Research.Zpd.PaperNullstellensatzM2TwoProfileFiveScalar

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# One-profile common-word coefficients and a sharp parity obstruction

The self-dual five-blocks `B,D` in the target-four configuration carry scalars
zero and `lamC`.  Consequently a common word with a genuinely new pointwise
ratio has one odd gap on each of these blocks, in addition to the four-set and
third-profile partner conditions recorded in P152.

The second part upgrades the explicit three-candidate one-profile incidence
obstruction.  Three pairwise two-or-three-separated candidates have concrete
endpoint-parity words, isolate themselves and their complements, and satisfy
all six coefficient-forced odd-gap equations, including the new equations on
`B,D`.  Thus these local coefficient consequences do not bound the number of
new scalar classes by two.  The certificate is not a `PartitionProp` model and
does not refute the source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.OneProfileCoefficient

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
open Zpd.PaperM2.TargetFourUnsaturatedCoefficient
open Zpd.PaperM2.TwoProfileFiveScalar
open Zpd.PaperM2.SupportedParityPath
open Zpd.PaperM2.RunGap

universe u

/-- A nonzero source coefficient with pointwise ratio `lamV` has a nonzero
residual at every other scalar.  This is the pointwise form of the isolation
argument used in P152. -/
theorem residual_ne_zero_of_pointwise_ratio
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    {σ : Equiv.Perm (Fin 10)} {lamV lamW : F}
    (hα : α σ ≠ 0) (hβ : β σ = lamV * α σ) (hne : lamV ≠ lamW) :
    residual α β lamW σ ≠ 0 := by
  change β σ - lamW * α σ ≠ 0
  rw [hβ]
  apply sub_ne_zero.mpr
  intro heq
  exact hne (mul_right_cancel₀ hα heq)

/-- **Strengthened one-profile common-word coefficient data.**

Only one displayed third-profile four-set `E` is required.  The self-dual
assembly supplies the two five-blocks `B,D`.  At a common support word with a
new ratio, `A,C,E` have zero odd gaps, while `B,D` and the explicit P151
third-scalar five-set partner have one odd gap. -/
theorem exists_commonWord_data_of_one_thirdProfile_of_new_five_scalar
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E V : Finset (Fin 10)} {mu lam3 lamV : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ σ, partSum β E σ = lam3 * partSum α E σ)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hlam30 : lam3 ≠ 0) :
    ∃ (B D : Finset (Fin 10)) (lamC : F),
      MinimalDetected α B ∧ B.card = 5 ∧
      (∀ σ, partSum β B σ = 0 * partSum α B σ) ∧
      MinimalDetected α D ∧ D.card = 5 ∧
      (∀ σ, partSum β D σ = lamC * partSum α D σ) ∧
      lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (lam3 ≠ lamC → lamV ≠ 0 → lamV ≠ lamC → lamV ≠ lam3 →
        ∃ σ : Equiv.Perm (Fin 10), α σ ≠ 0 ∧ β σ = lamV * α σ ∧
          (V = parityCover (q := 5) σ 0 ∨ V = parityCover (q := 5) σ 5) ∧
          oddGapCount A σ = 0 ∧ oddGapCount C σ = 0 ∧
          oddGapCount E σ = 0 ∧ oddGapCount B σ = 1 ∧
          oddGapCount D σ = 1 ∧
          oddGapCount (Eᶜ \ (A ∩ C)) σ = 1 ∧
          (A ∩ V).card = 2 ∧ (C ∩ V).card = 2 ∧ (E ∩ V).card = 2) := by
  obtain ⟨B, D, lamC, _hBA, _hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, _hBDcard, _hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig hCminβ hCcard
  obtain ⟨lamC', hlamC', hCmin', hC', hdata⟩ :=
    exists_commonWord_data_of_two_thirdProfiles_of_new_five_scalar
      hP hK hconfig hCminβ hCcard hEmin hEcard hE hEmin hEcard hE
      hVmin hVcard hV hlam30
  have hlamEq : lamC' = lamC := by
    obtain ⟨τ, hτ⟩ := hCmin.1
    exact mul_right_cancel₀ hτ ((hC' τ).symm.trans (hC τ))
  subst lamC'
  refine ⟨B, D, lamC, hBmin, hBcard, hB, hDmin, hDcard, hD,
    hlamC, hCmin, hC, ?_⟩
  intro hlam3C hlamV0 hlamVC hlamV3
  obtain ⟨σ, hα, hβ, hend, hoddA, hoddC, hoddE, _hoddG,
    hoddPE, _hoddPG, hAV, hCV, hEV, _hGV⟩ :=
    hdata hlam3C hlamV0 hlamVC hlamV3
  have hresB : residual α β 0 σ ≠ 0 :=
    residual_ne_zero_of_pointwise_ratio hα hβ hlamV0
  have hresD : residual α β lamC σ ≠ 0 :=
    residual_ne_zero_of_pointwise_ratio hα hβ hlamVC
  have hoddB : oddGapCount B σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hBmin.1 hBcard hB hresB).2
  have hoddD : oddGapCount D σ = 1 :=
    (runCover_eq_and_oddGap_eq_one_of_residual_ne_zero_of_card_five
      hP hDmin.1 hDcard hD hresD).2
  exact ⟨σ, hα, hβ, hend, hoddA, hoddC, hoddE, hoddB, hoddD,
    hoddPE, hAV, hCV, hEV⟩

/-- The local geometric and parity consequences certified below for each of
three candidates.  Endpoint parity supplies isolation of both complementary
five-sets; the six gap equations are the actual residual consequences. -/
def CommonWordParityData (V : Finset (Fin 10)) (σ : Equiv.Perm (Fin 10)) : Prop :=
  (V = parityCover (q := 5) σ 0 ∨ V = parityCover (q := 5) σ 5) ∧
    Isolates V σ ∧ Isolates Vᶜ σ ∧
    oddGapCount canonicalA σ = 0 ∧ oddGapCount canonicalC σ = 0 ∧
    oddGapCount canonicalE σ = 0 ∧ oddGapCount canonicalB σ = 1 ∧
    oddGapCount canonicalD σ = 1 ∧ oddGapCount canonicalPE σ = 1

/-- Convert a recursive list computation into the canonical odd-gap count. -/
theorem oddGapCount_of_list_ofFn {m n : ℕ} {T : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {w : List (Fin m)}
    (hword : List.ofFn σ = w) (hcount : oddRunCount T w 0 = n) :
    oddGapCount T σ = n := by
  rw [← oddRunCount_ofFn, hword]
  exact hcount

attribute [-instance] Classical.propDecidable

/-- First explicit word, written as a product of disjoint cycles.  Its word is
`[2,1,0,4,6,3,9,5,8,7]`. -/
def oneProfileWordV : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 2] * List.formPerm [3, 4, 6, 9, 7, 5]

/-- Second explicit word, with word `[3,1,5,4,0,6,9,2,8,7]`. -/
def oneProfileWordW : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 3, 4] * List.formPerm [2, 5, 6, 9, 7]

/-- Third explicit word, with word `[1,2,0,4,6,3,9,5,7,8]`. -/
def oneProfileWordZ : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 1, 2] * List.formPerm [3, 4, 6, 9, 8, 7, 5]

theorem list_ofFn_oneProfileWordV :
    List.ofFn oneProfileWordV = [2, 1, 0, 4, 6, 3, 9, 5, 8, 7] := by
  exact of_decide_eq_true rfl

theorem list_ofFn_oneProfileWordW :
    List.ofFn oneProfileWordW = [3, 1, 5, 4, 0, 6, 9, 2, 8, 7] := by
  exact of_decide_eq_true rfl

theorem list_ofFn_oneProfileWordZ :
    List.ofFn oneProfileWordZ = [1, 2, 0, 4, 6, 3, 9, 5, 7, 8] := by
  exact of_decide_eq_true rfl

/-- Kernel-checked six-gap certificate for the first word. -/
theorem gaps_oneProfileWordV :
    oddGapCount canonicalA oneProfileWordV = 0 ∧
    oddGapCount canonicalC oneProfileWordV = 0 ∧
    oddGapCount canonicalE oneProfileWordV = 0 ∧
    oddGapCount canonicalB oneProfileWordV = 1 ∧
    oddGapCount canonicalD oneProfileWordV = 1 ∧
    oddGapCount canonicalPE oneProfileWordV = 1 := by
  have hA := oddGapCount_of_list_ofFn (T := canonicalA) (n := 0)
    list_ofFn_oneProfileWordV (of_decide_eq_true rfl)
  have hC := oddGapCount_of_list_ofFn (T := canonicalC) (n := 0)
    list_ofFn_oneProfileWordV (of_decide_eq_true rfl)
  have hE := oddGapCount_of_list_ofFn (T := canonicalE) (n := 0)
    list_ofFn_oneProfileWordV (of_decide_eq_true rfl)
  have hB := oddGapCount_of_list_ofFn (T := canonicalB) (n := 1)
    list_ofFn_oneProfileWordV (of_decide_eq_true rfl)
  have hD := oddGapCount_of_list_ofFn (T := canonicalD) (n := 1)
    list_ofFn_oneProfileWordV (of_decide_eq_true rfl)
  have hPE := oddGapCount_of_list_ofFn (T := canonicalPE) (n := 1)
    list_ofFn_oneProfileWordV (of_decide_eq_true rfl)
  exact ⟨hA, hC, hE, hB, hD, hPE⟩

/-- Kernel-checked six-gap certificate for the second word. -/
theorem gaps_oneProfileWordW :
    oddGapCount canonicalA oneProfileWordW = 0 ∧
    oddGapCount canonicalC oneProfileWordW = 0 ∧
    oddGapCount canonicalE oneProfileWordW = 0 ∧
    oddGapCount canonicalB oneProfileWordW = 1 ∧
    oddGapCount canonicalD oneProfileWordW = 1 ∧
    oddGapCount canonicalPE oneProfileWordW = 1 := by
  have hA := oddGapCount_of_list_ofFn (T := canonicalA) (n := 0)
    list_ofFn_oneProfileWordW (of_decide_eq_true rfl)
  have hC := oddGapCount_of_list_ofFn (T := canonicalC) (n := 0)
    list_ofFn_oneProfileWordW (of_decide_eq_true rfl)
  have hE := oddGapCount_of_list_ofFn (T := canonicalE) (n := 0)
    list_ofFn_oneProfileWordW (of_decide_eq_true rfl)
  have hB := oddGapCount_of_list_ofFn (T := canonicalB) (n := 1)
    list_ofFn_oneProfileWordW (of_decide_eq_true rfl)
  have hD := oddGapCount_of_list_ofFn (T := canonicalD) (n := 1)
    list_ofFn_oneProfileWordW (of_decide_eq_true rfl)
  have hPE := oddGapCount_of_list_ofFn (T := canonicalPE) (n := 1)
    list_ofFn_oneProfileWordW (of_decide_eq_true rfl)
  exact ⟨hA, hC, hE, hB, hD, hPE⟩

/-- Kernel-checked six-gap certificate for the third word. -/
theorem gaps_oneProfileWordZ :
    oddGapCount canonicalA oneProfileWordZ = 0 ∧
    oddGapCount canonicalC oneProfileWordZ = 0 ∧
    oddGapCount canonicalE oneProfileWordZ = 0 ∧
    oddGapCount canonicalB oneProfileWordZ = 1 ∧
    oddGapCount canonicalD oneProfileWordZ = 1 ∧
    oddGapCount canonicalPE oneProfileWordZ = 1 := by
  have hA := oddGapCount_of_list_ofFn (T := canonicalA) (n := 0)
    list_ofFn_oneProfileWordZ (of_decide_eq_true rfl)
  have hC := oddGapCount_of_list_ofFn (T := canonicalC) (n := 0)
    list_ofFn_oneProfileWordZ (of_decide_eq_true rfl)
  have hE := oddGapCount_of_list_ofFn (T := canonicalE) (n := 0)
    list_ofFn_oneProfileWordZ (of_decide_eq_true rfl)
  have hB := oddGapCount_of_list_ofFn (T := canonicalB) (n := 1)
    list_ofFn_oneProfileWordZ (of_decide_eq_true rfl)
  have hD := oddGapCount_of_list_ofFn (T := canonicalD) (n := 1)
    list_ofFn_oneProfileWordZ (of_decide_eq_true rfl)
  have hPE := oddGapCount_of_list_ofFn (T := canonicalPE) (n := 1)
    list_ofFn_oneProfileWordZ (of_decide_eq_true rfl)
  exact ⟨hA, hC, hE, hB, hD, hPE⟩

/-- The first candidate and its complement isolate the first explicit word. -/
theorem commonWordParityData_V :
    CommonWordParityData {1, 3, 4, 5, 7} oneProfileWordV := by
  have hend : ({1, 3, 4, 5, 7} : Finset (Fin 10)) =
      parityCover (q := 5) oneProfileWordV 5 := by
    exact of_decide_eq_true rfl
  have hVisol : Isolates ({1, 3, 4, 5, 7} : Finset (Fin 10)) oneProfileWordV := by
    rw [hend]
    exact isolates_parityCover (q := 5) oneProfileWordV 5
  have hVCisol : Isolates ({1, 3, 4, 5, 7} : Finset (Fin 10))ᶜ oneProfileWordV := by
    rw [hend, parityCover_baseOdd, baseOdd_compl, ← parityCover_zero (q := 5)]
    exact isolates_parityCover (q := 5) oneProfileWordV 0
  obtain ⟨hA, hC, hE, hB, hD, hPE⟩ := gaps_oneProfileWordV
  exact ⟨Or.inr hend, hVisol, hVCisol, hA, hC, hE, hB, hD, hPE⟩

/-- The second candidate and its complement isolate the second explicit word. -/
theorem commonWordParityData_W :
    CommonWordParityData {1, 2, 4, 6, 7} oneProfileWordW := by
  have hend : ({1, 2, 4, 6, 7} : Finset (Fin 10)) =
      parityCover (q := 5) oneProfileWordW 5 := by
    exact of_decide_eq_true rfl
  have hWisol : Isolates ({1, 2, 4, 6, 7} : Finset (Fin 10)) oneProfileWordW := by
    rw [hend]
    exact isolates_parityCover (q := 5) oneProfileWordW 5
  have hWCisol : Isolates ({1, 2, 4, 6, 7} : Finset (Fin 10))ᶜ oneProfileWordW := by
    rw [hend, parityCover_baseOdd, baseOdd_compl, ← parityCover_zero (q := 5)]
    exact isolates_parityCover (q := 5) oneProfileWordW 0
  obtain ⟨hA, hC, hE, hB, hD, hPE⟩ := gaps_oneProfileWordW
  exact ⟨Or.inr hend, hWisol, hWCisol, hA, hC, hE, hB, hD, hPE⟩

/-- The third candidate and its complement isolate the third explicit word. -/
theorem commonWordParityData_Z :
    CommonWordParityData {2, 3, 4, 5, 8} oneProfileWordZ := by
  have hend : ({2, 3, 4, 5, 8} : Finset (Fin 10)) =
      parityCover (q := 5) oneProfileWordZ 5 := by
    exact of_decide_eq_true rfl
  have hZisol : Isolates ({2, 3, 4, 5, 8} : Finset (Fin 10)) oneProfileWordZ := by
    rw [hend]
    exact isolates_parityCover (q := 5) oneProfileWordZ 5
  have hZCisol : Isolates ({2, 3, 4, 5, 8} : Finset (Fin 10))ᶜ oneProfileWordZ := by
    rw [hend, parityCover_baseOdd, baseOdd_compl, ← parityCover_zero (q := 5)]
    exact isolates_parityCover (q := 5) oneProfileWordZ 0
  obtain ⟨hA, hC, hE, hB, hD, hPE⟩ := gaps_oneProfileWordZ
  exact ⟨Or.inr hend, hZisol, hZCisol, hA, hC, hE, hB, hD, hPE⟩

/-- **Sharp one-profile coefficient-parity obstruction.**  The three explicit
candidates from P152 remain pairwise two-or-three separated after adjoining
all common-word parity and isolation consequences proved above.  In
particular, these local data cannot prove that at most two new five-set scalar
classes occur.  This is a finite local obstruction, not a global coefficient
or `PartitionProp` counterexample. -/
theorem canonical_one_profile_three_candidate_coefficient_parity_obstruction :
    let V : Finset (Fin 10) := {1, 3, 4, 5, 7}
    let W : Finset (Fin 10) := {1, 2, 4, 6, 7}
    let Z : Finset (Fin 10) := {2, 3, 4, 5, 8}
    TargetFourGeometry canonicalA canonicalB canonicalC canonicalD ∧
    ThirdProfile canonicalA canonicalB canonicalC canonicalD canonicalE ∧
    CanonicalOneProfileCandidate V ∧ CanonicalOneProfileCandidate W ∧
    CanonicalOneProfileCandidate Z ∧
    SeparatedFive V W ∧ SeparatedFive V Z ∧ SeparatedFive W Z ∧
    ∃ σV σW σZ : Equiv.Perm (Fin 10),
      CommonWordParityData V σV ∧ CommonWordParityData W σW ∧
        CommonWordParityData Z σZ := by
  have hbase := canonical_one_profile_three_candidate_obstruction
  dsimp only at hbase ⊢
  rcases hbase with ⟨hgeom, hE, hV, hW, hZ, hVW, hVZ, hWZ⟩
  exact ⟨hgeom, hE, hV, hW, hZ, hVW, hVZ, hWZ,
    oneProfileWordV, oneProfileWordW, oneProfileWordZ,
    commonWordParityData_V, commonWordParityData_W, commonWordParityData_Z⟩

end Zpd.PaperM2.OneProfileCoefficient

-- Restore ordinary classical computation for downstream modules.
attribute [instance] Classical.propDecidable
