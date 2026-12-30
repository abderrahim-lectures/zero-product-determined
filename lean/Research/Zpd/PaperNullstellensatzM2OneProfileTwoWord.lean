import Research.Zpd.PaperNullstellensatzM2OneProfileCoefficient
import Research.Zpd.PaperNullstellensatzM2ThirdScalarClosure

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-!
# P154: two coefficient-ratio words in the one-profile branch

P153 obtains one endpoint-isolating word with the ratio of a genuinely new
five-set scalar.  A source-minimal four-set also has a low-run support word,
where its own residual vanishes and its pointwise ratio is the four-set scalar.
At this second word, every different-scalar block has nonzero residual.  The
resulting run-cover conditions involve both the new five-set and its complement.

The two words cannot have a common isolating partition of cardinality below
seven: common isolation would identify their distinct pointwise ratios.  The
final part of the module checks this enlarged two-word package on the three
explicit one-profile candidates from P153.  These are scoped word-pattern
certificates, not coefficient-vector or `PartitionProp` models.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.OneProfileTwoWord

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
open Zpd.PaperM2.OneProfileCoefficient
open Zpd.PaperM2.ThirdScalarClosure
open Zpd.PaperM2.SupportedParityPath
open Zpd.PaperM2.RunGap

universe u

/-- Two words have no common allowed isolating staircase partition. -/
def NoCommonIsolates (σ τ : Equiv.Perm (Fin 10)) : Prop :=
  ∀ U : Finset (Fin 10), U.card < 7 → ¬ (Isolates U σ ∧ Isolates U τ)

/-- The field-independent run pattern at the second word.  The four-sets `A,E`
have maximal run cover, while the balanced sets `B,V` and their complements
have maximal run cover and one odd gap. -/
def SecondWordRunData (A C E B V : Finset (Fin 10))
    (σ : Equiv.Perm (Fin 10)) : Prop :=
  runCoverBound σ C < 7 ∧
    runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
    runCoverBound σ E = 7 ∧ oddGapCount E σ = 0 ∧
    runCoverBound σ B = 7 ∧ oddGapCount B σ = 1 ∧
    runCoverBound σ Bᶜ = 7 ∧ oddGapCount Bᶜ σ = 1 ∧
    runCoverBound σ V = 7 ∧ oddGapCount V σ = 1 ∧
    runCoverBound σ Vᶜ = 7 ∧ oddGapCount Vᶜ σ = 1

/-- Coefficient-forced data at a low-run word whose pointwise ratio is the
nonzero scalar `lamC`. -/
def SecondRatioWordData {F : Type*} [Field F]
    (α β : Equiv.Perm (Fin 10) → F)
    (A C E B V : Finset (Fin 10)) (lamC : F)
    (σ : Equiv.Perm (Fin 10)) : Prop :=
  α σ ≠ 0 ∧ β σ = lamC * α σ ∧ SecondWordRunData A C E B V σ

/-- Finite common-cover certificate used for kernel-checked word patterns. -/
def NoCommonPositionCover (σ τ : Equiv.Perm (Fin 10)) : Prop :=
  ∀ U : Finset (Fin 10), U.card < 7 →
    ¬ (PositionCover σ U ∧ PositionCover τ U)

/-- The exact local two-word package on the canonical one-profile geometry. -/
def TwoWordLocalData (V : Finset (Fin 10))
    (σ τ : Equiv.Perm (Fin 10)) : Prop :=
  SecondWordRunData canonicalA canonicalC canonicalE canonicalB V σ ∧
    CommonWordParityData V τ ∧ NoCommonIsolates σ τ

/-- Distinct pointwise ratios at two nonzero source coefficients prevent a
common allowed isolation.  This uses the scalar cocycle, not a run-pattern
argument. -/
theorem noCommonIsolates_of_pointwise_ratio_ne
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    {σ τ : Equiv.Perm (Fin 10)} {lamσ lamτ : F}
    (hP : PartitionProp α β 7)
    (hασ : α σ ≠ 0) (hβσ : β σ = lamσ * α σ)
    (hατ : α τ ≠ 0) (hβτ : β τ = lamτ * α τ)
    (hne : lamσ ≠ lamτ) : NoCommonIsolates σ τ := by
  intro U hUcard hcommon
  have hτratio : β τ = lamσ * α τ :=
    Zpd.PaperM2.ScalarCocycle.coeff_eq_of_common_isolates
      hP hUcard hcommon.1 hcommon.2 hασ hβσ
  have hmul : lamτ * α τ = lamσ * α τ := hβτ.symm.trans hτratio
  have heq : lamτ = lamσ := mul_right_cancel₀ hατ hmul
  exact hne heq.symm

/-- A finite position-cover certificate implies the corresponding statement
for canonical staircase isolation. -/
theorem noCommonIsolates_of_noCommonPositionCover
    {σ τ : Equiv.Perm (Fin 10)} (h : NoCommonPositionCover σ τ) :
    NoCommonIsolates σ τ := by
  intro U hU hcommon
  apply h U hU
  exact ⟨(isolates_iff_positionCover (q := 5) (U := U) σ).mp hcommon.1,
    (isolates_iff_positionCover (q := 5) (U := U) τ).mp hcommon.2⟩

/-- The residual value induced by a pointwise ratio, with the scalar gap kept
explicit. -/
theorem residual_eq_of_pointwise_ratio
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    {σ : Equiv.Perm (Fin 10)} {lamV lamW : F}
    (hβ : β σ = lamV * α σ) :
    residual α β lamW σ = (lamV - lamW) * α σ := by
  change β σ - lamW * α σ = (lamV - lamW) * α σ
  rw [hβ, sub_mul]

/-- Construct the second-word package from a low-run support word of `C`.
Only detection and local scalar equations are used; no additional connectivity
or cancellation premise occurs. -/
theorem secondRatioWordData_of_lowRun_pointwise_ratio
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A C E B V : Finset (Fin 10)} {lamA lamC lamE lamB lamV : F}
    {σ : Equiv.Perm (Fin 10)}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hA : ∀ τ, partSum β A τ = lamA * partSum α A τ)
    (hEmin : MinimalDetected α E) (hEcard : E.card = 4)
    (hE : ∀ τ, partSum β E τ = lamE * partSum α E τ)
    (hBmin : MinimalDetected α B) (hBcard : B.card = 5)
    (hB : ∀ τ, partSum β B τ = lamB * partSum α B τ)
    (hVmin : MinimalDetected α V) (hVcard : V.card = 5)
    (hV : ∀ τ, partSum β V τ = lamV * partSum α V τ)
    (hασ : α σ ≠ 0) (hβσ : β σ = lamC * α σ)
    (hσrun : runCoverBound σ C < 7)
    (hCA : lamC ≠ lamA) (hCE : lamC ≠ lamE)
    (hCB : lamC ≠ lamB) (hCV : lamC ≠ lamV) :
    SecondRatioWordData α β A C E B V lamC σ := by
  have hresA : residual α β lamA σ ≠ 0 :=
    residual_ne_zero_of_pointwise_ratio hασ hβσ hCA
  have hresE : residual α β lamE σ ≠ 0 :=
    residual_ne_zero_of_pointwise_ratio hασ hβσ hCE
  have hresB : residual α β lamB σ ≠ 0 :=
    residual_ne_zero_of_pointwise_ratio hασ hβσ hCB
  have hresV : residual α β lamV σ ≠ 0 :=
    residual_ne_zero_of_pointwise_ratio hασ hβσ hCV
  have hArun := Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
    (q := 5) hP hAmin.1 hAcard hA hresA
  have hErun := Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
    (q := 5) hP hEmin.1 hEcard hE hresE
  have hBrun := runCover_and_oddGap_compl_pair_of_residual_ne_zero
    hP hK hBmin hBcard hB hresB
  have hVrun := runCover_and_oddGap_compl_pair_of_residual_ne_zero
    hP hK hVmin hVcard hV hresV
  exact ⟨hασ, hβσ, hσrun, hArun.1, hArun.2, hErun.1, hErun.2,
    hBrun.1.1, hBrun.1.2, hBrun.2.1, hBrun.2.2,
    hVrun.1.1, hVrun.1.2, hVrun.2.1, hVrun.2.2⟩

/-- **Two actual ratio words in the one-third-profile target-four case.**

The first word is the low-run support word of `C`, with ratio `lamC`; the
second is P153's endpoint-isolating word for the new five-set scalar `lamV`.
In addition to all P153 gap and split-two conclusions at the second word, the
first word carries `SecondRatioWordData`, and no allowed partition isolates
both words.  All scalar separations remain visible as premises of the final
implication. -/
theorem exists_two_ratioWords_of_one_thirdProfile_of_new_five_scalar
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
        ∃ σ τ : Equiv.Perm (Fin 10),
          SecondRatioWordData α β A C E B V lamC σ ∧
          α τ ≠ 0 ∧ β τ = lamV * α τ ∧
          (V = parityCover (q := 5) τ 0 ∨ V = parityCover (q := 5) τ 5) ∧
          oddGapCount A τ = 0 ∧ oddGapCount C τ = 0 ∧
          oddGapCount E τ = 0 ∧ oddGapCount B τ = 1 ∧
          oddGapCount D τ = 1 ∧
          oddGapCount (Eᶜ \ (A ∩ C)) τ = 1 ∧
          (A ∩ V).card = 2 ∧ (C ∩ V).card = 2 ∧ (E ∩ V).card = 2 ∧
          NoCommonIsolates σ τ) := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨B, D, lamC, hBmin, hBcard, hB, hDmin, hDcard, hD,
    hlamC, hCmin, hC, hdata⟩ :=
    exists_commonWord_data_of_one_thirdProfile_of_new_five_scalar
      hP hK hconfig0 hCminβ hCcard hEmin hEcard hE hVmin hVcard hV hlam30
  refine ⟨B, D, lamC, hBmin, hBcard, hB, hDmin, hDcard, hD,
    hlamC, hCmin, hC, ?_⟩
  intro hlam3C hlamV0 hlamVC hlamV3
  obtain ⟨τ, hατ, hβτ, hend, hoddA, hoddC, hoddE, hoddB, hoddD,
    hoddPE, hAV, hCV, hEV⟩ := hdata hlam3C hlamV0 hlamVC hlamV3
  obtain ⟨σ, hασ, hσrun⟩ :=
    exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
      hCcard hCmin
  have hresC : residual α β lamC σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCmin.1 hC hσrun
  have hβσ : β σ = lamC * α σ := sub_eq_zero.mp hresC
  have hA : ∀ τ, partSum β A τ = 0 * partSum α A τ := by
    intro τ
    rw [hAzero τ, zero_mul]
  have hsecond : SecondRatioWordData α β A C E B V lamC σ :=
    secondRatioWordData_of_lowRun_pointwise_ratio hP hK hAmin hAcard hA
      hEmin hEcard hE hBmin hBcard hB hVmin hVcard hV hασ hβσ hσrun
      hlamC (Ne.symm hlam3C) hlamC (Ne.symm hlamVC)
  have hNo : NoCommonIsolates σ τ :=
    noCommonIsolates_of_pointwise_ratio_ne hP hασ hβσ hατ hβτ (Ne.symm hlamVC)
  exact ⟨σ, τ, hsecond, hατ, hβτ, hend, hoddA, hoddC, hoddE,
    hoddB, hoddD, hoddPE, hAV, hCV, hEV, hNo⟩

attribute [-instance] Classical.propDecidable

/-- Second word for the first P153 candidate, with word
`[1,2,9,4,3,0,5,7,6,8]`. -/
def secondWordV : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 1, 2, 9, 8, 6, 5] * List.formPerm [3, 4]

/-- Second word for the second P153 candidate, with word
`[1,0,3,2,4,9,5,7,6,8]`. -/
def secondWordW : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 1] * List.formPerm [2, 3] * List.formPerm [5, 9, 8, 6]

/-- Second word for the third P153 candidate, with word
`[1,0,3,4,9,8,5,2,6,7]`. -/
def secondWordZ : Equiv.Perm (Fin 10) :=
  List.formPerm [0, 1] * List.formPerm [2, 3, 4, 9, 7] * List.formPerm [5, 8, 6]

theorem list_ofFn_secondWordV :
    List.ofFn secondWordV = [1, 2, 9, 4, 3, 0, 5, 7, 6, 8] := by
  exact of_decide_eq_true rfl

theorem list_ofFn_secondWordW :
    List.ofFn secondWordW = [1, 0, 3, 2, 4, 9, 5, 7, 6, 8] := by
  exact of_decide_eq_true rfl

theorem list_ofFn_secondWordZ :
    List.ofFn secondWordZ = [1, 0, 3, 4, 9, 8, 5, 2, 6, 7] := by
  exact of_decide_eq_true rfl

/-- The first second word has low run on `C` and maximal residual run on
`A,E,B,Bᶜ,V,Vᶜ`. -/
theorem secondRunData_V :
    SecondWordRunData canonicalA canonicalC canonicalE canonicalB
      {1, 3, 4, 5, 7} secondWordV := by
  unfold SecondWordRunData
  exact of_decide_eq_true rfl

/-- The corresponding certificate for the second candidate. -/
theorem secondRunData_W :
    SecondWordRunData canonicalA canonicalC canonicalE canonicalB
      {1, 2, 4, 6, 7} secondWordW := by
  unfold SecondWordRunData
  exact of_decide_eq_true rfl

/-- The corresponding certificate for the third candidate. -/
theorem secondRunData_Z :
    SecondWordRunData canonicalA canonicalC canonicalE canonicalB
      {2, 3, 4, 5, 8} secondWordZ := by
  unfold SecondWordRunData
  exact of_decide_eq_true rfl

/-- No allowed position cover is shared by the first pair of words. -/
theorem noCommonPositionCover_V : NoCommonPositionCover secondWordV oneProfileWordV := by
  unfold NoCommonPositionCover PositionCover
  exact of_decide_eq_true rfl

/-- No allowed position cover is shared by the second pair of words. -/
theorem noCommonPositionCover_W : NoCommonPositionCover secondWordW oneProfileWordW := by
  unfold NoCommonPositionCover PositionCover
  exact of_decide_eq_true rfl

/-- No allowed position cover is shared by the third pair of words. -/
theorem noCommonPositionCover_Z : NoCommonPositionCover secondWordZ oneProfileWordZ := by
  unfold NoCommonPositionCover PositionCover
  exact of_decide_eq_true rfl

/-- First candidate with its complete enlarged two-word local package. -/
theorem twoWordLocalData_V :
    TwoWordLocalData {1, 3, 4, 5, 7} secondWordV oneProfileWordV := by
  exact ⟨secondRunData_V, commonWordParityData_V,
    noCommonIsolates_of_noCommonPositionCover noCommonPositionCover_V⟩

/-- Second candidate with its complete enlarged two-word local package. -/
theorem twoWordLocalData_W :
    TwoWordLocalData {1, 2, 4, 6, 7} secondWordW oneProfileWordW := by
  exact ⟨secondRunData_W, commonWordParityData_W,
    noCommonIsolates_of_noCommonPositionCover noCommonPositionCover_W⟩

/-- Third candidate with its complete enlarged two-word local package. -/
theorem twoWordLocalData_Z :
    TwoWordLocalData {2, 3, 4, 5, 8} secondWordZ oneProfileWordZ := by
  exact ⟨secondRunData_Z, commonWordParityData_Z,
    noCommonIsolates_of_noCommonPositionCover noCommonPositionCover_Z⟩

/-- **Sharp two-word coefficient-pattern obstruction.**  The three explicit
P153 candidates still occur simultaneously after adjoining the second-word
run package and the cross-word non-isolation consequence of distinct actual
pointwise ratios.  Hence these new coefficient consequences, on their own,
do not eliminate these three survivors or bound the number of new scalar
classes by two.  The theorem does not enumerate the other members of the
24-survivor incidence family.  It constructs words only; it is not a global
coefficient or `PartitionProp` counterexample. -/
theorem canonical_one_profile_three_candidate_two_word_obstruction :
    let V : Finset (Fin 10) := {1, 3, 4, 5, 7}
    let W : Finset (Fin 10) := {1, 2, 4, 6, 7}
    let Z : Finset (Fin 10) := {2, 3, 4, 5, 8}
    TargetFourGeometry canonicalA canonicalB canonicalC canonicalD ∧
    ThirdProfile canonicalA canonicalB canonicalC canonicalD canonicalE ∧
    CanonicalOneProfileCandidate V ∧ CanonicalOneProfileCandidate W ∧
    CanonicalOneProfileCandidate Z ∧
    SeparatedFive V W ∧ SeparatedFive V Z ∧ SeparatedFive W Z ∧
    ∃ σV τV σW τW σZ τZ : Equiv.Perm (Fin 10),
      TwoWordLocalData V σV τV ∧ TwoWordLocalData W σW τW ∧
        TwoWordLocalData Z σZ τZ := by
  have hbase := canonical_one_profile_three_candidate_obstruction
  dsimp only at hbase ⊢
  rcases hbase with ⟨hgeom, hE, hV, hW, hZ, hVW, hVZ, hWZ⟩
  exact ⟨hgeom, hE, hV, hW, hZ, hVW, hVZ, hWZ,
    secondWordV, oneProfileWordV, secondWordW, oneProfileWordW,
    secondWordZ, oneProfileWordZ,
    twoWordLocalData_V, twoWordLocalData_W, twoWordLocalData_Z⟩

end Zpd.PaperM2.OneProfileTwoWord

-- Restore ordinary classical computation for downstream modules.
attribute [instance] Classical.propDecidable
