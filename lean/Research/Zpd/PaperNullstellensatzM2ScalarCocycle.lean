import Research.Zpd.PaperNullstellensatzM2ProperZeroSplit

/-!
# Cross-ratio synchronization and its exact common-cover boundary

Two words isolated by the same allowed staircase partition have a vanishing
oriented coefficient minor.  In the normalized zero-four/nonzero-five
configuration this yields two support words with unequal coefficient ratios
and no common allowed isolating partition.

The second part of the module proves that this separation is not a
combinatorial contradiction by itself.  An explicit kernel-checked pair of
words has exactly the alternating five-set and split-two run-cost pattern,
but no common isolating set of cardinality below seven.  Thus any completion
must use additional detection or cube equations.
-/

open scoped BigOperators

namespace Zpd.PaperM2.ScalarCocycle

open Classical
open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit

variable {F : Type*} [Field F]

/-- A common allowed isolating partition gives the oriented two-by-two
coefficient minor identity. -/
theorem coeff_minor_eq_zero_of_common_isolates {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {U : Finset (Fin m)} (hU : U.card < d) {σ τ : Equiv.Perm (Fin m)}
    (hσ : Isolates U σ) (hτ : Isolates U τ) :
    β σ * α τ = α σ * β τ := by
  obtain ⟨lam, hlam⟩ := hP U hU
  have hσeq := hlam σ
  have hτeq := hlam τ
  rw [partSum_of_singleton β hσ, partSum_of_singleton α hσ] at hσeq
  rw [partSum_of_singleton β hτ, partSum_of_singleton α hτ] at hτeq
  rw [hσeq, hτeq]
  ring

/-- If one source coefficient is nonzero, a common isolating partition
transports its coefficient ratio to the other word. -/
theorem coeff_eq_of_common_isolates {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {U : Finset (Fin m)} (hU : U.card < d) {σ τ : Equiv.Perm (Fin m)}
    (hσ : Isolates U σ) (hτ : Isolates U τ)
    (hασ : α σ ≠ 0) {lam : F} (hσratio : β σ = lam * α σ) :
    β τ = lam * α τ := by
  have hminor := coeff_minor_eq_zero_of_common_isolates hP hU hσ hτ
  rw [hσratio] at hminor
  have hprod : α σ * β τ = α σ * (lam * α τ) := by
    calc
      α σ * β τ = (lam * α σ) * α τ := hminor.symm
      _ = α σ * (lam * α τ) := by ring
  have hcancel := mul_left_cancel₀ hασ hprod
  exact hcancel

/-- **Normalized two-ratio separation.**  A zero-four/nonzero-five
configuration supplies a `T`-isolated word of ratio `mu` and an `A`-good word
of ratio zero.  No allowed partition can isolate both words. -/
theorem exists_ratio_separated_words_of_zeroFourFiveConfigurationAt
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    ∃ σ τ : Equiv.Perm (Fin 10),
      Isolates T σ ∧ Isolates Tᶜ σ ∧ α σ ≠ 0 ∧ α τ ≠ 0 ∧
      β σ = mu * α σ ∧ β τ = 0 ∧ runCoverBound τ A < 7 ∧
      ∀ U : Finset (Fin 10), U.card < 7 →
        ¬ (Isolates U σ ∧ Isolates U τ) := by
  have hβτ_of_good : ∀ {τ : Equiv.Perm (Fin 10)}, α τ ≠ 0 →
      runCoverBound τ A < 7 → β τ = 0 := by
    intro τ hατ hτbound
    exact (complementary_runCover_certificate_of_zeroFourFiveConfigurationAt
      hP hconfig hατ hτbound).1
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, _hinter⟩ := hconfig
  obtain ⟨τ, hατ, hτbound⟩ :=
    Zpd.PaperM2.DepthFourLower.exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
      hAcard hAmin
  have hβτ : β τ = 0 := hβτ_of_good hατ hτbound
  have herase : ∀ a ∈ T, ¬ Detected α (T.erase a) :=
    Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin
  obtain ⟨σ, hTisol, hTCisol, hTsum, _hTCsum⟩ :=
    Zpd.PaperM2.ComplementBoundary.exists_isolates_compl_of_minimalDetected_balanced
      (q := 5) hTcard hTmin.1 herase
  have hασ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTsum
    exact hTsum
  have hβσ : β σ = mu * α σ := by
    have heq := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at heq
    exact heq
  refine ⟨σ, τ, hTisol, hTCisol, hασ, hατ, hβσ, hβτ, hτbound, ?_⟩
  intro U hU hcommon
  have hratio := coeff_eq_of_common_isolates hP hU hcommon.1 hcommon.2 hασ hβσ
  rw [hβτ] at hratio
  have hzero : mu * α τ = 0 := hratio.symm
  exact (mul_ne_zero hmu hατ) hzero

/-- Target detection implies source detection at an allowed partition.  This
is the forward-equation dual of residual detection descent. -/
theorem detected_source_of_detected_target {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {U : Finset (Fin m)} (hU : U.card < d) (hβdet : Detected β U) :
    Detected α U := by
  obtain ⟨lam, hlam⟩ := hP U hU
  obtain ⟨σ, hσ⟩ := hβdet
  refine ⟨σ, ?_⟩
  intro hαzero
  apply hσ
  rw [hlam σ, hαzero, mul_zero]

/-- Every target-minimal detected set is source-minimal.  The proof does not
use downward detection: a source-minimal subset inherits the nonzero scalar
of the target-detected superset, hence is target-detected and must equal it. -/
theorem minimalDetected_source_of_target {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {C : Finset (Fin m)} (hCcard : C.card < d)
    (hCmin : MinimalDetected β C) : MinimalDetected α C := by
  have hCdetα := detected_source_of_detected_target hP hCcard hCmin.1
  obtain ⟨W, hWC, hWmin⟩ := exists_minimalDetected_subset hCdetα
  have hWcard : W.card < d :=
    lt_of_le_of_lt (Finset.card_le_card hWC) hCcard
  obtain ⟨lamC, hC⟩ := hP C hCcard
  obtain ⟨lamW, hW⟩ := hP W hWcard
  obtain ⟨σ, hσ⟩ := hWmin.1
  have hlamWC : lamW = lamC := lam_eq_of_subset hWC hW hC σ hσ
  have hlamC : lamC ≠ 0 := by
    obtain ⟨τ, hτ⟩ := hCmin.1
    intro hzero
    apply hτ
    rw [hC τ, hzero, zero_mul]
  have hWdetβ : Detected β W := by
    refine ⟨σ, ?_⟩
    rw [hW σ, hlamWC]
    exact mul_ne_zero hlamC hσ
  have hWeq : W = C := by
    by_contra hne
    exact hCmin.2 W (Finset.ssubset_iff_subset_ne.mpr ⟨hWC, hne⟩) hWdetβ
  rwa [hWeq] at hWmin

/-- At a fixed allowed partition, target detection is exactly source
 detection together with nonvanishing of the local scalar. -/
theorem detected_target_iff_detected_source_and_scalar_ne_zero {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {U : Finset (Fin m)} (hU : U.card < d) {lam : F}
    (hscalar : ∀ σ, partSum β U σ = lam * partSum α U σ) :
    Detected β U ↔ Detected α U ∧ lam ≠ 0 := by
  constructor
  · intro hβdet
    refine ⟨detected_source_of_detected_target hP hU hβdet, ?_⟩
    obtain ⟨σ, hσ⟩ := hβdet
    intro hlamzero
    apply hσ
    rw [hscalar σ, hlamzero, zero_mul]
  · rintro ⟨hαdet, hlam⟩
    obtain ⟨σ, hσ⟩ := hαdet
    refine ⟨σ, ?_⟩
    rw [hscalar σ]
    exact mul_ne_zero hlam hσ

/-- A target-detected middle path lifts to a source-detected middle path.
The step cardinalities and union bounds are unchanged. -/
lemma middlePath_source_of_target {m d q u : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) (hq : q < d)
    {T V : Finset (Fin m)}
    (hpath : Relation.ReflTransGen (MiddleStep β q u) T V) :
    Relation.ReflTransGen (MiddleStep α q u) T V := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head A B hAB hBV ih =>
      rcases hAB with ⟨hAcard, hBcard, hAdet, hBdet, hunion⟩
      have hAα : Detected α A := detected_source_of_detected_target hP
        (by rw [hAcard]; exact hq) hAdet
      have hBα : Detected α B := detected_source_of_detected_target hP
        (by rw [hBcard]; exact hq) hBdet
      exact (Relation.ReflTransGen.single
        ⟨hAcard, hBcard, hAα, hBα, hunion⟩).trans ih

/-- Scalar synchronization along target-detected middle paths uses the same
forward partition equations; no reverse `PartitionProp` is needed. -/
theorem lam_eq_of_targetMiddleConnected {m d q u : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hq : q < d) (hu : u < d) (hconn : MiddleConnected β q u)
    {T V : Finset (Fin m)} (hTcard : T.card = q) (hVcard : V.card = q)
    (hTdet : Detected β T) (hVdet : Detected β V)
    {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamT = lamV := by
  have hpathβ := hconn T V hTcard hVcard hTdet hVdet
  have hpathα := middlePath_source_of_target hP hq hpathβ
  have hVα : Detected α V := detected_source_of_detected_target hP
    (by rw [hVcard]; exact hq) hVdet
  exact Zpd.PaperM2.MiddleScalar.lam_eq_of_middlePath hP hu hpathα hVα hT hV

/-- In a normalized configuration, target middle connectivity forces every
target-detected five-set to carry the same nonzero scalar as `T`. -/
theorem lam_eq_mu_of_zeroFourFive_of_targetMiddleConnected
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hconn : MiddleConnected β 5 6) {V : Finset (Fin 10)}
    (hVcard : V.card = 5) (hVdet : Detected β V) {lamV : F}
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) : lamV = mu := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ := hconfig
  have hTdet : Detected β T := by
    obtain ⟨σ, hσ⟩ := hTmin.1
    refine ⟨σ, ?_⟩
    rw [hT σ]
    exact mul_ne_zero hmu hσ
  have heq := lam_eq_of_targetMiddleConnected hP
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) hconn
    hTcard hVcard hTdet hVdet hT hV
  exact heq.symm

/-- If the target has no minimal detected four-set, its canonical top-stratum
connectivity synchronizes every target-detected five-set with `T`. -/
theorem lam_eq_mu_of_zeroFourFive_of_no_target_minimalDetected_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4)
    {V : Finset (Fin 10)} (hVcard : V.card = 5) (hVdet : Detected β V)
    {lamV : F} (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamV = mu := by
  have hKβ : LowMarginKernel β 4 := lowMarginKernel_target_of_partitionProp hP hK
  have hsmall : ∀ U : Finset (Fin (2 * 5)), U.card < 5 → ¬ Detected β U := by
    intro U hUcard hUdet
    obtain ⟨W, hWU, hWmin⟩ := exists_minimalDetected_subset hUdet
    have hWle : W.card ≤ 5 :=
      Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even
        (q := 5) hWmin
    have hWlt : W.card < 5 :=
      lt_of_le_of_lt (Finset.card_le_card hWU) hUcard
    have hWnotSmall : ¬ W.card < 4 := by
      intro hWsmall
      obtain ⟨σ, hσ⟩ := hWmin.1
      exact hσ (hKβ W hWsmall σ)
    have hWfour : W.card = 4 := by omega
    exact hno W hWmin hWfour
  have hconn : MiddleConnected β 5 6 :=
    Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt hsmall
  exact lam_eq_mu_of_zeroFourFive_of_targetMiddleConnected
    hP hconfig hconn hVcard hVdet hV

/-- **Normalized rank dichotomy.**  Either the source has a minimal detected
four-set with a nonzero scalar, or the target has no minimal four-set and all
of its detected five-sets have scalar `mu`.  This is unconditional from the
normalized configuration and isolates the remaining target-mixed case. -/
theorem source_nonzero_four_or_target_scalar_uniform_of_zeroFourFive
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu) :
    (∃ (C : Finset (Fin 10)) (lamC : F), MinimalDetected α C ∧ C.card = 4 ∧
      lamC ≠ 0 ∧ ∀ σ, partSum β C σ = lamC * partSum α C σ) ∨
    (∀ (V : Finset (Fin 10)) (lamV : F), V.card = 5 → Detected β V →
      (∀ σ, partSum β V σ = lamV * partSum α V σ) → lamV = mu) := by
  by_cases hno : ∀ C : Finset (Fin 10), MinimalDetected β C → C.card ≠ 4
  · right
    intro V lamV hVcard hVdet hV
    exact lam_eq_mu_of_zeroFourFive_of_no_target_minimalDetected_card_four
      hP hK hconfig hno hVcard hVdet hV
  · left
    push Not at hno
    obtain ⟨C, hCmin, hCcard⟩ := hno
    have hCcard4 : C.card = 4 := by exact by omega
    have hCallowed : C.card < 7 := by
      rw [hCcard4]
      exact of_decide_eq_true rfl
    have hCminα := minimalDetected_source_of_target hP hCallowed hCmin
    obtain ⟨lamC, hC⟩ := hP C hCallowed
    have hlamC : lamC ≠ 0 := by
      obtain ⟨σ, hσ⟩ := hCmin.1
      intro hzero
      apply hσ
      rw [hC σ, hzero, zero_mul]
    exact ⟨C, lamC, hCminα, hCcard4, hlamC, hC⟩

end Zpd.PaperM2.ScalarCocycle

namespace Zpd.PaperM2.ScalarCocycleCounterexample

open Zpd.PaperM2.PartitionKernel

/-- The second explicit word.  Together with the identity word it has minimum
common position-cover size seven. -/
def tauPerm : Equiv.Perm (Fin 10) where
  toFun := ![0, 1, 3, 5, 2, 4, 7, 9, 6, 8]
  invFun := ![0, 1, 4, 2, 5, 3, 8, 6, 9, 7]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- A four-set meeting the alternating five-set in two labels. -/
def A : Finset (Fin 10) := {0, 1, 2, 3}

/-- The even labels, alternating with their complement in the identity word. -/
def T : Finset (Fin 10) := {0, 2, 4, 6, 8}

lemma card_A : A.card = 4 := by
  unfold A
  exact of_decide_eq_true rfl

lemma card_T : T.card = 5 := by
  unfold T
  exact of_decide_eq_true rfl

lemma card_inter_A_T : (A ∩ T).card = 2 := by
  unfold A T
  exact of_decide_eq_true rfl

lemma runCoverBound_tau_A : runCoverBound tauPerm A = 6 := by
  unfold runCoverBound runCoverCost tauPerm A
  exact of_decide_eq_true rfl

lemma runCoverBound_identity_A : runCoverBound (1 : Equiv.Perm (Fin 10)) A = 7 := by
  unfold runCoverBound runCoverCost A
  exact of_decide_eq_true rfl

lemma oddGapCount_identity_A : oddGapCount A (1 : Equiv.Perm (Fin 10)) = 0 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount
    (1 : Equiv.Perm (Fin 10)) A
  rw [runCoverBound_identity_A, card_A] at hid
  exact by omega

lemma runCoverBound_tau_T : runCoverBound tauPerm T = 7 := by
  unfold runCoverBound runCoverCost tauPerm T
  exact of_decide_eq_true rfl

lemma oddGapCount_tau_T : oddGapCount T tauPerm = 1 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount tauPerm T
  rw [runCoverBound_tau_T, card_T] at hid
  exact by omega

lemma runCoverBound_tau_compl_T : runCoverBound tauPerm Tᶜ = 7 := by
  unfold runCoverBound runCoverCost tauPerm T
  exact of_decide_eq_true rfl

lemma oddGapCount_tau_compl_T : oddGapCount Tᶜ tauPerm = 1 := by
  have hcardC : Tᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, card_T]
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount tauPerm Tᶜ
  rw [runCoverBound_tau_compl_T, hcardC] at hid
  exact by omega

lemma positionCover_identity_T : PositionCover (1 : Equiv.Perm (Fin 10)) T := by
  unfold PositionCover T
  exact of_decide_eq_true rfl

lemma positionCover_identity_compl_T : PositionCover (1 : Equiv.Perm (Fin 10)) Tᶜ := by
  unfold PositionCover T
  exact of_decide_eq_true rfl

/-- Finite kernel certificate: all 1,024 label subsets are checked.  No set of
cardinality below seven covers both explicit words. -/
def CommonCoverCertificate : Prop :=
  ∀ U : Finset (Fin 10), U.card < 7 →
    ¬ (PositionCover (1 : Equiv.Perm (Fin 10)) U ∧ PositionCover tauPerm U)

set_option maxRecDepth 100000 in
lemma commonCoverCertificate : CommonCoverCertificate := by
  unfold CommonCoverCertificate PositionCover
  exact of_decide_eq_true rfl

/-- The common-cover obstruction already occurs with the exact split-two and
maximal alternating-run numerical pattern used by the normalized reduction. -/
theorem no_common_isolates_with_splitTwo_run_pattern :
    A.card = 4 ∧ T.card = 5 ∧ (A ∩ T).card = 2 ∧
      Isolates T (1 : Equiv.Perm (Fin 10)) ∧ Isolates Tᶜ (1 : Equiv.Perm (Fin 10)) ∧
      runCoverBound tauPerm A < 7 ∧
      runCoverBound (1 : Equiv.Perm (Fin 10)) A = 7 ∧
      oddGapCount A (1 : Equiv.Perm (Fin 10)) = 0 ∧
      runCoverBound tauPerm T = 7 ∧ oddGapCount T tauPerm = 1 ∧
      runCoverBound tauPerm Tᶜ = 7 ∧ oddGapCount Tᶜ tauPerm = 1 ∧
      ∀ U : Finset (Fin 10), U.card < 7 →
        ¬ (Isolates U (1 : Equiv.Perm (Fin 10)) ∧ Isolates U tauPerm) := by
  have hT : Isolates T (1 : Equiv.Perm (Fin 10)) :=
    isolates_of_positionCover positionCover_identity_T
  have hTC : Isolates Tᶜ (1 : Equiv.Perm (Fin 10)) :=
    isolates_of_positionCover positionCover_identity_compl_T
  have hrun : runCoverBound tauPerm A < 7 := by
    rw [runCoverBound_tau_A]
    exact of_decide_eq_true rfl
  refine ⟨card_A, card_T, card_inter_A_T, hT, hTC, hrun,
    runCoverBound_identity_A, oddGapCount_identity_A,
    runCoverBound_tau_T, oddGapCount_tau_T,
    runCoverBound_tau_compl_T, oddGapCount_tau_compl_T, ?_⟩
  intro U hU hcommon
  apply commonCoverCertificate U hU
  exact ⟨(Zpd.PaperM2.SupportedParityPath.isolates_iff_positionCover
      (q := 5) (U := U) (1 : Equiv.Perm (Fin 10))).mp hcommon.1,
    (Zpd.PaperM2.SupportedParityPath.isolates_iff_positionCover
      (q := 5) (U := U) tauPerm).mp hcommon.2⟩

end Zpd.PaperM2.ScalarCocycleCounterexample
