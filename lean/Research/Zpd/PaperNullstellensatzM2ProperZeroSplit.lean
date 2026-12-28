import Research.Zpd.PaperNullstellensatzM2ForwardResidualInduction
import Research.Zpd.PaperNullstellensatzM2MixedRankScalar
import Research.Zpd.PaperNullstellensatzM2MixedRankExact

/-!
# Proper target support: a zero/nonzero mixed-scalar reduction

At `(m,d) = (10,7)`, a proper target support supplies a source-support word
whose target coefficient is zero.  An isolating allowed partition therefore
has scalar zero, and refinement supplies an inclusion-minimal detected set of
scalar zero.  If the target is nonzero, the same construction supplies a
minimal detected set of nonzero scalar.

For a non-proportional proper-support pair, the two canonical extreme
closures also supply both minimal ranks four and five.  Elementary case
analysis then produces a four-set/five-set pair whose scalars are zero and
nonzero.  After subtracting the four-set scalar if necessary, the four-set
scalar is zero and the five-set scalar is nonzero.  This is a narrower exact
reduction than unrestricted mixed-rank scalar synchronization; it is not a
proof of the remaining zero/nonzero configuration.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ProperZeroSplit

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourLower

universe u

variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- A minimal detected set of scalar zero obtained from a word in the source
support but outside the proper target support. -/
theorem exists_minimalDetected_scalar_eq_zero_of_proper_support
    (hP : PartitionProp α β 7) (hproper : coeffSupport β ⊂ coeffSupport α) :
    ∃ (T : Finset (Fin 10)) (lam : F), MinimalDetected α T ∧ T.card < 7 ∧
      (∀ σ, partSum β T σ = lam * partSum α T σ) ∧ lam = 0 := by
  have hnotSubset : ¬ coeffSupport α ⊆ coeffSupport β := hproper.2
  obtain ⟨σ, hσα, hσβ⟩ := Finset.not_subset.mp hnotSubset
  have hασ : α σ ≠ 0 := (Finset.mem_filter.mp hσα).2
  have hβσ : β σ = 0 := by
    by_contra hne
    exact hσβ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hne⟩)
  have hcover : SingletonCover 10 (min (7 - 1) 10) :=
    singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  obtain ⟨U, hUcard, hUisol⟩ := hcover σ
  have hUallowed : U.card < 7 := by
    rw [hUcard]
    exact of_decide_eq_true rfl
  have hUdet : Detected α U := detected_of_isolates hUisol hασ
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hlamU : lamU = 0 := by
    have hcoeff := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol, hβσ] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_right hασ
  obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
  have hTallowed : T.card < 7 :=
    lt_of_le_of_lt (Finset.card_le_card hTU) hUallowed
  obtain ⟨lamT, hT⟩ := hP T hTallowed
  obtain ⟨τ, hτ⟩ := hTmin.1
  have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU τ hτ
  exact ⟨T, lamT, hTmin, hTallowed, hT, hlam.trans hlamU⟩

/-- A minimal detected set of nonzero scalar obtained from a nonzero target
coefficient and refinement of an isolating allowed partition. -/
theorem exists_minimalDetected_scalar_ne_zero_of_target_ne_zero
    (hP : PartitionProp α β 7) (hβ : β ≠ 0) :
    ∃ (T : Finset (Fin 10)) (lam : F), MinimalDetected α T ∧ T.card < 7 ∧
      (∀ σ, partSum β T σ = lam * partSum α T σ) ∧ lam ≠ 0 := by
  have hex : ∃ σ, β σ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hβ
    funext σ
    exact hno σ
  obtain ⟨σ, hβσ⟩ := hex
  have hασ : α σ ≠ 0 := by
    intro hzero
    exact hβσ (Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hzero)
  have hcover : SingletonCover 10 (min (7 - 1) 10) :=
    singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  obtain ⟨U, hUcard, hUisol⟩ := hcover σ
  have hUallowed : U.card < 7 := by
    rw [hUcard]
    exact of_decide_eq_true rfl
  have hUdet : Detected α U := detected_of_isolates hUisol hασ
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hlamU : lamU ≠ 0 := by
    intro hzero
    have hcoeff := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol,
      hzero, zero_mul] at hcoeff
    exact hβσ hcoeff
  obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
  have hTallowed : T.card < 7 :=
    lt_of_le_of_lt (Finset.card_le_card hTU) hUallowed
  obtain ⟨lamT, hT⟩ := hP T hTallowed
  obtain ⟨τ, hτ⟩ := hTmin.1
  have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU τ hτ
  exact ⟨T, lamT, hTmin, hTallowed, hT, hlam ▸ hlamU⟩

/-- The exact mixed four/five certificate with one scalar zero and the other
nonzero.  The disjunction records which side initially has scalar zero. -/
def ZeroNonzeroSplitCertificate (α β : Equiv.Perm (Fin 10) → F) : Prop :=
  ∃ (A T : Finset (Fin 10)) (lamA lamT : F),
    MinimalDetected α A ∧ A.card = 4 ∧ MinimalDetected α T ∧ T.card = 5 ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β T σ = lamT * partSum α T σ) ∧
      ((lamA = 0 ∧ lamT ≠ 0) ∨ (lamA ≠ 0 ∧ lamT = 0))

/-- Every non-proportional proper-support pair has a zero/nonzero four/five
split.  Both minimal ranks are available because otherwise the canonical
extreme theorems would already prove proportionality. -/
theorem exists_zeroNonzeroSplitCertificate_of_proper_support_of_not_smul
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hproper : coeffSupport β ⊂ coeffSupport α)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ZeroNonzeroSplitCertificate α β := by
  have hβ : β ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨0, ?_⟩
    rw [hzero]
    exact (zero_smul F α).symm
  obtain ⟨Z, lamZ, hZmin, _hZallowed, hZ, hZzero⟩ :=
    exists_minimalDetected_scalar_eq_zero_of_proper_support hP hproper
  obtain ⟨N, lamN, hNmin, _hNallowed, hN, hNne⟩ :=
    exists_minimalDetected_scalar_ne_zero_of_target_ne_zero hP hβ
  have hfour : ∃ A : Finset (Fin 10), MinimalDetected α A ∧ A.card = 4 := by
    by_contra hno
    push Not at hno
    exact hnot (exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
      hP hK hno)
  have hfive : ∃ T : Finset (Fin 10), MinimalDetected α T ∧ T.card = 5 := by
    by_contra hno
    push Not at hno
    have hall : ∀ V : Finset (Fin 10), MinimalDetected α V → V.card = 4 := by
      intro V hVmin
      obtain ⟨hlo, hhi⟩ :=
        Zpd.PaperM2.MixedRankExact.card_bounds_of_lowMarginKernel_four hK hVmin
      have hne : V.card ≠ 5 := hno V hVmin
      exact by omega
    exact hnot (exists_smul_of_partitionProp_of_all_minimalDetected_card_four hP hall)
  have hZbounds :=
    Zpd.PaperM2.MixedRankExact.card_bounds_of_lowMarginKernel_four hK hZmin
  have hNbounds :=
    Zpd.PaperM2.MixedRankExact.card_bounds_of_lowMarginKernel_four hK hNmin
  have hZcards : Z.card = 4 ∨ Z.card = 5 := by omega
  have hNcards : N.card = 4 ∨ N.card = 5 := by omega
  rcases hZcards with hZfour | hZfive
  · rcases hNcards with hNfour | hNfive
    · obtain ⟨T, hTmin, hTcard⟩ := hfive
      have hTallowed : T.card < 7 := by rw [hTcard]; exact of_decide_eq_true rfl
      obtain ⟨lamT, hT⟩ := hP T hTallowed
      by_cases hTzero : lamT = 0
      · exact ⟨N, T, lamN, lamT, hNmin, hNfour, hTmin, hTcard, hN, hT,
          Or.inr ⟨hNne, hTzero⟩⟩
      · exact ⟨Z, T, lamZ, lamT, hZmin, hZfour, hTmin, hTcard, hZ, hT,
          Or.inl ⟨hZzero, hTzero⟩⟩
    · exact ⟨Z, N, lamZ, lamN, hZmin, hZfour, hNmin, hNfive, hZ, hN,
        Or.inl ⟨hZzero, hNne⟩⟩
  · rcases hNcards with hNfour | hNfive
    · exact ⟨N, Z, lamN, lamZ, hNmin, hNfour, hZmin, hZfive, hN, hZ,
        Or.inr ⟨hNne, hZzero⟩⟩
    · obtain ⟨A, hAmin, hAcard⟩ := hfour
      have hAallowed : A.card < 7 := by rw [hAcard]; exact of_decide_eq_true rfl
      obtain ⟨lamA, hA⟩ := hP A hAallowed
      by_cases hAzero : lamA = 0
      · exact ⟨A, N, lamA, lamN, hAmin, hAcard, hNmin, hNfive, hA, hN,
          Or.inl ⟨hAzero, hNne⟩⟩
      · exact ⟨A, Z, lamA, lamZ, hAmin, hAcard, hZmin, hZfive, hA, hZ,
          Or.inr ⟨hAzero, hZzero⟩⟩

/-- The target of a depth-four partition pair inherits the source low-margin
kernel, by applying the local partition equations below depth four. -/
lemma lowMarginKernel_target_of_partitionProp
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4) :
    LowMarginKernel β 4 := by
  intro U hU σ
  have hUallowed : U.card < 7 := lt_of_lt_of_le hU (of_decide_eq_true rfl)
  obtain ⟨lam, hlam⟩ := hP U hUallowed
  rw [hlam σ, hK U hU σ, mul_zero]

/-- The normalized configuration with its two retained sets and nonzero
scalar explicit. -/
def ZeroFourFiveConfigurationAt (α β : Equiv.Perm (Fin 10) → F)
    (A T : Finset (Fin 10)) (mu : F) : Prop :=
  MinimalDetected α A ∧ A.card = 4 ∧ MinimalDetected α T ∧ T.card = 5 ∧
    (∀ σ, partSum β A σ = 0) ∧
    (∀ σ, partSum β T σ = mu * partSum α T σ) ∧
    mu ≠ 0 ∧ (A ∩ T).card = 2

/-- The only remaining mixed configuration after normalization: a minimal
four-set on which the target is identically zero, and a split-two minimal
five-set with a nonzero scalar. -/
def ZeroFourFiveConfiguration (α β : Equiv.Perm (Fin 10) → F) : Prop :=
  ∃ (A T : Finset (Fin 10)) (mu : F), ZeroFourFiveConfigurationAt α β A T mu

/-- A normalized certificate also records strict target support and the
inherited depth-four hypotheses. -/
def NormalizedZeroSplitCertificate (α β : Equiv.Perm (Fin 10) → F) : Prop :=
  coeffSupport β ⊂ coeffSupport α ∧ LowMarginKernel β 4 ∧
    PartitionProp α β 7 ∧ ZeroFourFiveConfiguration α β

/-- Convert either orientation of the zero/nonzero certificate to the
zero-four/nonzero-five orientation.  In the other orientation, subtract the
four-set scalar; strict support and both depth-four hypotheses survive. -/
theorem exists_normalizedZeroSplitCertificate_of_zeroNonzeroSplitCertificate
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hproper : coeffSupport β ⊂ coeffSupport α)
    (hcert : ZeroNonzeroSplitCertificate α β) :
    ∃ γ : Equiv.Perm (Fin 10) → F, NormalizedZeroSplitCertificate α γ := by
  obtain ⟨A, T, lamA, lamT, hAmin, hAcard, hTmin, hTcard, hA, hT, horient⟩ := hcert
  rcases horient with hleft | hright
  · obtain ⟨hAzero, hTne⟩ := hleft
    have hAβzero : ∀ σ, partSum β A σ = 0 := by
      intro σ
      rw [hA σ, hAzero, zero_mul]
    have hinter : (A ∩ T).card = 2 := by
      by_contra hne
      have heq := Zpd.PaperM2.MixedRankScalar.scalar_eq_of_card_inter_ne_two
        hP hAmin hTmin hAcard hTcard hne hA hT
      rw [hAzero] at heq
      exact hTne heq.symm
    exact ⟨β, hproper, lowMarginKernel_target_of_partitionProp hP hK, hP,
      A, T, lamT, hAmin, hAcard, hTmin, hTcard, hAβzero, hT, hTne, hinter⟩
  · obtain ⟨hAne, hTzero⟩ := hright
    let γ : Equiv.Perm (Fin 10) → F := residual α β lamA
    have hγsub : coeffSupport γ ⊂ coeffSupport α := by
      dsimp only [γ]
      exact coeffSupport_residual_ssubset_of_minimalDetected_card_four
        hP hAcard hAmin hA
    have hPγ : PartitionProp α γ 7 := by
      dsimp only [γ]
      exact partitionProp_residual hP lamA
    have hKγ : LowMarginKernel γ 4 := by
      dsimp only [γ]
      exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
        (of_decide_eq_true rfl) hP hK lamA
    have hAγzero : ∀ σ, partSum γ A σ = 0 := by
      intro σ
      dsimp only [γ]
      rw [partSum_residual, hA σ]
      exact sub_self _
    have hTγ : ∀ σ, partSum γ T σ = (lamT - lamA) * partSum α T σ := by
      intro σ
      dsimp only [γ]
      rw [partSum_residual, hT σ]
      ring
    have hmu : lamT - lamA ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      exact hAne (heq ▸ hTzero)
    have hAγscalar : ∀ σ, partSum γ A σ = 0 * partSum α A σ := by
      intro σ
      rw [hAγzero σ, zero_mul]
    have hinter : (A ∩ T).card = 2 := by
      by_contra hne
      have heq := Zpd.PaperM2.MixedRankScalar.scalar_eq_of_card_inter_ne_two
        hPγ hAmin hTmin hAcard hTcard hne hAγscalar hTγ
      exact hmu heq.symm
    exact ⟨γ, hγsub, hKγ, hPγ, A, T, lamT - lamA, hAmin, hAcard,
      hTmin, hTcard, hAγzero, hTγ, hmu, hinter⟩

/-- At every good support word of the zero four-set, the normalized target
vanishes.  The same nonzero residual then forces the maximal run-cover bound
and one odd gap at both the five-set and its complement.  This is a stronger
certificate than the one-sided mixed-run bound, but not a contradiction. -/
theorem complementary_runCover_certificate_of_zeroFourFiveConfigurationAt
    (hP : PartitionProp α β 7) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    {τ : Equiv.Perm (Fin 10)} (hτ : α τ ≠ 0)
    (hbound : runCoverBound τ A < 7) :
    β τ = 0 ∧ runCoverBound τ T = 7 ∧ oddGapCount T τ = 1 ∧
      runCoverBound τ Tᶜ = 7 ∧ oddGapCount Tᶜ τ = 1 := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmune, _⟩ := hconfig
  have hAscalar : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hz := Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
    hP hAmin.1 hAscalar hbound
  have hβτ : β τ = 0 := by
    change β τ - 0 * α τ = 0 at hz
    simpa only [zero_mul, sub_zero] using hz
  have hres : residual α β mu τ ≠ 0 := by
    change β τ - mu * α τ ≠ 0
    rw [hβτ, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hmune hτ)
  have hTge : 7 ≤ runCoverBound τ T :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTmin.1 hT hres
  have hTle := runCoverBound_le_parity τ T
  rw [hTcard] at hTle
  have hTeq : runCoverBound τ T = 7 := by omega
  have hTid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ T
  rw [hTcard, hTeq] at hTid
  have hTodd : oddGapCount T τ = 1 := by omega
  have hCdet : Detected α Tᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hTmin
  have hCcard : Tᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  have hCallowed : Tᶜ.card < 7 := by
    rw [hCcard]
    exact of_decide_eq_true rfl
  obtain ⟨lamC, hC⟩ := hP Tᶜ hCallowed
  have hminErase : ∀ a ∈ T, ¬ Detected α (T.erase a) :=
    Zpd.PaperM2.ComplementBoundary.not_detected_erase_of_minimalDetected hTmin
  have hTCscalar : mu = lamC :=
    Zpd.PaperM2.ComplementBoundary.scalar_eq_compl_of_minimalDetected_balanced
      (q := 5) hTcard hTmin.1 hminErase hT hC
  have hresC : residual α β lamC τ ≠ 0 := by
    rw [← hTCscalar]
    exact hres
  have hCge : 7 ≤ runCoverBound τ Tᶜ :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hCdet hC hresC
  have hCle := runCoverBound_le_parity τ Tᶜ
  rw [hCcard] at hCle
  have hCeq : runCoverBound τ Tᶜ = 7 := by omega
  have hCid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount τ Tᶜ
  rw [hCcard, hCeq] at hCid
  have hCodd : oddGapCount Tᶜ τ = 1 := by omega
  exact ⟨hβτ, hTeq, hTodd, hCeq, hCodd⟩

/-- The precise remaining synchronization premise: no depth-four pair can
have the normalized zero-four/nonzero-five split-two configuration.  This is
an explicit hypothesis, not an asserted theorem. -/
def ZeroFourFiveScalarSync (F : Type u) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 → LowMarginKernel α 4 →
      ¬ ZeroFourFiveConfiguration α β

/-- The proper-target-support case follows from synchronization only in the
normalized zero-four/nonzero-five configuration. -/
theorem properSupportDepthFourPartitionPropertyFive_of_zeroFourFiveScalarSync
    (hsync : ZeroFourFiveScalarSync F) :
    Zpd.PaperM2.ForwardResidualInduction.ProperSupportDepthFourPartitionPropertyFive F := by
  intro α β hP hK hproper
  by_cases hdone : ∃ lam : F, β = lam • α
  · exact hdone
  · exfalso
    have hcert := exists_zeroNonzeroSplitCertificate_of_proper_support_of_not_smul
      hP hK hproper hdone
    obtain ⟨γ, _hγsub, hKγ, hPγ, hconfig⟩ :=
      exists_normalizedZeroSplitCertificate_of_zeroNonzeroSplitCertificate
        hP hK hproper hcert
    exact hsync α γ hPγ hK hconfig

/-- Consequently the entire depth-four property at `q = 5` follows from the
normalized zero/nonzero synchronization premise through P128's forward
residual induction. -/
theorem depthFourPartitionProperty_five_of_zeroFourFiveScalarSync
    (hsync : ZeroFourFiveScalarSync F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  exact Zpd.PaperM2.ForwardResidualInduction.depthFourPartitionProperty_five_of_properSupport
    (properSupportDepthFourPartitionPropertyFive_of_zeroFourFiveScalarSync hsync)

/-- The converse also holds: a globally proportional pair cannot carry the
normalized configuration, since detection at the two sets forces the global
scalar to be both zero and the nonzero five-set scalar. -/
theorem zeroFourFiveScalarSync_of_depthFourPartitionProperty
    (hFour : Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5) :
    ZeroFourFiveScalarSync F := by
  intro α β hP hK hconfig
  obtain ⟨A, T, mu, hAmin, _hAcard, hTmin, _hTcard, hAzero, hT, hmune, _⟩ := hconfig
  obtain ⟨lam, hlam⟩ := hFour α β hP hK
  have hβA : ∀ σ, partSum β A σ = lam * partSum α A σ := by
    intro σ
    rw [hlam]
    exact Zpd.PaperM2.CubeFiltration.partSum_smul lam α A σ
  have hβT : ∀ σ, partSum β T σ = lam * partSum α T σ := by
    intro σ
    rw [hlam]
    exact Zpd.PaperM2.CubeFiltration.partSum_smul lam α T σ
  have hlamzero : lam = 0 := by
    obtain ⟨σ, hσ⟩ := hAmin.1
    have hz := hAzero σ
    rw [hβA σ] at hz
    exact (mul_eq_zero.mp hz).resolve_right hσ
  have hmuzero : mu = 0 := by
    obtain ⟨σ, hσ⟩ := hTmin.1
    have heq : mu * partSum α T σ = lam * partSum α T σ := by
      rw [← hT σ, ← hβT σ]
    have hmulam : mu = lam := mul_right_cancel₀ hσ heq
    exact hmulam.trans hlamzero
  exact hmune hmuzero

/-- Exact reformulation of the full first open depth-four instance: it
suffices and is necessary to rule out only the normalized zero-four/
nonzero-five split-two configuration. -/
theorem depthFourPartitionProperty_five_iff_zeroFourFiveScalarSync :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 ↔
      ZeroFourFiveScalarSync F := by
  constructor
  · exact zeroFourFiveScalarSync_of_depthFourPartitionProperty
  · exact depthFourPartitionProperty_five_of_zeroFourFiveScalarSync

/-- Conditional corrected source instance at the first open matrix size. -/
theorem paper_thm_source_statement_seven_ten_of_zeroFourFiveScalarSync
    (hsync : ZeroFourFiveScalarSync F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  exact Zpd.PaperM2.DirectAlgebra.paper_thm_source_of_partitionLemma
    (Zpd.PaperM2.DepthFourReduction.partitionLemma_evenBoundary_of_depthFour
      (depthFourPartitionProperty_five_of_zeroFourFiveScalarSync hsync))

end Zpd.PaperM2.ProperZeroSplit
