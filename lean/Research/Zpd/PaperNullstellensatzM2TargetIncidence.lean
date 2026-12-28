import Research.Zpd.PaperNullstellensatzM2ProperZeroSplit
import Research.Zpd.PaperNullstellensatzM2ProperSupportBase

/-!
# Target-detection incidence at the first mixed stratum

This module uses the forward partition equations as an inclusion between the
source and target detection operators.  A target-minimal detected four-set is
also source-minimal and has nonzero local scalar.  If there is no such set,
every source-minimal four-set has zero target block sums and the target lies
in the top stratum.

In that top-stratum case a nonzero-scalar five-set supplies a common scalar
for every target-detected allowed set.  No reverse `PartitionProp` relation
is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetIncidence

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact

universe u

variable {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin 10) → F}

/-- Forward partition proportionality restricts target detection to source
Detection on every allowed set. -/
lemma detected_source_of_detected_target
    (hP : PartitionProp α β 7) {U : Finset (Fin 10)} (hUcard : U.card < 7)
    (hUdet : Detected β U) : Detected α U := by
  obtain ⟨σ, hσ⟩ := hUdet
  obtain ⟨lam, hlam⟩ := hP U hUcard
  refine ⟨σ, ?_⟩
  intro hzero
  have hβzero : partSum β U σ = 0 := by
    rw [hlam σ, hzero, mul_zero]
  exact hσ hβzero

/-- Every source-minimal four-set has zero target block sums when the target
has no inclusion-minimal detected four-set. -/
lemma partSum_target_eq_zero_of_card_four_of_no_target_four
    (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {A : Finset (Fin 10)} (hAcard : A.card = 4)
    (σ : Equiv.Perm (Fin 10)) : partSum β A σ = 0 := by
  by_contra hne
  have hAdetβ : Detected β A := ⟨σ, hne⟩
  obtain ⟨B, hBA, hBmin⟩ := exists_minimalDetected_subset hAdetβ
  obtain ⟨hBlower, hBupper⟩ := card_bounds_of_lowMarginKernel_four hKβ hBmin
  have hBAcard : B.card ≤ A.card := Finset.card_le_card hBA
  have hBcard : B.card = 4 := by omega
  exact hno B hBmin hBcard

/-- Conversely, zero target block sums on all source-minimal four-sets rule
out every target-minimal detected four-set. -/
lemma no_target_minimalDetected_card_four_of_partSum_eq_zero
    (hP : PartitionProp α β 7) (hKα : LowMarginKernel α 4)
    (hzero : ∀ A : Finset (Fin 10), MinimalDetected α A → A.card = 4 →
      ∀ σ, partSum β A σ = 0)
    {B : Finset (Fin 10)} (hBmin : MinimalDetected β B) : B.card ≠ 4 := by
  intro hBcard
  have hBdetα : Detected α B := detected_source_of_detected_target hP
    (by rw [hBcard]; exact of_decide_eq_true rfl) hBmin.1
  obtain ⟨A, hAB, hAmin⟩ := exists_minimalDetected_subset hBdetα
  obtain ⟨hAlower, hAupper⟩ := card_bounds_of_lowMarginKernel_four hKα hAmin
  have hABcard : A.card ≤ B.card := Finset.card_le_card hAB
  have hAcard : A.card = 4 := by omega
  have hABeq : A = B := by
    apply Finset.eq_of_subset_of_card_le hAB
    rw [hAcard, hBcard]
  subst A
  obtain ⟨σ, hσ⟩ := hBmin.1
  exact hσ (hzero B hAmin hBcard σ)

/-- The zero-block condition on source-minimal four-sets is exactly the
absence of target-minimal detected four-sets. -/
theorem no_target_minimalDetected_card_four_iff_partSum_eq_zero
    (hP : PartitionProp α β 7) (hKα : LowMarginKernel α 4)
    (hKβ : LowMarginKernel β 4) :
    (∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4) ↔
      ∀ A : Finset (Fin 10), MinimalDetected α A → A.card = 4 →
        ∀ σ, partSum β A σ = 0 := by
  constructor
  · intro hno A _hAmin hAcard σ
    exact partSum_target_eq_zero_of_card_four_of_no_target_four hKβ hno hAcard σ
  · intro hzero B hBmin
    exact no_target_minimalDetected_card_four_of_partSum_eq_zero
      hP hKα hzero hBmin

/-- A target-minimal detected four-set is source-minimal, and its local
partition scalar is nonzero. -/
theorem target_minimalDetected_card_four_is_source_and_scalar_ne_zero
    (hP : PartitionProp α β 7) (hKα : LowMarginKernel α 4)
    {B : Finset (Fin 10)} (hBmin : MinimalDetected β B) (hBcard : B.card = 4) :
    ∃ lam : F, MinimalDetected α B ∧
      (∀ σ, partSum β B σ = lam * partSum α B σ) ∧ lam ≠ 0 := by
  have hBdetα : Detected α B := detected_source_of_detected_target hP
    (by rw [hBcard]; exact of_decide_eq_true rfl) hBmin.1
  obtain ⟨A, hAB, hAmin⟩ := exists_minimalDetected_subset hBdetα
  obtain ⟨hAlower, hAupper⟩ := card_bounds_of_lowMarginKernel_four hKα hAmin
  have hABcard : A.card ≤ B.card := Finset.card_le_card hAB
  have hAcard : A.card = 4 := by omega
  have hABeq : A = B := by
    apply Finset.eq_of_subset_of_card_le hAB
    rw [hAcard, hBcard]
  subst A
  obtain ⟨lam, hlam⟩ := hP B (by rw [hBcard]; exact of_decide_eq_true rfl)
  refine ⟨lam, hAmin, hlam, ?_⟩
  intro hzero
  obtain ⟨σ, hσ⟩ := hBmin.1
  have hβzero : partSum β B σ = 0 := by
    rw [hlam σ, hzero, zero_mul]
  exact hσ hβzero

/-- In the absence of target-minimal four-sets, every detected set of size
below five would contain one. -/
lemma not_detected_target_of_card_lt_five_of_no_target_four
    (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {U : Finset (Fin 10)} (hUcard : U.card < 5) : ¬ Detected β U := by
  intro hUdet
  obtain ⟨B, hBU, hBmin⟩ := exists_minimalDetected_subset hUdet
  obtain ⟨hBlower, hBupper⟩ := card_bounds_of_lowMarginKernel_four hKβ hBmin
  have hBUcard : B.card ≤ U.card := Finset.card_le_card hBU
  have hBcard : B.card = 4 := by omega
  exact hno B hBmin hBcard

/-- The no-target-four case is precisely the depth-five low-margin kernel:
all block sums on sets of size below five vanish. -/
theorem lowMarginKernel_target_five_of_no_target_four
    (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4) :
    LowMarginKernel β 5 := by
  intro U hUcard σ
  by_contra hne
  exact not_detected_target_of_card_lt_five_of_no_target_four hKβ hno hUcard ⟨σ, hne⟩

/-- The target is middle-connected when it has no minimal detected four-set. -/
theorem middleConnected_target_of_no_target_four
    (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4) :
    MiddleConnected β 5 (5 + 1) := by
  apply Zpd.PaperM2.CubeFiltration.middleConnected_of_not_detected_card_lt
    (q := 5) (α := β)
  intro U hUcard
  exact not_detected_target_of_card_lt_five_of_no_target_four hKβ hno hUcard

/-- Every target-minimal detected set in the no-four case is a five-set. -/
lemma card_eq_five_of_target_minimalDetected_of_no_target_four
    (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected β T) : T.card = 5 := by
  obtain ⟨hlower, hupper⟩ := card_bounds_of_lowMarginKernel_four hKβ hTmin
  have hne : T.card ≠ 4 := hno T hTmin
  have hfinal : T.card = 5 := by omega
  exact hfinal

/-- Lift a target middle path to the source using forward detection.  The
partition scalars remain the scalars of the original forward pair. -/
lemma middlePath_source_of_target
    (hP : PartitionProp α β 7) {T V : Finset (Fin 10)}
    (hpath : Relation.ReflTransGen (MiddleStep β 5 (5 + 1)) T V) :
    Relation.ReflTransGen (MiddleStep α 5 (5 + 1)) T V := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail V W hTV hVW ih =>
      apply Relation.ReflTransGen.tail ih
      rcases hVW with ⟨hVcard, hWcard, hVdet, hWdet, hunion⟩
      refine ⟨hVcard, hWcard, ?_, ?_, hunion⟩
      · exact detected_source_of_detected_target hP
          (by rw [hVcard]; exact of_decide_eq_true rfl) hVdet
      · exact detected_source_of_detected_target hP
          (by rw [hWcard]; exact of_decide_eq_true rfl) hWdet

/-- In the no-four target case, a scalar at a detected five-set is the local
scalar of every target-detected allowed set. -/
theorem scalar_eq_of_target_detected_of_no_target_four
    (hP : PartitionProp α β 7) (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected β T) {mu : F}
    (hT : ∀ σ, partSum β T σ = mu * partSum α T σ)
    {U : Finset (Fin 10)} (hUdet : Detected β U)
    {lamU : F} (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ) :
    lamU = mu := by
  have hTcard : T.card = 5 :=
    card_eq_five_of_target_minimalDetected_of_no_target_four hKβ hno hTmin
  have hTdetα : Detected α T := detected_source_of_detected_target hP
    (by rw [hTcard]; exact of_decide_eq_true rfl) hTmin.1
  obtain ⟨V, hVU, hVmin⟩ := exists_minimalDetected_subset hUdet
  have hVcard : V.card = 5 :=
    card_eq_five_of_target_minimalDetected_of_no_target_four hKβ hno hVmin
  have hVdetα : Detected α V := detected_source_of_detected_target hP
    (by rw [hVcard]; exact of_decide_eq_true rfl) hVmin.1
  obtain ⟨lamV, hV⟩ := hP V (by rw [hVcard]; exact of_decide_eq_true rfl)
  obtain ⟨σ, hσ⟩ := hVdetα
  have hVUlam : lamV = lamU := lam_eq_of_subset hVU hV hU σ hσ
  have hpathβ : Relation.ReflTransGen (MiddleStep β 5 (5 + 1)) V T :=
    middleConnected_target_of_no_target_four hKβ hno V T hVcard hTcard hVmin.1 hTmin.1
  have hpathα : Relation.ReflTransGen (MiddleStep α 5 (5 + 1)) V T :=
    middlePath_source_of_target hP hpathβ
  have hVTlam : lamV = mu := Zpd.PaperM2.MiddleScalar.lam_eq_of_middlePath
    hP (by exact of_decide_eq_true rfl) hpathα hTdetα hV hT
  exact hVUlam.symm.trans hVTlam

/-- A source-minimal detected five-set that is detected by the target is
also target-minimal in the no-four case. -/
lemma minimalDetected_target_of_source_minimalDetected_card_five
    (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTcard : T.card = 5)
    (hTdet : Detected β T) : MinimalDetected β T := by
  obtain ⟨V, hVT, hVmin⟩ := exists_minimalDetected_subset hTdet
  have hVcard : V.card = 5 :=
    card_eq_five_of_target_minimalDetected_of_no_target_four hKβ hno hVmin
  have hVTeq : V = T := by
    apply Finset.eq_of_subset_of_card_le hVT
    rw [hVcard, hTcard]
  rwa [← hVTeq]

/-- **Exclusive detection decomposition.**  In the no-target-four case, let
`T` be a source-minimal detected five-set whose target scalar `mu` is
nonzero.  On every allowed set, source detection is exactly the exclusive
alternative between target detection and detection of `β - mu • α`. -/
theorem detected_source_iff_target_xor_residual
    (hP : PartitionProp α β 7) (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected α T) (hTcard : T.card = 5)
    {mu : F} (hT : ∀ σ, partSum β T σ = mu * partSum α T σ) (hmu : mu ≠ 0)
    {U : Finset (Fin 10)} (hUcard : U.card < 7) :
    Detected α U ↔
      (Detected β U ∧ ¬ Detected (residual α β mu) U) ∨
        (Detected (residual α β mu) U ∧ ¬ Detected β U) := by
  have hTdetβ : Detected β T := by
    obtain ⟨σ, hσ⟩ := hTmin.1
    refine ⟨σ, ?_⟩
    rw [hT σ]
    exact mul_ne_zero hmu hσ
  have hTminβ : MinimalDetected β T :=
    minimalDetected_target_of_source_minimalDetected_card_five hKβ hno hTcard hTdetβ
  constructor
  · intro hUdetα
    obtain ⟨lamU, hU⟩ := hP U hUcard
    by_cases hUdetβ : Detected β U
    · left
      refine ⟨hUdetβ, ?_⟩
      have hlam : lamU = mu := scalar_eq_of_target_detected_of_no_target_four
        hP hKβ hno hTminβ hT hUdetβ hU
      intro hUdetγ
      obtain ⟨σ, hσ⟩ := hUdetγ
      apply hσ
      rw [partSum_residual, hU σ, hlam]
      exact sub_self _
    · right
      refine ⟨?_, hUdetβ⟩
      have hlam : lamU = 0 := by
        obtain ⟨σ, hσ⟩ := hUdetα
        have hβzero : partSum β U σ = 0 := by
          by_contra hne
          exact hUdetβ ⟨σ, hne⟩
        rw [hU σ] at hβzero
        exact (mul_eq_zero.mp hβzero).resolve_right hσ
      obtain ⟨σ, hσ⟩ := hUdetα
      refine ⟨σ, ?_⟩
      rw [partSum_residual, hU σ, hlam, zero_mul, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hmu hσ)
  · rintro (⟨hUdetβ, _⟩ | ⟨hUdetγ, _⟩)
    · exact detected_source_of_detected_target hP hUcard hUdetβ
    · exact detected_alpha_of_detected_residual hP hUcard hUdetγ

/-- At a target support word, the common target-detection scalar applies to
the individual coefficient. -/
theorem apply_eq_of_target_apply_ne_zero_of_no_target_four
    (hP : PartitionProp α β 7) (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected α T) (hTcard : T.card = 5)
    {mu : F} (hT : ∀ σ, partSum β T σ = mu * partSum α T σ) (hmu : mu ≠ 0)
    {σ : Equiv.Perm (Fin 10)} (hσ : β σ ≠ 0) : β σ = mu * α σ := by
  have hTdetβ : Detected β T := by
    obtain ⟨τ, hτ⟩ := hTmin.1
    refine ⟨τ, ?_⟩
    rw [hT τ]
    exact mul_ne_zero hmu hτ
  have hTminβ : MinimalDetected β T :=
    minimalDetected_target_of_source_minimalDetected_card_five hKβ hno hTcard hTdetβ
  have hcover : SingletonCover 10 (min (7 - 1) 10) :=
    singletonCover_source (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)
  obtain ⟨U, hUcard, hUisol⟩ := hcover σ
  have hUallowed : U.card < 7 := by
    rw [hUcard]
    exact of_decide_eq_true rfl
  have hUdetβ : Detected β U := by
    refine ⟨σ, ?_⟩
    rw [partSum_of_singleton β hUisol]
    exact hσ
  obtain ⟨lamU, hU⟩ := hP U hUallowed
  have hlam : lamU = mu := scalar_eq_of_target_detected_of_no_target_four
    hP hKβ hno hTminβ hT hUdetβ hU
  have heq := hU σ
  rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol, hlam] at heq
  exact heq

/-- Pointwise form of the detection decomposition: after subtracting the
common scalar, the residual is supported only where the target coefficient
is zero. -/
theorem residual_apply_eq_ite_of_no_target_four
    (hP : PartitionProp α β 7) (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected α T) (hTcard : T.card = 5)
    {mu : F} (hT : ∀ σ, partSum β T σ = mu * partSum α T σ) (hmu : mu ≠ 0)
    (σ : Equiv.Perm (Fin 10)) :
    residual α β mu σ = if β σ = 0 then -mu * α σ else 0 := by
  by_cases hσ : β σ = 0
  · rw [if_pos hσ]
    change β σ - mu * α σ = -mu * α σ
    rw [hσ, zero_sub, neg_mul]
  · rw [if_neg hσ]
    have heq := apply_eq_of_target_apply_ne_zero_of_no_target_four
      hP hKβ hno hTmin hTcard hT hmu hσ
    change β σ - mu * α σ = 0
    exact sub_eq_zero.mpr heq

/-- Exact support difference formula for the residual in the no-target-four
case. -/
theorem coeffSupport_residual_eq_sdiff_of_no_target_four
    (hP : PartitionProp α β 7) (hKβ : LowMarginKernel β 4)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected α T) (hTcard : T.card = 5)
    {mu : F} (hT : ∀ σ, partSum β T σ = mu * partSum α T σ) (hmu : mu ≠ 0) :
    coeffSupport (residual α β mu) = coeffSupport α \ coeffSupport β := by
  ext σ
  have hres := residual_apply_eq_ite_of_no_target_four
    hP hKβ hno hTmin hTcard hT hmu σ
  constructor
  · intro hσγ
    have hγne : residual α β mu σ ≠ 0 := (Finset.mem_filter.mp hσγ).2
    have hβzero : β σ = 0 := by
      by_contra hβne
      rw [if_neg hβne] at hres
      exact hγne hres
    have hαne : α σ ≠ 0 := by
      intro hαzero
      rw [if_pos hβzero, hαzero, mul_zero] at hres
      exact hγne hres
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hαne⟩, ?_⟩
    intro hσβ
    exact (Finset.mem_filter.mp hσβ).2 hβzero
  · intro hσdiff
    have hσα : σ ∈ coeffSupport α := (Finset.mem_sdiff.mp hσdiff).1
    have hσβ : σ ∉ coeffSupport β := (Finset.mem_sdiff.mp hσdiff).2
    have hαne : α σ ≠ 0 := (Finset.mem_filter.mp hσα).2
    have hβzero : β σ = 0 := by
      by_contra hβne
      exact hσβ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hβne⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ σ, ?_⟩
    rw [hres, if_pos hβzero]
    exact mul_ne_zero (neg_ne_zero.mpr hmu) hαne

/-- The target and residual are both nonzero in the normalized zero-four/
nonzero-five configuration. -/
lemma target_and_residual_ne_zero_of_zeroFourFiveConfigurationAt
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu) :
    β ≠ 0 ∧ residual α β mu ≠ 0 := by
  obtain ⟨hAmin, _hAcard, hTmin, _hTcard, hAzero, hT, hmu, _⟩ := hconfig
  constructor
  · intro hβzero
    obtain ⟨σ, hσ⟩ := hTmin.1
    have hβsum : partSum β T σ = 0 := by
      rw [hβzero]
      exact partSum_zero T σ
    rw [hT σ] at hβsum
    exact (mul_ne_zero hmu hσ) hβsum
  · intro hγzero
    obtain ⟨σ, hσ⟩ := hAmin.1
    have hγsum : partSum (residual α β mu) A σ = 0 := by
      rw [hγzero]
      exact partSum_zero A σ
    rw [partSum_residual, hAzero σ, zero_sub] at hγsum
    have hprod : mu * partSum α A σ = 0 := neg_eq_zero.mp hγsum
    exact hmu ((mul_eq_zero.mp hprod).resolve_right hσ)

/-- **Support bound in the top-target case.**  A normalized
zero-four/nonzero-five configuration with no target-minimal four-set splits
the source support into the target and residual supports.  The target has
depth-five low-margin kernel and hence at least thirty-two words; the residual
has depth-four low-margin kernel and at least sixteen. -/
theorem forty_eight_le_coeffSupport_source_of_no_target_four
    (hP : PartitionProp α β 7) (hKα : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4) :
    48 ≤ (coeffSupport α).card := by
  obtain ⟨hβne, hγne⟩ := target_and_residual_ne_zero_of_zeroFourFiveConfigurationAt hconfig
  obtain ⟨_hAmin, _hAcard, hTmin, hTcard, _hAzero, hT, hmu, _⟩ := hconfig
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hKα
  have hKβfive : LowMarginKernel β 5 :=
    lowMarginKernel_target_five_of_no_target_four hKβ hno
  have hKγ : LowMarginKernel (residual α β mu) 4 :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      (of_decide_eq_true rfl) hP hKα mu
  have hβlarge : 32 ≤ (coeffSupport β).card := by
    have hbound := two_pow_le_support_card_of_partSum_eq_zero hβne 5 hKβfive
    have hpow : (2 : ℕ) ^ 5 = 32 := of_decide_eq_true rfl
    rw [hpow] at hbound
    exact hbound
  have hγlarge : 16 ≤ (coeffSupport (residual α β mu)).card :=
    Zpd.PaperM2.ProperSupportBase.sixteen_le_coeffSupport_of_lowMarginKernel_four hKγ hγne
  have hγsupport : coeffSupport (residual α β mu) = coeffSupport α \ coeffSupport β :=
    coeffSupport_residual_eq_sdiff_of_no_target_four
      hP hKβ hno hTmin hTcard hT hmu
  have hsub : coeffSupport β ⊆ coeffSupport α :=
    Zpd.PaperM2.ForwardResidualInduction.coeffSupport_subset_of_partitionProp_source
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP
  have hcardsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hγsupport] at hcardsum
  have hfinal : 48 ≤ (coeffSupport α).card := by omega
  exact hfinal

/-- Every normalized configuration either has a target-minimal four-set,
which is source-minimal with nonzero scalar, or has at least forty-eight
source support words and the full residual detection decomposition. -/
theorem target_minimal_four_or_forty_eight_le_source
    (hP : PartitionProp α β 7) (hKα : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu) :
    (∃ (B : Finset (Fin 10)) (lam : F), MinimalDetected β B ∧ B.card = 4 ∧
      MinimalDetected α B ∧
        (∀ σ, partSum β B σ = lam * partSum α B σ) ∧ lam ≠ 0) ∨
      48 ≤ (coeffSupport α).card := by
  by_cases hno : ∀ B : Finset (Fin 10), MinimalDetected β B → B.card ≠ 4
  · exact Or.inr (forty_eight_le_coeffSupport_source_of_no_target_four hP hKα hconfig hno)
  · left
    push Not at hno
    obtain ⟨B, hBmin, hBcard⟩ := hno
    obtain ⟨lam, hBminα, hB, hlam⟩ :=
      target_minimalDetected_card_four_is_source_and_scalar_ne_zero hP hKα hBmin hBcard
    exact ⟨B, lam, hBmin, hBcard, hBminα, hB, hlam⟩

end Zpd.PaperM2.TargetIncidence
