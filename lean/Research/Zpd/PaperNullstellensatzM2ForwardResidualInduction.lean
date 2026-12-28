import Research.Zpd.PaperNullstellensatzM2DepthFourResidualDescent
import Research.Zpd.PaperNullstellensatzM2DirectAlgebra

/-!
# Forward residual induction at the ten-label boundary

The residual descent theorem keeps the forward partition relation
`PartitionProp α (residual α β lam)`.  It does not give the reverse relation.
Indeed, the reverse relation is impossible at the detected set whose local
scalar was subtracted.  We record that obstruction and an exact detection
characterization of the reverse relation.

The main result is a valid asymmetric induction on the support of the *second*
vector.  Partition proportionality in the source range gives support inclusion.
If the support inclusion is proper, we leave the pair to the new proper-support
predicate.  Otherwise the strict residual-support theorem decreases the second
support, and the induction hypothesis applies to the forward residual pair.
Thus the full depth-four property at `q = 5` reduces to proper-support pairs.
No reverse partition relation is used in that reduction.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ForwardResidualInduction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- In the source range, partition proportionality gives inclusion of the
coefficient support of the second vector in that of the first. -/
lemma coeffSupport_subset_of_partitionProp_source {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hd : 2 ≤ d)
    (hsource : m < 2 * d - 3) (hP : PartitionProp α β d) :
    coeffSupport β ⊆ coeffSupport α := by
  intro σ hσ
  have hβne : β σ ≠ 0 := (Finset.mem_filter.mp hσ).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩
  intro hαzero
  have hβzero : β σ = 0 :=
    Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      hd hsource hP hαzero
  exact hβne hβzero

/-- The reverse partition relation for a residual is impossible at the
source-detected set whose scalar was subtracted. -/
theorem not_partitionProp_residual_left_at_detected {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {A : Finset (Fin m)}
    (hAcard : A.card < d) (hAdet : Detected α A) {lam : F}
    (hA : ∀ σ, partSum β A σ = lam * partSum α A σ) :
    ¬ PartitionProp (residual α β lam) α d := by
  intro hreverse
  obtain ⟨mu, hmu⟩ := hreverse A hAcard
  obtain ⟨σ, hσ⟩ := hAdet
  have hzero : partSum (residual α β lam) A σ = 0 := by
    rw [partSum_residual, hA σ]
    exact sub_self _
  have hconclusion := hmu σ
  rw [hzero, mul_zero] at hconclusion
  exact hσ hconclusion

/-- For a residual of a forward partition pair, the reverse partition relation
is exactly the requirement that every source-detected allowed partition remain
residual-detected.  The converse detection inclusion is automatic from the
forward partition relation. -/
theorem partitionProp_residual_left_iff_detected {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d) (lam : F) :
    PartitionProp (residual α β lam) α d ↔
      ∀ U : Finset (Fin m), U.card < d →
        Detected α U → Detected (residual α β lam) U := by
  constructor
  · intro hreverse U hUcard hUdet
    obtain ⟨mu, hmu⟩ := hreverse U hUcard
    obtain ⟨σ, hσ⟩ := hUdet
    by_contra hnot
    have hzero : partSum (residual α β lam) U σ = 0 := by
      by_contra hne
      exact hnot ⟨σ, hne⟩
    have hconclusion := hmu σ
    rw [hzero, mul_zero] at hconclusion
    exact hσ hconclusion
  · intro hdet U hUcard
    obtain ⟨lamU, hU⟩ := hP U hUcard
    by_cases hUdet : Detected α U
    · have hresdet : Detected (residual α β lam) U := hdet U hUcard hUdet
      have hne : lamU - lam ≠ 0 := by
        have hscalar : lamU ≠ lam :=
          (detected_residual_iff_scalar_ne hUdet hU).mp hresdet
        exact sub_ne_zero.mpr hscalar
      refine ⟨(lamU - lam)⁻¹, ?_⟩
      intro σ
      calc
        partSum α U σ = (lamU - lam)⁻¹ *
            ((lamU - lam) * partSum α U σ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (lamU - lam)⁻¹ *
            (lamU * partSum α U σ - lam * partSum α U σ) := by
          rw [sub_mul]
        _ = (lamU - lam)⁻¹ * partSum (residual α β lam) U σ := by
          rw [partSum_residual, hU σ]
    · refine ⟨0, ?_⟩
      intro σ
      have hzero : partSum α U σ = 0 := by
        by_contra hne
        exact hUdet ⟨σ, hne⟩
      rw [hzero, zero_mul]

/-- The remaining proper-support case of the depth-four property at `q = 5`.
This is a hypothesis of the conditional reduction below, not an asserted
existence property. -/
def ProperSupportDepthFourPartitionPropertyFive (F : Type u) [Field F] : Prop :=
  ∀ α β : Equiv.Perm (Fin 10) → F,
    PartitionProp α β 7 → LowMarginKernel α 4 →
      coeffSupport β ⊂ coeffSupport α → ∃ lam : F, β = lam • α

/-- Forward residual induction reduces the full depth-four partition property
at `q = 5` to pairs whose target coefficient support is strictly smaller than
their source coefficient support. -/
theorem depthFourPartitionProperty_five_of_properSupport
    (hproper : ProperSupportDepthFourPartitionPropertyFive F) :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  intro α β hP hK
  have hmain : ∀ n : ℕ, ∀ δ : Equiv.Perm (Fin 10) → F,
      (coeffSupport δ).card = n → PartitionProp α δ 7 →
        ∃ lam : F, δ = lam • α := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro δ hδcard hPδ
        have hδsub : coeffSupport δ ⊆ coeffSupport α :=
          coeffSupport_subset_of_partitionProp_source
            (of_decide_eq_true rfl) (of_decide_eq_true rfl) hPδ
        by_cases hcardlt : (coeffSupport δ).card < (coeffSupport α).card
        · apply hproper α δ hPδ hK
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hδsub, ?_⟩
          intro heq
          rw [heq] at hcardlt
          exact (lt_irrefl _ hcardlt)
        · have hδeq : coeffSupport δ = coeffSupport α :=
            Finset.eq_of_subset_of_card_le hδsub (Nat.le_of_not_gt hcardlt)
          by_cases hno : ∀ T : Finset (Fin 10), MinimalDetected α T → T.card ≠ 4
          · exact Zpd.PaperM2.DepthFourLower.exists_smul_of_lowMarginKernel_four_of_no_minimalDetected_card_four
                hPδ hK hno
          · obtain ⟨T, hT⟩ := not_forall.mp hno
            have hTmin : MinimalDetected α T := (not_imp.mp hT).1
            have hTcard : T.card = 4 := not_not.mp (not_imp.mp hT).2
            have hTallowed : T.card < 7 := by
              rw [hTcard]
              exact of_decide_eq_true rfl
            obtain ⟨lam, hTscalar⟩ := hPδ T hTallowed
            let γ : Equiv.Perm (Fin 10) → F := residual α δ lam
            have hγssub : coeffSupport γ ⊂ coeffSupport α := by
              dsimp only [γ]
              exact Zpd.PaperM2.DepthFourLower.coeffSupport_residual_ssubset_of_minimalDetected_card_four
                  hPδ hTcard hTmin hTscalar
            have hγcardlt : (coeffSupport γ).card < n := by
              rw [← hδcard, hδeq]
              exact Finset.card_lt_card hγssub
            have hPγ : PartitionProp α γ 7 := by
              dsimp only [γ]
              exact partitionProp_residual hPδ lam
            obtain ⟨mu, hmu⟩ := ih (coeffSupport γ).card hγcardlt γ rfl hPγ
            refine ⟨lam + mu, ?_⟩
            funext σ
            simp only [Pi.smul_apply, smul_eq_mul]
            have hmuσ : γ σ = mu * α σ := by
              have h := congrFun hmu σ
              simpa only [Pi.smul_apply, smul_eq_mul] using h
            calc
              δ σ = γ σ + lam * α σ := by
                dsimp only [γ]
                change δ σ = (δ σ - lam * α σ) + lam * α σ
                exact (sub_add_cancel _ _).symm
              _ = mu * α σ + lam * α σ := by rw [hmuσ]
              _ = (lam + mu) * α σ := by ring
  exact hmain (coeffSupport β).card β rfl hP

/-- Proper target support is an exact equivalent formulation of the first open
depth-four instance, not an additional existence hypothesis smuggled into the
conclusion. -/
theorem depthFourPartitionProperty_five_iff_properSupport :
    Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 ↔
      ProperSupportDepthFourPartitionPropertyFive F := by
  constructor
  · intro h α β hP hK _hproper
    exact h α β hP hK
  · exact depthFourPartitionProperty_five_of_properSupport

/-- The proper-support predicate also suffices for the pure staircase partition
lemma at `(d,m) = (7,10)`. -/
theorem partitionLemma_seven_ten_of_properSupport
    (hproper : ProperSupportDepthFourPartitionPropertyFive F) :
    PartitionLemma F 7 10 := by
  have hFive := depthFourPartitionProperty_five_of_properSupport hproper
  exact Zpd.PaperM2.DepthFourReduction.partitionLemma_evenBoundary_of_depthFour
    (q := 5) hFive

/-- Conditional corrected source instance at the first open matrix size.  The
conclusion has the canonical direction `g = lam • f`; no general source theorem
is claimed. -/
theorem paper_thm_source_statement_seven_ten_of_properSupport
    (hproper : ProperSupportDepthFourPartitionPropertyFive F) :
    Zpd.PaperM2.paper_thm_source_statement F 7 10 := by
  exact Zpd.PaperM2.DirectAlgebra.paper_thm_source_of_partitionLemma
    (partitionLemma_seven_ten_of_properSupport hproper)

end Zpd.PaperM2.ForwardResidualInduction
