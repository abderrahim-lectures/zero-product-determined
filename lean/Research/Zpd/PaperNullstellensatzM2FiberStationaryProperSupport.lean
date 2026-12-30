import Research.Zpd.PaperNullstellensatzM2BalancedProperSupport
import Research.Zpd.PaperNullstellensatzM2GlobalRatioAssembly

/- Named arithmetic certificates have an explicit terminal `done`. -/
set_option linter.unusedTactic false

/-!
# P154: fiber-stationary large proper support

Let `S = wordSupport α` and let `B = wordSupport δ` be a proper subset.  The
canonical residual support formula gives the exact exchange identity

```
|wordSupport (residual α δ lam)| + |sourceRatioFiber α δ lam|
  = |B| + |S \ B|.
```

Thus a ratio fiber larger than the proper-support deficiency gives strict
descent of the *current target* support.  This strengthens the balanced
zero-total induction: its unresolved large proper-support premise is needed
only for fiber-stationary pairs, where no ratio fiber exceeds that deficiency.

The restriction is sharp at source support seventeen and target support
sixteen.  There every occurring ratio fiber is a singleton, the deficiency is
one, and every such residual again has sixteen support words.  This is a
scoped obstruction to further one-step support descent, not a counterexample
to the source theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FiberStationaryProperSupport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportFiberAudit
open Zpd.PaperM2.GlobalRatioAssembly

universe u

variable {F : Type u} [Field F]

/-- Reassemble a target from a proportional residual. -/
theorem eq_add_smul_of_residual_eq_smul {m : ℕ}
    (α δ : Equiv.Perm (Fin m) → F) (lam mu : F)
    (h : residual α δ lam = mu • α) : δ = (lam + mu) • α := by
  funext σ
  have hσ := congrFun h σ
  simp only [Pi.smul_apply, smul_eq_mul] at hσ
  change δ σ - lam * α σ = mu * α σ at hσ
  change δ σ = (lam + mu) * α σ
  calc
    δ σ = (δ σ - lam * α σ) + lam * α σ := (sub_add_cancel _ _).symm
    _ = mu * α σ + lam * α σ := by rw [hσ]
    _ = (lam + mu) * α σ := by ring

/-- A residual of a non-proportional pair is nonzero. -/
theorem residual_ne_zero_of_not_exists_smul {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F} (lam : F)
    (hnot : ¬ ∃ c : F, δ = c • α) : residual α δ lam ≠ 0 := by
  intro hzero
  apply hnot
  refine ⟨lam, ?_⟩
  funext σ
  have hσ := congrFun hzero σ
  change δ σ - lam * α σ = 0 at hσ
  change δ σ = lam * α σ
  exact sub_eq_zero.mp hσ

/-- A residual of a non-proportional pair remains non-proportional to the
same source. -/
theorem residual_not_exists_smul_of_not_exists_smul {m : ℕ}
    {α δ : Equiv.Perm (Fin m) → F} (lam : F)
    (hnot : ¬ ∃ c : F, δ = c • α) :
    ¬ ∃ mu : F, residual α δ lam = mu • α := by
  rintro ⟨mu, hmu⟩
  apply hnot
  exact ⟨lam + mu, eq_add_smul_of_residual_eq_smul α δ lam mu hmu⟩

/-- Exact support exchange at one pointwise ratio fiber. -/
theorem card_residual_add_fiber_eq_target_add_deficiency {m d : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {α δ : Equiv.Perm (Fin m) → F} (hP : PartitionProp α δ d)
    (hproper : wordSupport δ ⊂ wordSupport α) (lam : F) :
    (wordSupport (residual α δ lam)).card +
        (sourceRatioFiber α δ lam).card =
      (wordSupport δ).card + (wordSupport α \ wordSupport δ).card := by
  have hcount := card_sourceRatioFiber_add_card_residual hd hsource hP lam
  have hcompl := Finset.card_sdiff_add_card_eq_card hproper.1
  omega; done

/-- A ratio fiber exceeding the proper-support deficiency gives strict
residual descent in both the source support and the current target support.
The complete zero-total forward residual package is retained. -/
theorem exists_zeroTotal_residual_descent_of_deficiency_lt_fiber {m d : ℕ}
    (hd : 2 ≤ d) (_hm : 1 ≤ m) (hsource : m < 2 * d - 3) (ht : 4 ≤ d)
    {α δ : Equiv.Perm (Fin m) → F} (hP : PartitionProp α δ d)
    (hK : LowMarginKernel α 4)
    (hsumα : (∑ σ, α σ) = 0) (hsumδ : (∑ σ, δ σ) = 0)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (hnot : ¬ ∃ c : F, δ = c • α) {lam : F}
    (hfiber : (wordSupport α \ wordSupport δ).card <
      (sourceRatioFiber α δ lam).card) :
    ∃ γ : Equiv.Perm (Fin m) → F,
      γ = residual α δ lam ∧ γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧
      (wordSupport γ).card < (wordSupport δ).card ∧
      (∑ σ, γ σ) = 0 ∧ LowMarginKernel γ 4 ∧ PartitionProp α γ d ∧
      ¬ ∃ mu : F, γ = mu • α := by
  let γ : Equiv.Perm (Fin m) → F := residual α δ lam
  have hfiberpos : 0 < (sourceRatioFiber α δ lam).card :=
    lt_of_le_of_lt (Nat.zero_le _) hfiber
  obtain ⟨σ, hσfiber⟩ := Finset.card_pos.mp hfiberpos
  have hσsource : σ ∈ wordSupport α :=
    (Finset.mem_filter.mp hσfiber).1
  have hformula : wordSupport γ =
      wordSupport α \ sourceRatioFiber α δ lam := by
    dsimp only [γ]
    exact wordSupport_residual_eq_sdiff_sourceRatioFiber hd hsource hP lam
  have hsub : wordSupport γ ⊆ wordSupport α := by
    rw [hformula]
    exact Finset.sdiff_subset
  have hproperγ : wordSupport γ ⊂ wordSupport α := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    have hσγ : σ ∈ wordSupport γ := by
      rw [heq]
      exact hσsource
    rw [hformula] at hσγ
    exact (Finset.mem_sdiff.mp hσγ).2 hσfiber
  have hexchange := card_residual_add_fiber_eq_target_add_deficiency
    hd hsource hP hproper lam
  have hcardlt : (wordSupport γ).card < (wordSupport δ).card := by
    dsimp only [γ]
    omega; done
  have hγne : γ ≠ 0 := by
    dsimp only [γ]
    exact residual_ne_zero_of_not_exists_smul lam hnot
  have hsumγ : (∑ σ, γ σ) = 0 := by
    dsimp only [γ]
    rw [PartitionKernel.sum_residual, hsumα, hsumδ]
    ring
  have hKγ : LowMarginKernel γ 4 := by
    dsimp only [γ]
    exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK lam
  have hPγ : PartitionProp α γ d := by
    dsimp only [γ]
    exact partitionProp_residual hP lam
  have hγnot : ¬ ∃ mu : F, γ = mu • α := by
    dsimp only [γ]
    exact residual_not_exists_smul_of_not_exists_smul lam hnot
  exact ⟨γ, rfl, hγne, hproperγ, hcardlt, hsumγ, hKγ, hPγ, hγnot⟩

/-- Fiber stationarity: no pointwise ratio fiber is larger than the number of
source-support words omitted by the target. -/
def FiberStationary {m : ℕ} (α δ : Equiv.Perm (Fin m) → F) : Prop :=
  ∀ lam : F, (sourceRatioFiber α δ lam).card ≤
    (wordSupport α \ wordSupport δ).card

/-- Fiber stationarity gives a support bound using the actual number of ratio
colors, not the cardinality of the field. -/
theorem support_card_le_deficiency_mul_ratioColors_of_fiberStationary {m : ℕ}
    (α δ : Equiv.Perm (Fin m) → F) (hstat : FiberStationary α δ) :
    (wordSupport α).card ≤
      (wordSupport α \ wordSupport δ).card * (ratioColors α δ).card := by
  let S : Finset (Equiv.Perm (Fin m)) := wordSupport α
  let r : Equiv.Perm (Fin m) → F := fun σ => δ σ / α σ
  have hcount : S.card ≤ (S \ wordSupport δ).card * (S.image r).card := by
    apply Finset.card_le_mul_card_image
    intro lam _hlam
    have heq : S.filter (fun σ => r σ = lam) = sourceRatioFiber α δ lam := by
      dsimp only [S, r]
      exact filter_ratio_eq_sourceRatioFiber_general α δ lam
    rw [heq]
    exact hstat lam
  change (wordSupport α).card ≤
    (wordSupport α \ wordSupport δ).card * (ratioColors α δ).card
  exact hcount

/-- The remaining large proper-support premise after all nonstationary cases
have been removed by strict target descent. -/
def LargeProperSupportFiberStationaryBalancedZeroTotalDepthFourPartitionProperty
    (F : Type u) [Field F] (q : ℕ) : Prop :=
  ∀ α δ : Equiv.Perm (Fin (2 * q)) → F,
    PartitionProp α δ (q + 2) → LowMarginKernel α 4 →
      (∃ T : Finset (Fin (2 * q)), MinimalDetected α T ∧ T.card = q) →
        (∑ σ, α σ) = 0 → (∑ σ, δ σ) = 0 →
          wordSupport δ ⊂ wordSupport α → 16 ≤ (wordSupport δ).card →
            FiberStationary α δ → ∃ lam : F, δ = lam • α

/-- Balanced zero-total induction with nonstationary proper-support cases
closed by the exact exchange theorem.  Only fiber-stationary large proper
pairs are passed to the supplied premise. -/
theorem exists_smul_of_fiberStationaryLargeProperSupport_of_minimalDetected_balanced
    {q : ℕ} (hq : 2 ≤ q)
    (hlarge : LargeProperSupportFiberStationaryBalancedZeroTotalDepthFourPartitionProperty F q)
    {α δ₀ : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α δ₀ (q + 2)) (hK : LowMarginKernel α 4)
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q)
    (hTmin : MinimalDetected α T)
    (hsumα : (∑ σ, α σ) = 0) (hsumδ₀ : (∑ σ, δ₀ σ) = 0) :
    ∃ lam : F, δ₀ = lam • α := by
  have hd : 2 ≤ q + 2 := by omega; done
  have hm : 1 ≤ 2 * q := by omega; done
  have ht : 4 ≤ q + 2 := by omega; done
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hTallowed : T.card < q + 2 := by omega; done
  have hmain : ∀ n : ℕ, ∀ δ : Equiv.Perm (Fin (2 * q)) → F,
      (wordSupport δ).card = n → PartitionProp α δ (q + 2) →
        (∑ σ, δ σ) = 0 → ∃ lam : F, δ = lam • α := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro δ hδcard hPδ hsumδ
        by_cases hdone : ∃ lam : F, δ = lam • α
        · exact hdone
        have hδsub : wordSupport δ ⊆ wordSupport α :=
          Zpd.PaperM2.ForwardResidualInduction.coeffSupport_subset_of_partitionProp_source
            hd hsource hPδ
        by_cases hcardlt : (wordSupport δ).card < (wordSupport α).card
        · have hδproper : wordSupport δ ⊂ wordSupport α := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨hδsub, ?_⟩
            intro heq
            rw [heq] at hcardlt
            exact lt_irrefl _ hcardlt
          by_cases hδlarge : 16 ≤ (wordSupport δ).card
          · by_cases hstat : FiberStationary α δ
            · exact hlarge α δ hPδ hK ⟨T, hTmin, hTcard⟩ hsumα hsumδ
                hδproper hδlarge hstat
            · have hdesc : ∃ lam : F, (wordSupport α \ wordSupport δ).card <
                  (sourceRatioFiber α δ lam).card := by
                unfold FiberStationary at hstat
                push Not at hstat
                exact hstat
              obtain ⟨lam, hfiber⟩ := hdesc
              obtain ⟨γ, hγdef, _hγne, _hγproper, hγcard, hsumγ, _hKγ, hPγ, _hγnot⟩ :=
                exists_zeroTotal_residual_descent_of_deficiency_lt_fiber
                  hd hm hsource ht hPδ hK hsumα hsumδ hδproper hdone hfiber
              have hγcardlt : (wordSupport γ).card < n := by
                rw [← hδcard]
                exact hγcard
              obtain ⟨mu, hmu⟩ := ih (wordSupport γ).card hγcardlt γ rfl hPγ hsumγ
              rw [hγdef] at hmu
              refine ⟨lam + mu, ?_⟩
              apply eq_add_smul_of_residual_eq_smul
              exact hmu
          · have hδsmall : (wordSupport δ).card < 16 := Nat.lt_of_not_ge hδlarge
            exact Zpd.PaperM2.ProperSupportBase.exists_smul_of_target_support_card_lt_sixteen
              ht hPδ hK hδsmall
        · have hδeq : wordSupport δ = wordSupport α :=
            Finset.eq_of_subset_of_card_le hδsub (Nat.le_of_not_gt hcardlt)
          obtain ⟨lam, hT⟩ := hPδ T hTallowed
          let γ : Equiv.Perm (Fin (2 * q)) → F := residual α δ lam
          have hγproper : wordSupport γ ⊂ wordSupport α := by
            dsimp only [γ]
            exact Zpd.PaperM2.BalancedZeroTotalDescent.wordSupport_residual_ssubset_of_minimalDetected_balanced
              hq hPδ hTcard hTmin hT
          have hγcardlt : (wordSupport γ).card < n := by
            rw [← hδcard, hδeq]
            exact Finset.card_lt_card hγproper
          have hPγ : PartitionProp α γ (q + 2) := by
            dsimp only [γ]
            exact partitionProp_residual hPδ lam
          have hsumγ : (∑ σ, γ σ) = 0 := by
            dsimp only [γ]
            rw [PartitionKernel.sum_residual, hsumα, hsumδ]
            ring
          obtain ⟨mu, hmu⟩ := ih (wordSupport γ).card hγcardlt γ rfl hPγ hsumγ
          dsimp only [γ] at hmu
          refine ⟨lam + mu, ?_⟩
          apply eq_add_smul_of_residual_eq_smul
          exact hmu
  exact hmain (wordSupport δ₀).card δ₀ rfl hP hsumδ₀

/-- Exact strengthened reduction: the balanced zero-total property is
 equivalent to its fiber-stationary large proper-support specialization. -/
theorem balancedZeroTotalDepthFourPartitionProperty_iff_fiberStationaryLargeProperSupport
    {q : ℕ} (hq : 2 ≤ q) :
    Zpd.PaperM2.BalancedZeroTotalInduction.BalancedZeroTotalDepthFourPartitionProperty
      F q ↔
    LargeProperSupportFiberStationaryBalancedZeroTotalDepthFourPartitionProperty F q := by
  constructor
  · intro h α δ hP hK hbalanced hsumα hsumδ _hproper _hlarge _hstat
    exact h α δ hP hK hsumα hsumδ hbalanced
  · intro h α δ hP hK hsumα hsumδ hbalanced
    obtain ⟨T, hTmin, hTcard⟩ := hbalanced
    exact exists_smul_of_fiberStationaryLargeProperSupport_of_minimalDetected_balanced
      hq h hP hK hTcard hTmin hsumα hsumδ

/-- The canonical large proper-support premise implies its weaker
fiber-stationary specialization by forgetting the extra hypothesis. -/
theorem fiberStationaryLargeProperSupport_of_largeProperSupport {q : ℕ}
    (h : Zpd.PaperM2.BalancedZeroTotalInduction.LargeProperSupportBalancedZeroTotalDepthFourPartitionProperty F q) :
    LargeProperSupportFiberStationaryBalancedZeroTotalDepthFourPartitionProperty F q := by
  intro α δ hP hK hbalanced hsumα hsumδ hproper hlarge _hstat
  exact h α δ hP hK hbalanced hsumα hsumδ hproper hlarge

/-- Every non-proportional `17/16` proper-support pair is fiber-stationary:
its deficiency is one and every ratio fiber has at most one word. -/
theorem fiberStationary_of_seventeen_sixteen {q : ℕ} (hq : 2 ≤ q)
    {α δ : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α δ (q + 2)) (hK : LowMarginKernel α 4)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (htarget : (wordSupport δ).card = 16)
    (hsource : (wordSupport α).card = 17)
    (hnot : ¬ ∃ c : F, δ = c • α) : FiberStationary α δ := by
  have hd : 2 ≤ q + 2 := by omega; done
  have ht : 4 ≤ q + 2 := by omega; done
  have hsourcerange : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hcompl := Finset.card_sdiff_add_card_eq_card hproper.1
  have hdeficiency : (wordSupport α \ wordSupport δ).card = 1 := by
    omega; done
  intro lam
  rw [hdeficiency]
  by_cases hfiber : 0 < (sourceRatioFiber α δ lam).card
  · have hbound := card_sourceRatioFiber_le_support_sub_pow
      (t := 4) hd hsourcerange ht hP hK hnot lam
    have hpow : (2 : ℕ) ^ 4 = 16 := by norm_num; done
    rw [hpow, hsource] at hbound
    exact hbound
  · have hzero : (sourceRatioFiber α δ lam).card = 0 :=
      Nat.eq_zero_of_not_pos hfiber
    rw [hzero]
    exact Nat.zero_le 1

/-- Sharp obstruction to target-support descent at the `17/16` endpoint.
Every occurring ratio fiber and the proper-support deficiency are both one,
so the residual remains a proper sixteen-word target with the complete
zero-total forward package. -/
theorem exists_zeroTotal_residual_stagnation_of_seventeen_sixteen
    {q : ℕ} (hq : 2 ≤ q) {α δ : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α δ (q + 2)) (hK : LowMarginKernel α 4)
    (hsumα : (∑ σ, α σ) = 0) (hsumδ : (∑ σ, δ σ) = 0)
    (hproper : wordSupport δ ⊂ wordSupport α)
    (htarget : (wordSupport δ).card = 16)
    (hsource : (wordSupport α).card = 17)
    (hnot : ¬ ∃ c : F, δ = c • α) {lam : F}
    (hfiber : 0 < (sourceRatioFiber α δ lam).card) :
    ∃ γ : Equiv.Perm (Fin (2 * q)) → F,
      (sourceRatioFiber α δ lam).card = 1 ∧
      (wordSupport α \ wordSupport δ).card = 1 ∧
      γ ≠ 0 ∧ wordSupport γ ⊂ wordSupport α ∧
      (wordSupport γ).card = 16 ∧
      (wordSupport γ).card = (wordSupport δ).card ∧
      (∑ σ, γ σ) = 0 ∧ LowMarginKernel γ 4 ∧ PartitionProp α γ (q + 2) ∧
      ¬ ∃ mu : F, γ = mu • α := by
  have hd : 2 ≤ q + 2 := by omega; done
  have ht : 4 ≤ q + 2 := by omega; done
  have hsourcerange : 2 * q < 2 * (q + 2) - 3 := by omega; done
  have hcompl := Finset.card_sdiff_add_card_eq_card hproper.1
  have hdeficiency : (wordSupport α \ wordSupport δ).card = 1 := by
    omega; done
  have hfiberle : (sourceRatioFiber α δ lam).card ≤ 1 := by
    have hbound := card_sourceRatioFiber_le_support_sub_pow
      (t := 4) hd hsourcerange ht hP hK hnot lam
    have hpow : (2 : ℕ) ^ 4 = 16 := by norm_num; done
    rw [hpow, hsource] at hbound
    exact hbound
  have hfiberone : (sourceRatioFiber α δ lam).card = 1 :=
    Nat.le_antisymm hfiberle hfiber
  let γ : Equiv.Perm (Fin (2 * q)) → F := residual α δ lam
  have hcount := card_sourceRatioFiber_add_card_residual hd hsourcerange hP lam
  have hγcard : (wordSupport γ).card = 16 := by
    dsimp only [γ]
    omega; done
  have hformula : wordSupport γ = wordSupport α \ sourceRatioFiber α δ lam := by
    dsimp only [γ]
    exact wordSupport_residual_eq_sdiff_sourceRatioFiber hd hsourcerange hP lam
  have hsub : wordSupport γ ⊆ wordSupport α := by
    rw [hformula]
    exact Finset.sdiff_subset
  have hproperγ : wordSupport γ ⊂ wordSupport α := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    rw [hγcard, hsource] at hc
    exact (Nat.ne_of_lt (of_decide_eq_true rfl : 16 < 17)) hc
  have hγne : γ ≠ 0 := by
    dsimp only [γ]
    exact residual_ne_zero_of_not_exists_smul lam hnot
  have hsumγ : (∑ σ, γ σ) = 0 := by
    dsimp only [γ]
    rw [PartitionKernel.sum_residual, hsumα, hsumδ]
    ring
  have hKγ : LowMarginKernel γ 4 := by
    dsimp only [γ]
    exact Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      ht hP hK lam
  have hPγ : PartitionProp α γ (q + 2) := by
    dsimp only [γ]
    exact partitionProp_residual hP lam
  have hγnot : ¬ ∃ mu : F, γ = mu • α := by
    dsimp only [γ]
    exact residual_not_exists_smul_of_not_exists_smul lam hnot
  exact ⟨γ, hfiberone, hdeficiency, hγne, hproperγ, hγcard,
    hγcard.trans htarget.symm, hsumγ, hKγ, hPγ, hγnot⟩

end Zpd.PaperM2.FiberStationaryProperSupport
