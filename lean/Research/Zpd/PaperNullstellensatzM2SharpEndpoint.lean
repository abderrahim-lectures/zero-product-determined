import Research.Zpd.PaperNullstellensatzM2SupportEquality
import Research.Zpd.PaperNullstellensatzM2SupportFiberAudit
import Research.Zpd.PaperNullstellensatzM2SeparatorAssembly

/-!
# Sharp isolation at the exponential support endpoint

The existing support lower bound uses relative isolation but its endpoint
corollary records only a detected set. At exact support `2 ^ t`, the same
argument in fact isolates a support word by a set of cardinality exactly `t`.
The low-margin hypothesis excludes every smaller isolating set. This module
preserves that extra information and derives the minimal-detected form.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SharpEndpoint

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportEquality

universe u

variable {m : ℕ} {F : Type u} [Field F]
variable {α : Equiv.Perm (Fin m) → F}

/-- A support word isolated relative to the support has its own coefficient as
its staircase block sum. Words outside the support make no contribution. -/
lemma partSum_eq_apply_of_isolatesIn_support {U : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)}
    (hisol : IsolatesIn (wordSupport α) U σ) :
    partSum α U σ = α σ := by
  unfold partSum
  apply Finset.sum_eq_single σ
  · intro τ hτ hτσ
    by_contra hατ
    have hτsupport : τ ∈ wordSupport α := mem_wordSupport.mpr hατ
    have hsame : SameBlock U σ τ := (Finset.mem_filter.mp hτ).2
    exact hτσ (hisol τ hτsupport hsame)
  · intro hσnot
    have hσmem : σ ∈ Finset.univ.filter (fun τ => SameBlock U σ τ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ, sameBlock_refl U σ⟩
    exact (hσnot hσmem).elim

/-- Sharp form of the exponential endpoint: a nonzero depth-`t` kernel vector
with exactly `2 ^ t` support words has a `t`-set isolating one of its support
words. Consequently that set is detected and its block sum is nonzero. -/
theorem exists_isolating_detected_of_support_card_eq_two_pow
    (hα : α ≠ 0) (t : ℕ) (hcard : (wordSupport α).card = 2 ^ t)
    (hK : LowMarginKernel α t) :
    ∃ (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)),
      U.card = t ∧ σ ∈ wordSupport α ∧
      IsolatesIn (wordSupport α) U σ ∧
      partSum α U σ = α σ ∧ Detected α U := by
  obtain ⟨U, σ, hUle, hσ, hisol⟩ :=
    exists_isolatesIn_of_card_le_two_pow (m := m) t (wordSupport α)
      (wordSupport_nonempty_of_ne_zero hα) hcard.le
  have hsum : partSum α U σ = α σ :=
    partSum_eq_apply_of_isolatesIn_support hisol
  have hUcard : U.card = t := by
    apply le_antisymm hUle
    by_contra hnot
    have hUlt : U.card < t := Nat.lt_of_not_ge hnot
    have hzero : partSum α U σ = 0 := hK U hUlt σ
    have hασzero : α σ = 0 := by rw [← hsum, hzero]
    exact (mem_wordSupport.mp hσ) hασzero
  have hdet : Detected α U := by
    refine ⟨σ, ?_⟩
    rw [hsum]
    exact mem_wordSupport.mp hσ
  exact ⟨U, σ, hUcard, hσ, hisol, hsum, hdet⟩

/-- At depth four on ten labels, exact sixteen-word support supplies an
inclusion-minimal detected four-set isolating a support word. -/
theorem exists_minimalDetected_isolating_of_support_card_eq_sixteen
    {α : Equiv.Perm (Fin 10) → F} (hα : α ≠ 0)
    (hcard : (wordSupport α).card = 16) (hK : LowMarginKernel α 4) :
    ∃ (U : Finset (Fin 10)) (σ : Equiv.Perm (Fin 10)),
      MinimalDetected α U ∧ U.card = 4 ∧ σ ∈ wordSupport α ∧
      IsolatesIn (wordSupport α) U σ ∧ partSum α U σ = α σ := by
  have hpow : (2 : ℕ) ^ 4 = 16 := by exact rfl
  have hcardpow : (wordSupport α).card = 2 ^ 4 := by rw [hpow, hcard]
  obtain ⟨U, σ, hUcard, hσ, hisol, hsum, hdet⟩ :=
    exists_isolating_detected_of_support_card_eq_two_pow hα 4 hcardpow hK
  have hmin : MinimalDetected α U := by
    refine ⟨hdet, ?_⟩
    intro V hVU hVdet
    obtain ⟨τ, hτ⟩ := hVdet
    have hVcard : V.card < 4 := by
      have hlt : V.card < U.card := Finset.card_lt_card hVU
      have hfinal : V.card < 4 := by omega
      exact hfinal
    exact hτ (hK V hVcard τ)
  exact ⟨U, σ, hmin, hUcard, hσ, hisol, hsum⟩


/-- At seventeen source words, every nonempty ratio fiber is a singleton and
its residual has an isolating minimal detected four-set.  The isolated word is
a source word outside that ratio fiber. -/
theorem exists_minimalDetected_isolating_residual_of_support_card_eq_seventeen
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card = 17) (lam : F)
    (hfiber : (Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lam).Nonempty) :
    ∃ (U : Finset (Fin 10)) (σ : Equiv.Perm (Fin 10)),
      MinimalDetected (residual α β lam) U ∧ U.card = 4 ∧
      σ ∈ wordSupport α \
        Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lam ∧
      IsolatesIn (wordSupport (residual α β lam)) U σ ∧
      partSum (residual α β lam) U σ = residual α β lam σ := by
  have hresne : residual α β lam ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨lam, ?_⟩
    funext τ
    have hτ := congrFun hzero τ
    change β τ - lam * α τ = 0 at hτ
    change β τ = lam * α τ
    exact sub_eq_zero.mp hτ
  have hfiberLe : (Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lam).card ≤ 1 :=
    Zpd.PaperM2.SupportFiberAudit.card_sourceRatioFiber_le_one_of_support_card_le_seventeen
      hP hK hnot hcard.le lam
  have hfiberCard : (Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lam).card = 1 :=
    le_antisymm hfiberLe (Finset.card_pos.mpr hfiber)
  have hcount :=
    Zpd.PaperM2.SupportFiberAudit.card_sourceRatioFiber_add_card_residual
      (d := 7) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP lam
  have hcardRes : (wordSupport (residual α β lam)).card = 16 := by
    have hfinal : (wordSupport (residual α β lam)).card = 16 := by omega
    exact hfinal
  have hKres : LowMarginKernel (residual α β lam) 4 :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      (of_decide_eq_true rfl) hP hK lam
  obtain ⟨U, σ, hmin, hUcard, hσ, hisol, hsum⟩ :=
    exists_minimalDetected_isolating_of_support_card_eq_sixteen
      hresne hcardRes hKres
  have hσsource : σ ∈ wordSupport α \
      Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lam := by
    rw [← Zpd.PaperM2.SupportFiberAudit.wordSupport_residual_eq_sdiff_sourceRatioFiber
      (d := 7) (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP lam]
    exact hσ
  exact ⟨U, σ, hmin, hUcard, hσsource, hisol, hsum⟩

/-- A minimal detected four-set makes its local-scalar ratio fiber nonempty. -/
lemma sourceRatioFiber_nonempty_of_minimalDetected_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {A : Finset (Fin 10)} (hAcard : A.card = 4)
    (hAmin : MinimalDetected α A) {lam : F}
    (hA : ∀ σ, partSum β A σ = lam * partSum α A σ) :
    (Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lam).Nonempty := by
  obtain ⟨τ, hτne, hτzero⟩ :=
    Zpd.PaperM2.DepthFourLower.exists_support_residual_eq_zero_of_minimalDetected_card_four
      hP hAcard hAmin hA
  have heq : β τ = lam * α τ := by
    apply sub_eq_zero.mp
    exact hτzero
  refine ⟨τ, Finset.mem_filter.mpr ⟨mem_wordSupport.mpr hτne, heq⟩⟩


/-- The target-minimal four-set residual is an involution on normalized
configurations.  After subtracting its scalar, `C` is the zero four-set, the
old zero-scalar five-block `B` is the nonzero five-set, and the old zero
four-set `A` is target-minimal.  Subtracting `-lamC` recovers `β`. -/
theorem exists_dual_configuration_of_target_minimalDetected_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ (γ : Equiv.Perm (Fin 10) → F) (B : Finset (Fin 10)) (lamC : F),
      γ = residual α β lamC ∧ PartitionProp α γ 7 ∧
      Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α γ C B (-lamC) ∧
      MinimalDetected γ A ∧ residual α γ (-lamC) = β := by
  obtain ⟨B, D, lamC, hBA, hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, hBDcard, hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig hCminβ hCcard
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hAT⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hK
  let γ : Equiv.Perm (Fin 10) → F := residual α β lamC
  have hPγ : PartitionProp α γ 7 := by
    dsimp only [γ]
    exact Zpd.PaperM2.PartitionKernel.partitionProp_residual hP lamC
  have hCγzero : ∀ σ, partSum γ C σ = 0 := by
    intro σ
    dsimp only [γ]
    rw [partSum_residual, hC σ, sub_self]
  have hBγ : ∀ σ, partSum γ B σ = -lamC * partSum α B σ := by
    intro σ
    dsimp only [γ]
    rw [partSum_residual, hB σ, zero_mul, zero_sub, neg_mul]
  have hAγ : ∀ σ, partSum γ A σ = -lamC * partSum α A σ := by
    intro σ
    dsimp only [γ]
    rw [partSum_residual, hAzero σ, zero_sub, neg_mul]
  have hAγdet : Detected γ A := by
    obtain ⟨σ, hσ⟩ := hAmin.1
    refine ⟨σ, ?_⟩
    rw [hAγ σ]
    exact mul_ne_zero (neg_ne_zero.mpr hlamC) hσ
  have hAγmin : MinimalDetected γ A := by
    refine ⟨hAγdet, ?_⟩
    intro V hVA hVdet
    obtain ⟨σ, hσ⟩ := hVdet
    have hVcard : V.card < 4 := by
      have hlt : V.card < A.card := Finset.card_lt_card hVA
      have hfinal : V.card < 4 := by omega
      exact hfinal
    have hαzero : partSum α V σ = 0 := hK V hVcard σ
    have hβzero : partSum β V σ = 0 := hKβ V hVcard σ
    have hγzero : partSum γ V σ = 0 := by
      dsimp only [γ]
      rw [partSum_residual, hαzero, hβzero, mul_zero, sub_zero]
    exact hσ hγzero
  have hCDdisj : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    exact (Finset.mem_compl.mp (hDC hxD)) hxC
  have hBdiff : B \ D = B ∩ C := by
    ext x
    constructor
    · intro hx
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
      have hxD : x ∉ D := (Finset.mem_sdiff.mp hx).2
      apply Finset.mem_inter.mpr
      refine ⟨hxB, ?_⟩
      by_contra hxC
      have hxA : x ∉ A := by
        intro hxA
        exact (Finset.mem_compl.mp (hBA hxB)) hxA
      have hxR : x ∈ (A ∪ C)ᶜ := by
        apply Finset.mem_compl.mpr
        intro hxUnion
        rcases Finset.mem_union.mp hxUnion with hxA' | hxC'
        · exact hxA hxA'
        · exact hxC hxC'
      have hxBD : x ∈ B ∩ D := by
        rw [hBD]
        exact hxR
      exact hxD (Finset.mem_inter.mp hxBD).2
    · intro hx
      have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
      have hxC : x ∈ C := (Finset.mem_inter.mp hx).2
      apply Finset.mem_sdiff.mpr
      refine ⟨hxB, ?_⟩
      intro hxD
      exact (Finset.disjoint_left.mp hCDdisj hxC hxD).elim
  have hBdiffCard : (B \ D).card = 2 := by
    have hc := Finset.card_sdiff_add_card_inter B D
    rw [hBcard, hBDcard] at hc
    have hfinal : (B \ D).card = 2 := by omega
    exact hfinal
  have hCBcard : (C ∩ B).card = 2 := by
    rw [Finset.inter_comm, ← hBdiff]
    exact hBdiffCard
  have hconfigDual :
      Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α γ C B (-lamC) := by
    exact ⟨hCmin, hCcard, hBmin, hBcard, hCγzero, hBγ,
      neg_ne_zero.mpr hlamC, hCBcard⟩
  have hinvolution : residual α γ (-lamC) = β := by
    funext σ
    change β σ - lamC * α σ - (-lamC) * α σ = β σ
    rw [neg_mul, sub_neg_eq_add, sub_add_cancel]
  exact ⟨γ, B, lamC, rfl, hPγ, hconfigDual, hAγmin, hinvolution⟩


/-- Seventeen-word form of the residual target-four geometry.  Both the zero
scalar and the nonzero scalar at `C` have singleton ratio fibers, and each of
the two sixteen-word residuals has an isolating minimal detected four-set. -/
theorem exists_dual_isolating_residuals_of_target_minimalDetected_four_of_support_card_eq_seventeen
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) (hcard : (wordSupport α).card = 17)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (∃ (U : Finset (Fin 10)) (σ : Equiv.Perm (Fin 10)),
        MinimalDetected (residual α β 0) U ∧ U.card = 4 ∧
        σ ∈ wordSupport α \
          Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β 0 ∧
        IsolatesIn (wordSupport (residual α β 0)) U σ ∧
        partSum (residual α β 0) U σ = residual α β 0 σ) ∧
      (∃ (V : Finset (Fin 10)) (τ : Equiv.Perm (Fin 10)),
        MinimalDetected (residual α β lamC) V ∧ V.card = 4 ∧
        τ ∈ wordSupport α \
          Zpd.PaperM2.SupportFiberAudit.sourceRatioFiber α β lamC ∧
        IsolatesIn (wordSupport (residual α β lamC)) V τ ∧
        partSum (residual α β lamC) V τ = residual α β lamC τ) := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hAT⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  obtain ⟨lamC, hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  have hfiberZero :=
    sourceRatioFiber_nonempty_of_minimalDetected_card_four hP hAcard hAmin hA
  have hfiberC :=
    sourceRatioFiber_nonempty_of_minimalDetected_card_four hP hCcard hCmin hC
  have hsharpZero :=
    exists_minimalDetected_isolating_residual_of_support_card_eq_seventeen
      hP hK hnot hcard 0 hfiberZero
  have hsharpC :=
    exists_minimalDetected_isolating_residual_of_support_card_eq_seventeen
      hP hK hnot hcard lamC hfiberC
  exact ⟨lamC, hlamC, hCmin, hC, hsharpZero, hsharpC⟩

end Zpd.PaperM2.SharpEndpoint

