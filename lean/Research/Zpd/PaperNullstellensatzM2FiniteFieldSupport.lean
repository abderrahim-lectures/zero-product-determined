import Research.Zpd.PaperNullstellensatzM2UniformTargetClosed
import Research.Zpd.PaperNullstellensatzM2SupportFiberAudit

/-!
# Finite-field support counting through residual ratio fibers

For a non-proportional depth-four pair at `(d,m) = (7,10)`, subtracting a
pointwise ratio leaves a nonzero residual with at least sixteen support words.
Thus a ratio fiber has at most `N - 16` words when the source has `N` support
words.  Partitioning the source support by its pointwise ratio gives
`N ≤ (N - 16) * |F|` over every finite field.  The resulting strict inequality
is an elementary sufficient condition for global proportionality.

In particular, the first open depth-four instance is closed below 32 source
support words over a two-element field, below 24 over a three-element field,
and below 22 over a four-element field.  These are support-bounded results;
no unrestricted `TargetMinimalFourExclusion` is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FiniteFieldSupport

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.SupportFiberAudit
open Zpd.PaperM2.SeparatorAssembly

universe u

variable {F : Type u} [Field F]

/-- The fibers of the pointwise ratio on the source support are exactly the
existing residual ratio fibers. -/
lemma filter_ratio_eq_sourceRatioFiber
    {α β : Equiv.Perm (Fin 10) → F} (lam : F) :
    (wordSupport α).filter (fun σ => β σ / α σ = lam) =
      sourceRatioFiber α β lam := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨hσmem, hratio⟩ := Finset.mem_filter.mp hσ
    have hα : α σ ≠ 0 := mem_wordSupport.mp hσmem
    apply Finset.mem_filter.mpr
    refine ⟨hσmem, ?_⟩
    rw [← hratio]
    exact (div_mul_cancel₀ (β σ) hα).symm
  · intro hσ
    obtain ⟨hσmem, heq⟩ := Finset.mem_filter.mp hσ
    have hα : α σ ≠ 0 := mem_wordSupport.mp hσmem
    apply Finset.mem_filter.mpr
    refine ⟨hσmem, ?_⟩
    exact (div_eq_iff hα).mpr heq

/-- Every ratio fiber has at most `N - 16` elements, where `N` is the source
support cardinality.  Unlike the seventeen-word argument, this retains the
larger fibers and counts all of them. -/
theorem card_sourceRatioFiber_le_support_sub_sixteen
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α)
    (lam : F) :
    (sourceRatioFiber α β lam).card ≤ (wordSupport α).card - 16 := by
  have hbound := two_pow_add_card_sourceRatioFiber_le
    (t := 4) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) hP hK hnot lam
  have hpow : (2 : ℕ) ^ 4 = 16 := rfl
  rw [hpow] at hbound
  have hfinal : (sourceRatioFiber α β lam).card ≤
      (wordSupport α).card - 16 := by
        omega; done
  exact hfinal

/-- The finite-field ratio-counting inequality.  A non-proportional pair with
`N` source support words satisfies `N ≤ (N - 16) * |F|`. -/
theorem support_card_le_sub_sixteen_mul_fintype_card [Fintype F]
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α) :
    (wordSupport α).card ≤
      ((wordSupport α).card - 16) * Fintype.card F := by
  let S : Finset (Equiv.Perm (Fin 10)) := wordSupport α
  let r : Equiv.Perm (Fin 10) → F := fun σ => β σ / α σ
  change S.card ≤ (S.card - 16) * Fintype.card F
  have hfiber : ∀ lam : F, (S.filter (fun σ => r σ = lam)).card ≤
      S.card - 16 := by
    intro lam
    have heq : S.filter (fun σ => r σ = lam) = sourceRatioFiber α β lam := by
      dsimp only [S, r]
      exact filter_ratio_eq_sourceRatioFiber lam
    rw [heq]
    exact card_sourceRatioFiber_le_support_sub_sixteen hP hK hnot lam
  have hcount : S.card ≤ (S.card - 16) * (S.image r).card := by
    apply Finset.card_le_mul_card_image
    intro lam _hlam
    exact hfiber lam
  have himage : (S.image r).card ≤ Fintype.card F := Finset.card_le_univ _
  have hmul : (S.card - 16) * (S.image r).card ≤
      (S.card - 16) * Fintype.card F :=
    Nat.mul_le_mul_left (S.card - 16) himage
  exact hcount.trans hmul

/-- A strict reverse of the ratio-counting inequality forces global
proportionality.  This packages the exact arithmetic condition used by all
finite-field sparse corollaries. -/
theorem exists_smul_of_sub_sixteen_mul_fintype_card_lt_support [Fintype F]
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4)
    (hbound : ((wordSupport α).card - 16) * Fintype.card F <
      (wordSupport α).card) :
    ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hle := support_card_le_sub_sixteen_mul_fintype_card hP hK hnot
  have hgt : (wordSupport α).card ≤
      ((wordSupport α).card - 16) * Fintype.card F := hle
  exact (Nat.not_le_of_gt hbound) hgt

/-- At exactly eighteen source words, a non-proportional pair requires at
least nine field elements.  This extends the exact-seventeen-word certificate
to the first support cardinality with two-word ratio fibers. -/
theorem nine_le_fintype_card_of_support_card_eq_eighteen [Fintype F]
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card = 18) : 9 ≤ Fintype.card F := by
  have hbound := support_card_le_sub_sixteen_mul_fintype_card hP hK hnot
  rw [hcard] at hbound
  have hfinal : 9 ≤ Fintype.card F := by
    omega; done
  exact hfinal

/-- The exact-eighteen-word case is closed over every finite field with at
most eight elements. -/
theorem exists_smul_of_support_card_eq_eighteen_of_fintype_card_le_eight
    [Fintype F] (hF : Fintype.card F ≤ 8)
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) (hcard : (wordSupport α).card = 18) :
    ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hlarge := nine_le_fintype_card_of_support_card_eq_eighteen
    hP hK hnot hcard
  have hfinal : False := by
    omega; done
  exact hfinal

/-- Over a two-element field, every depth-four partition pair with fewer than
32 source support words is globally proportional. -/
theorem exists_smul_of_fintype_card_two_of_support_lt_thirtyTwo [Fintype F]
    (hF : Fintype.card F = 2) {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport α).card < 32) :
    ∃ lam : F, β = lam • α := by
  by_cases hsmall : (wordSupport α).card ≤ 16
  · apply Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) hP hK
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rw [hpow]
    exact hsmall
  · apply exists_smul_of_sub_sixteen_mul_fintype_card_lt_support hP hK
    rw [hF]
    have hlarge : 16 < (wordSupport α).card := Nat.lt_of_not_ge hsmall
    have hfinal : ((wordSupport α).card - 16) * 2 <
        (wordSupport α).card := by
          omega; done
    exact hfinal

/-- Over a three-element field, every depth-four partition pair with fewer
than 24 source support words is globally proportional. -/
theorem exists_smul_of_fintype_card_three_of_support_lt_twentyFour [Fintype F]
    (hF : Fintype.card F = 3) {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport α).card < 24) :
    ∃ lam : F, β = lam • α := by
  by_cases hsmall : (wordSupport α).card ≤ 16
  · apply Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) hP hK
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rw [hpow]
    exact hsmall
  · apply exists_smul_of_sub_sixteen_mul_fintype_card_lt_support hP hK
    rw [hF]
    have hlarge : 16 < (wordSupport α).card := Nat.lt_of_not_ge hsmall
    have hfinal : ((wordSupport α).card - 16) * 3 <
        (wordSupport α).card := by
          omega; done
    exact hfinal

/-- Over a four-element field, every depth-four partition pair with fewer
than 22 source support words is globally proportional. -/
theorem exists_smul_of_fintype_card_four_of_support_lt_twentyTwo [Fintype F]
    (hF : Fintype.card F = 4) {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hcard : (wordSupport α).card < 22) :
    ∃ lam : F, β = lam • α := by
  by_cases hsmall : (wordSupport α).card ≤ 16
  · apply Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_partitionProp_of_lowMarginKernel_of_support_card_le
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) hP hK
    have hpow : (2 : ℕ) ^ 4 = 16 := rfl
    rw [hpow]
    exact hsmall
  · apply exists_smul_of_sub_sixteen_mul_fintype_card_lt_support hP hK
    rw [hF]
    have hlarge : 16 < (wordSupport α).card := Nat.lt_of_not_ge hsmall
    have hfinal : ((wordSupport α).card - 16) * 4 <
        (wordSupport α).card := by
          omega; done
    exact hfinal

/-- A normalized zero-four/nonzero-five certificate is incompatible with
global proportionality: its two detected sets force the global scalar to be
both zero and the nonzero five-set scalar. -/
theorem false_of_zeroFourFiveConfigurationAt_of_exists_smul
    {α β : Equiv.Perm (Fin 10) → F} {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hdone : ∃ lam : F, β = lam • α) : False := by
  obtain ⟨hAmin, _hAcard, hTmin, _hTcard, hAzero, hT, hmu, _hinter⟩ := hconfig
  obtain ⟨lam, hlam⟩ := hdone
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
  exact hmu hmuzero

/-- The arithmetic form of the finite-field support bound rules out the
whole normalized zero-four/nonzero-five configuration. -/
theorem false_of_zeroFourFiveConfigurationAt_of_sub_sixteen_mul_fintype_card_lt_support
    [Fintype F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hbound : ((wordSupport α).card - 16) * Fintype.card F <
      (wordSupport α).card) : False := by
  have hdone := exists_smul_of_sub_sixteen_mul_fintype_card_lt_support
    hP hK hbound
  exact false_of_zeroFourFiveConfigurationAt_of_exists_smul hconfig hdone

/-- Sparse finite-field version of the normalized configuration exclusion.
In particular, no target-minimal four-set can occur in such a configuration,
because the entire normalized configuration is contradictory. -/
theorem false_of_zeroFourFiveConfigurationAt_of_fintype_card_two_of_support_lt_thirtyTwo
    [Fintype F] (hF : Fintype.card F = 2)
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hcard : (wordSupport α).card < 32) : False := by
  have hdone := exists_smul_of_fintype_card_two_of_support_lt_thirtyTwo
    hF hP hK hcard
  exact false_of_zeroFourFiveConfigurationAt_of_exists_smul hconfig hdone

/-- The remaining target-minimal-four exclusion is exactly normalized
zero-four/nonzero-five synchronization; the constructive uniform-target
separator supplies the forward implication. -/
theorem targetMinimalFourExclusion_iff_zeroFourFiveScalarSync :
    TargetMinimalFourExclusion F ↔ ZeroFourFiveScalarSync F := by
  constructor
  · exact zeroFourFiveScalarSync_of_targetMinimalFourExclusion
  · intro hsync α β hP hK A T mu hconfig C _hCmin
    have hfalse : False := hsync α β hP hK ⟨A, T, mu, hconfig⟩
    exact hfalse.elim

/-- The same gap is exactly the pure staircase partition lemma at `(7,10)`.
This does not assert that lemma; it identifies the precise remaining input. -/
theorem targetMinimalFourExclusion_iff_partitionLemma_seven_ten :
    TargetMinimalFourExclusion F ↔ PartitionLemma F 7 10 := by
  rw [targetMinimalFourExclusion_iff_zeroFourFiveScalarSync]
  constructor
  · intro hsync
    exact Zpd.PaperM2.DepthFourReduction.partitionLemma_evenBoundary_of_depthFour
      (depthFourPartitionProperty_five_of_zeroFourFiveScalarSync hsync)
  · intro hPart
    apply zeroFourFiveScalarSync_of_depthFourPartitionProperty
    intro α β hP _hK
    exact hPart α β hP

end Zpd.PaperM2.FiniteFieldSupport
