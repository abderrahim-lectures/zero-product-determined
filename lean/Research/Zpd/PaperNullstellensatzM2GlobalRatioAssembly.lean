import Research.Zpd.PaperNullstellensatzM2MinimalSupportAudit
import Research.Zpd.PaperNullstellensatzM2SupportFiberAudit

/- The project source audit requires an explicit terminal step after arithmetic;
`done` is used as that marker and is intentionally inert after closed goals. -/
set_option linter.unusedTactic false

/-!
# Ratio-color support bounds at arbitrary staircase boundaries

The residual support theorem applies at every depth, not only at `(7, 10)`.
We count the pointwise source/target ratios which actually occur, rather than
immediately replacing that number by the cardinality of the field.  The
result is an all-field support criterion and new sparse finite-field closures
at the odd depth-five boundary `(8, 11)`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.GlobalRatioAssembly

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportFiberAudit

universe u

variable {F : Type u} [Field F]

/-- The finite set of pointwise ratios occurring on the source support. -/
noncomputable def ratioColors {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) : Finset F :=
  (wordSupport α).image (fun σ => β σ / α σ)

/-- Division and multiplication describe the same ratio fiber on support. -/
lemma filter_ratio_eq_sourceRatioFiber_general {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (lam : F) :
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

/-- A nonzero residual of depth `t` leaves at most `N - 2^t` words in each
pointwise ratio fiber. -/
theorem card_sourceRatioFiber_le_support_sub_pow {m d t : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hK : LowMarginKernel α t) (hnot : ¬ ∃ lam : F, β = lam • α) (lam : F) :
    (sourceRatioFiber α β lam).card ≤ (wordSupport α).card - 2 ^ t := by
  have hbound := two_pow_add_card_sourceRatioFiber_le
    hd hsource ht hP hK hnot lam
  have hfinal : (sourceRatioFiber α β lam).card ≤
      (wordSupport α).card - 2 ^ t := by
    omega; done
  exact hfinal

/-- The number of ratio colors, rather than the field size, controls source
support in every non-proportional low-margin pair. -/
theorem support_card_le_sub_pow_mul_ratioColors {m d t : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hK : LowMarginKernel α t) (hnot : ¬ ∃ lam : F, β = lam • α) :
    (wordSupport α).card ≤
      ((wordSupport α).card - 2 ^ t) * (ratioColors α β).card := by
  let S : Finset (Equiv.Perm (Fin m)) := wordSupport α
  let r : Equiv.Perm (Fin m) → F := fun σ => β σ / α σ
  have hfiber : ∀ lam : F, (S.filter (fun σ => r σ = lam)).card ≤
      S.card - 2 ^ t := by
    intro lam
    have heq : S.filter (fun σ => r σ = lam) = sourceRatioFiber α β lam := by
      dsimp only [S, r]
      exact filter_ratio_eq_sourceRatioFiber_general α β lam
    rw [heq]
    exact card_sourceRatioFiber_le_support_sub_pow
      hd hsource ht hP hK hnot lam
  have hcount : S.card ≤ (S.card - 2 ^ t) * (S.image r).card := by
    apply Finset.card_le_mul_card_image
    intro lam _hlam
    exact hfiber lam
  change S.card ≤ (S.card - 2 ^ t) * (S.image r).card
  exact hcount

/-- Finite fields supply a uniform upper bound for the number of ratio colors. -/
theorem support_card_le_sub_pow_mul_fintypeCard [Fintype F] {m d t : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hK : LowMarginKernel α t) (hnot : ¬ ∃ lam : F, β = lam • α) :
    (wordSupport α).card ≤
      ((wordSupport α).card - 2 ^ t) * Fintype.card F := by
  have hcount := support_card_le_sub_pow_mul_ratioColors
    hd hsource ht hP hK hnot
  have himage : (ratioColors α β).card ≤ Fintype.card F := Finset.card_le_univ _
  have hmul : ((wordSupport α).card - 2 ^ t) * (ratioColors α β).card ≤
      ((wordSupport α).card - 2 ^ t) * Fintype.card F :=
    Nat.mul_le_mul_left _ himage
  exact hcount.trans hmul

/-- Strictly reversing the ratio-color inequality forces proportionality over
an arbitrary field. -/
theorem exists_smul_of_sub_pow_mul_ratioColors_lt_support {m d t : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hK : LowMarginKernel α t)
    (hbound : ((wordSupport α).card - 2 ^ t) * (ratioColors α β).card <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hle := support_card_le_sub_pow_mul_ratioColors
    hd hsource ht hP hK hnot
  exact (Nat.not_le_of_gt hbound) hle

/-- Finite-field form of the arbitrary-depth proportionality criterion. -/
theorem exists_smul_of_sub_pow_mul_fintypeCard_lt_support [Fintype F] {m d t : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) (ht : t ≤ d)
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    (hK : LowMarginKernel α t)
    (hbound : ((wordSupport α).card - 2 ^ t) * Fintype.card F <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  by_contra hnot
  have hle := support_card_le_sub_pow_mul_fintypeCard
    hd hsource ht hP hK hnot
  exact (Nat.not_le_of_gt hbound) hle

/-- Even-boundary specialization at depth four. -/
theorem exists_smul_of_evenBoundary_of_ratio_bound [Fintype F] {q : ℕ}
    (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hK : LowMarginKernel α 4)
    (hbound : ((wordSupport α).card - 16) * Fintype.card F <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  apply exists_smul_of_sub_pow_mul_fintypeCard_lt_support
    (t := 4) (by omega; done) (by omega; done) (by omega; done) hP hK
  have hpow : (2 : ℕ) ^ 4 = 16 := by norm_num; done
  rw [hpow]
  exact hbound

/-- Odd-boundary specialization at depth five. -/
theorem exists_smul_of_oddBoundary_of_ratio_bound [Fintype F] {q : ℕ}
    (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q + 1)) → F}
    (hP : PartitionProp α β (q + 3)) (hK : LowMarginKernel α 5)
    (hbound : ((wordSupport α).card - 32) * Fintype.card F <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  apply exists_smul_of_sub_pow_mul_fintypeCard_lt_support
    (t := 5) (by omega; done) (by omega; done) (by omega; done) hP hK
  have hpow : (2 : ℕ) ^ 5 = 32 := by norm_num; done
  rw [hpow]
  exact hbound

/-- Full even-boundary form: small detected sets are closed by parity, and
all remaining sources satisfy the depth-four low-margin hypothesis. -/
theorem exists_smul_of_evenBoundary_of_ratio_bound_any_source [Fintype F] {q : ℕ}
    (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hbound : ((wordSupport α).card - 16) * Fintype.card F <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin (2 * q)), Detected α H ∧ H.card ≤ 3
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_even_boundary_of_card_le_three
      (q := q) hP hHdet hHcard
  · have hK : LowMarginKernel α 4 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 3 := by omega; done
      exact hsmall ⟨U, hdet, hUle⟩
    exact exists_smul_of_evenBoundary_of_ratio_bound hq hP hK hbound

/-- Full odd-boundary form, with no low-margin or detected-set premise. -/
theorem exists_smul_of_oddBoundary_of_ratio_bound_any_source [Fintype F] {q : ℕ}
    (hq : 2 ≤ q) {α β : Equiv.Perm (Fin (2 * q + 1)) → F}
    (hP : PartitionProp α β (q + 3))
    (hbound : ((wordSupport α).card - 32) * Fintype.card F <
      (wordSupport α).card) : ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin (2 * q + 1)), Detected α H ∧ H.card ≤ 4
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_odd_boundary_of_card_le_four
      (q := q) hP hHdet hHcard
  · have hK : LowMarginKernel α 5 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 4 := by omega; done
      exact hsmall ⟨U, hdet, hUle⟩
    exact exists_smul_of_oddBoundary_of_ratio_bound hq hP hK hbound

/-- At `(8, 11)` over a two-element field, every source with fewer than 64
support words is closed, with no low-margin hypothesis in the statement. -/
theorem exists_smul_of_eight_eleven_of_fintypeCard_two_of_support_lt_sixtyFour
    [Fintype F] (hF : Fintype.card F = 2)
    {α β : Equiv.Perm (Fin 11) → F} (hP : PartitionProp α β 8)
    (hcard : (wordSupport α).card < 64) : ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin 11), Detected α H ∧ H.card ≤ 4
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_odd_boundary_of_card_le_four
      (q := 5) hP hHdet hHcard
  · have hK : LowMarginKernel α 5 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 4 := by omega; done
      exact hsmall ⟨U, hdet, hUle⟩
    by_cases hmin : (wordSupport α).card ≤ 32
    · exact Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_oddBoundary_of_support_card_le_thirtyTwo
        (q := 5) (by omega; done) hP hmin
    · apply exists_smul_of_oddBoundary_of_ratio_bound
        (q := 5) (by omega; done) hP hK
      rw [hF]
      have hlarge : 32 < (wordSupport α).card := Nat.lt_of_not_ge hmin
      have hfinal : ((wordSupport α).card - 32) * 2 < (wordSupport α).card := by
        omega; done
      exact hfinal

/-- At `(8, 11)` over a three-element field, every source with fewer than 48
support words is closed. -/
theorem exists_smul_of_eight_eleven_of_fintypeCard_three_of_support_lt_fortyEight
    [Fintype F] (hF : Fintype.card F = 3)
    {α β : Equiv.Perm (Fin 11) → F} (hP : PartitionProp α β 8)
    (hcard : (wordSupport α).card < 48) : ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin 11), Detected α H ∧ H.card ≤ 4
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_odd_boundary_of_card_le_four
      (q := 5) hP hHdet hHcard
  · have hK : LowMarginKernel α 5 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 4 := by omega; done
      exact hsmall ⟨U, hdet, hUle⟩
    by_cases hmin : (wordSupport α).card ≤ 32
    · exact Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_oddBoundary_of_support_card_le_thirtyTwo
        (q := 5) (by omega; done) hP hmin
    · apply exists_smul_of_oddBoundary_of_ratio_bound
        (q := 5) (by omega; done) hP hK
      rw [hF]
      have hlarge : 32 < (wordSupport α).card := Nat.lt_of_not_ge hmin
      have hfinal : ((wordSupport α).card - 32) * 3 < (wordSupport α).card := by
        omega; done
      exact hfinal

/-- At `(8, 11)` over a four-element field, every source with fewer than 43
support words is closed. -/
theorem exists_smul_of_eight_eleven_of_fintypeCard_four_of_support_lt_fortyThree
    [Fintype F] (hF : Fintype.card F = 4)
    {α β : Equiv.Perm (Fin 11) → F} (hP : PartitionProp α β 8)
    (hcard : (wordSupport α).card < 43) : ∃ lam : F, β = lam • α := by
  by_cases hsmall : ∃ H : Finset (Fin 11), Detected α H ∧ H.card ≤ 4
  · obtain ⟨H, hHdet, hHcard⟩ := hsmall
    exact exists_smul_of_detected_odd_boundary_of_card_le_four
      (q := 5) hP hHdet hHcard
  · have hK : LowMarginKernel α 5 := by
      intro U hU σ
      by_contra hne
      have hdet : Detected α U := ⟨σ, hne⟩
      have hUle : U.card ≤ 4 := by omega; done
      exact hsmall ⟨U, hdet, hUle⟩
    by_cases hmin : (wordSupport α).card ≤ 32
    · exact Zpd.PaperM2.MinimalSupportAudit.exists_smul_of_oddBoundary_of_support_card_le_thirtyTwo
        (q := 5) (by omega; done) hP hmin
    · apply exists_smul_of_oddBoundary_of_ratio_bound
        (q := 5) (by omega; done) hP hK
      rw [hF]
      have hlarge : 32 < (wordSupport α).card := Nat.lt_of_not_ge hmin
      have hfinal : ((wordSupport α).card - 32) * 4 < (wordSupport α).card := by
        omega; done
      exact hfinal

/-- Matrix zero-locus form of the two-element `(8, 11)` sparse closure.  The
conclusion has the corrected source direction `g = lam • f`. -/
theorem exists_smul_of_zeroLocus_eight_eleven_of_fintypeCard_two_of_support_lt_sixtyFour
    [Fintype F] (hF : Fintype.card F = 2)
    (f g : Zpd.PaperM2.Pm F 11)
    (hZ : Zpd.PaperM2.ZPm F 11 8 f ⊆ Zpd.PaperM2.ZPm F 11 8 g)
    (hcard : (wordSupport f).card < 64) : ∃ lam : F, g = lam • f := by
  have hP : PartitionProp f g 8 :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_eight_eleven_of_fintypeCard_two_of_support_lt_sixtyFour
    hF hP hcard

/-- Matrix zero-locus form of the three-element `(8, 11)` sparse closure. -/
theorem exists_smul_of_zeroLocus_eight_eleven_of_fintypeCard_three_of_support_lt_fortyEight
    [Fintype F] (hF : Fintype.card F = 3)
    (f g : Zpd.PaperM2.Pm F 11)
    (hZ : Zpd.PaperM2.ZPm F 11 8 f ⊆ Zpd.PaperM2.ZPm F 11 8 g)
    (hcard : (wordSupport f).card < 48) : ∃ lam : F, g = lam • f := by
  have hP : PartitionProp f g 8 :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_eight_eleven_of_fintypeCard_three_of_support_lt_fortyEight
    hF hP hcard

/-- Matrix zero-locus form of the four-element `(8, 11)` sparse closure. -/
theorem exists_smul_of_zeroLocus_eight_eleven_of_fintypeCard_four_of_support_lt_fortyThree
    [Fintype F] (hF : Fintype.card F = 4)
    (f g : Zpd.PaperM2.Pm F 11)
    (hZ : Zpd.PaperM2.ZPm F 11 8 f ⊆ Zpd.PaperM2.ZPm F 11 8 g)
    (hcard : (wordSupport f).card < 43) : ∃ lam : F, g = lam • f := by
  have hP : PartitionProp f g 8 :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_eight_eleven_of_fintypeCard_four_of_support_lt_fortyThree
    hF hP hcard

end Zpd.PaperM2.GlobalRatioAssembly
