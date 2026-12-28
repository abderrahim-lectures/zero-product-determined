import Research.Zpd.PaperNullstellensatzM2SupportFiberAudit
import Research.Zpd.PaperNullstellensatzM2SupportEquality

/-!
# Sharp ratio-fiber block equations at seventeen source words

A non-proportional depth-four pair with seventeen source-support words has at
most one word in each pointwise ratio fiber.  Removing an occurring ratio
therefore leaves a sixteen-word low-margin vector.  The sharp form of finite
support isolation gives a detected four-set and a relatively isolated support
word.  We retain the resulting exact two-word equations for the source and
target block sums; these equations are lost if one keeps only detection.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.RatioFiberCoherence

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.SupportFiberAudit

universe u

variable {F : Type u} [Field F]

/-- A relatively isolated word computes the full block sum, since every other
word in the block carrying a nonzero coefficient would contradict isolation. -/
lemma partSum_eq_apply_of_isolatesIn_wordSupport {m : ℕ}
    {γ : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {τ : Equiv.Perm (Fin m)}
    (hisol : IsolatesIn (wordSupport γ) U τ) :
    partSum γ U τ = γ τ := by
  unfold partSum
  by_cases hτ : γ τ = 0
  · rw [hτ]
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hsame : SameBlock U τ ρ := (Finset.mem_filter.mp hρ).2
    by_cases hγρ : γ ρ = 0
    · exact hγρ
    · have hρτ : ρ = τ := hisol ρ (mem_wordSupport.mpr hγρ) hsame
      rw [hρτ]
      exact hτ
  · apply Finset.sum_eq_single τ
    · intro ρ hρ hρτ
      have hsame : SameBlock U τ ρ := (Finset.mem_filter.mp hρ).2
      by_cases hγρ : γ ρ = 0
      · exact hγρ
      · have hEq : ρ = τ := hisol ρ (mem_wordSupport.mpr hγρ) hsame
        exact (hρτ hEq).elim
    · intro hnot
      have hmem : τ ∈ Finset.univ.filter (fun ρ => SameBlock U τ ρ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ τ, sameBlock_refl U τ⟩
      exact (hnot hmem).elim

/-- Sharp endpoint isolation for a minimum-support depth-four vector.  The
detected four-set is minimal and its block sum is the nonzero coefficient at
the relatively isolated word. -/
theorem exists_sharp_minimalDetected_of_support_card_eq_sixteen {m : ℕ}
    {γ : Equiv.Perm (Fin m) → F} (hK : LowMarginKernel γ 4)
    (hcard : (wordSupport γ).card = 16) :
    ∃ (U : Finset (Fin m)) (τ : Equiv.Perm (Fin m)),
      U.card = 4 ∧ τ ∈ wordSupport γ ∧
      IsolatesIn (wordSupport γ) U τ ∧
      partSum γ U τ = γ τ ∧ MinimalDetected γ U := by
  have hpos : 0 < (wordSupport γ).card := by
    rw [hcard]
    exact Nat.zero_lt_succ 15
  have hnonempty : (wordSupport γ).Nonempty := Finset.card_pos.mp hpos
  have hpow : (2 : ℕ) ^ 4 = 16 := rfl
  have hle : (wordSupport γ).card ≤ 2 ^ 4 := by
    rw [hpow, hcard]
  obtain ⟨U, τ, hUle, hτmem, hisol⟩ :=
    Zpd.PaperM2.SupportEquality.exists_isolatesIn_of_card_le_two_pow
      4 (wordSupport γ) hnonempty hle
  have hpart : partSum γ U τ = γ τ :=
    partSum_eq_apply_of_isolatesIn_wordSupport hisol
  have hτne : γ τ ≠ 0 := mem_wordSupport.mp hτmem
  have hUge : 4 ≤ U.card := by
    by_contra hnot
    have hUcard : U.card < 4 := Nat.lt_of_not_ge hnot
    have hzero := hK U hUcard τ
    rw [hpart] at hzero
    exact hτne hzero
  have hUcard : U.card = 4 := Nat.le_antisymm hUle hUge
  have hUdet : Detected γ U := by
    refine ⟨τ, ?_⟩
    rw [hpart]
    exact hτne
  have hUmin : MinimalDetected γ U := by
    refine ⟨hUdet, ?_⟩
    intro V hVU hVdet
    obtain ⟨ρ, hρ⟩ := hVdet
    have hVlt : V.card < U.card := Finset.card_lt_card hVU
    have hVcard : V.card < 4 := by
      rw [← hUcard]
      exact hVlt
    exact hρ (hK V hVcard ρ)
  exact ⟨U, τ, hUcard, hτmem, hisol, hpart, hUmin⟩

/-- If the residual support contains every source word except `σ`, relative
isolation at `τ` leaves only `τ` and possibly `σ` in a source-support block.
The formula applies to any vector `δ` supported inside the source. -/
lemma partSum_eq_add_ite_of_isolatesIn_of_support_sdiff {m : ℕ}
    {α γ δ : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {τ σ : Equiv.Perm (Fin m)}
    (hσmem : σ ∈ wordSupport α) (hτmem : τ ∈ wordSupport α)
    (hτσ : τ ≠ σ)
    (hsupport : ∀ ρ, ρ ∈ wordSupport α → ρ ≠ σ → ρ ∈ wordSupport γ)
    (hisol : IsolatesIn (wordSupport γ) U τ)
    (hδzero : ∀ ρ, α ρ = 0 → δ ρ = 0) :
    partSum δ U τ = δ τ + (if SameBlock U τ σ then δ σ else 0) := by
  have hsumSource : partSum δ U τ =
      ∑ ρ ∈ (wordSupport α).filter (fun ρ => SameBlock U τ ρ), δ ρ := by
    unfold partSum
    symm
    apply Finset.sum_subset
    · intro ρ hρ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ ρ, (Finset.mem_filter.mp hρ).2⟩
    · intro ρ hρ hnot
      have hαzero : α ρ = 0 := by
        by_contra hne
        apply hnot
        exact Finset.mem_filter.mpr
          ⟨mem_wordSupport.mpr hne, (Finset.mem_filter.mp hρ).2⟩
      exact hδzero ρ hαzero
  have hτγ : τ ∈ wordSupport γ := hsupport τ hτmem hτσ
  by_cases hστ : SameBlock U τ σ
  · have hset : (wordSupport α).filter (fun ρ => SameBlock U τ ρ) = {τ, σ} := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hρ
        by_cases hρσ : ρ = σ
        · exact Or.inr hρσ
        · have hργ : ρ ∈ wordSupport γ := hsupport ρ hρ.1 hρσ
          exact Or.inl (hisol ρ hργ hρ.2)
      · intro hρ
        rcases hρ with hρτ | hρσ
        · subst ρ
          exact ⟨hτmem, sameBlock_refl U τ⟩
        · subst ρ
          exact ⟨hσmem, hστ⟩
    rw [hsumSource, hset, Finset.sum_pair hτσ, ite_eq_left hστ]
  · have hset : (wordSupport α).filter (fun ρ => SameBlock U τ ρ) = {τ} := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hρ
        by_cases hρσ : ρ = σ
        · subst ρ
          exact (hστ hρ.2).elim
        · have hργ : ρ ∈ wordSupport γ := hsupport ρ hρ.1 hρσ
          exact hisol ρ hργ hρ.2
      · intro hρ
        subst ρ
        exact ⟨hτmem, sameBlock_refl U τ⟩
    rw [hsumSource, hset, Finset.sum_singleton, ite_eq_right hστ, add_zero]

/-- **Exact ratio-fiber coherence at seventeen words.**  Choose a source word
`σ`, put `r = βσ / ασ`, and subtract `r • α`.  Some four-set `U` is minimal for
both the source and the residual, with a relatively isolated detecting word
`τ`.  The source and target block sums at `τ` are exactly the two-word sums
over `τ,σ`; the second term is present precisely when the two words share the
`U`-block.  The original local scalar `s` on `U` differs from `r`, and the
residual has scalar `s-r`. -/
theorem exists_twoWord_ratio_block_of_support_card_eq_seventeen
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hnot : ¬ ∃ lam : F, β = lam • α)
    (hcard : (wordSupport α).card = 17)
    {σ : Equiv.Perm (Fin 10)} (hσmem : σ ∈ wordSupport α) :
    ∃ (U : Finset (Fin 10)) (τ : Equiv.Perm (Fin 10)) (r s : F),
      r = β σ / α σ ∧ U.card = 4 ∧
      MinimalDetected α U ∧ MinimalDetected (residual α β r) U ∧
      IsolatesIn (wordSupport (residual α β r)) U τ ∧
      partSum (residual α β r) U τ = residual α β r τ ∧
      residual α β r τ ≠ 0 ∧ τ ∈ wordSupport α ∧ τ ≠ σ ∧
      partSum α U τ = α τ + (if SameBlock U τ σ then α σ else 0) ∧
      partSum β U τ = β τ + (if SameBlock U τ σ then β σ else 0) ∧
      (∀ ρ, partSum β U ρ = s * partSum α U ρ) ∧ s ≠ r ∧
      (∀ ρ, partSum (residual α β r) U ρ = (s - r) * partSum α U ρ) := by
  let r : F := β σ / α σ
  have hασ : α σ ≠ 0 := mem_wordSupport.mp hσmem
  have hβσ : β σ = r * α σ := by
    dsimp only [r]
    exact (div_mul_cancel₀ (β σ) hασ).symm
  have hσfiber : σ ∈ sourceRatioFiber α β r :=
    Finset.mem_filter.mpr ⟨hσmem, hβσ⟩
  have hfiberLe : (sourceRatioFiber α β r).card ≤ 1 :=
    card_sourceRatioFiber_le_one_of_support_card_le_seventeen
      hP hK hnot hcard.le r
  have hfiberPos : 0 < (sourceRatioFiber α β r).card :=
    Finset.card_pos.mpr ⟨σ, hσfiber⟩
  have hfiberCard : (sourceRatioFiber α β r).card = 1 :=
    Nat.le_antisymm hfiberLe hfiberPos
  have hfiber : sourceRatioFiber α β r = {σ} := by
    obtain ⟨ρ, hρ⟩ := Finset.card_eq_one.mp hfiberCard
    have hρmem : ρ ∈ sourceRatioFiber α β r := by
      rw [hρ]
      exact Finset.mem_singleton_self ρ
    have hρσ : ρ = σ :=
      Finset.card_le_one.mp hfiberLe ρ hρmem σ hσfiber
    rw [hρσ] at hρ
    exact hρ
  have hcount := card_sourceRatioFiber_add_card_residual
    (m := 10) (d := 7) (by exact of_decide_eq_true rfl)
    (by exact of_decide_eq_true rfl) hP r
  have hγcard : (wordSupport (residual α β r)).card = 16 := by
    apply Nat.add_left_cancel (n := 1)
    calc
      1 + (wordSupport (residual α β r)).card =
          (sourceRatioFiber α β r).card +
            (wordSupport (residual α β r)).card := by rw [hfiberCard]
      _ = (wordSupport α).card := hcount
      _ = 17 := hcard
      _ = 1 + 16 := rfl
  have hKγ : LowMarginKernel (residual α β r) 4 :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      (by exact of_decide_eq_true rfl) hP hK r
  obtain ⟨U, τ, hUcard, hτγ, hisol, hpart, hUminγ⟩ :=
    exists_sharp_minimalDetected_of_support_card_eq_sixteen hKγ hγcard
  have hγsupport : wordSupport (residual α β r) =
      wordSupport α \ sourceRatioFiber α β r :=
    wordSupport_residual_eq_sdiff_sourceRatioFiber
      (by exact of_decide_eq_true rfl)
      (by exact of_decide_eq_true rfl) hP r
  have hτmem : τ ∈ wordSupport α := by
    rw [hγsupport] at hτγ
    exact (Finset.mem_sdiff.mp hτγ).1
  have hγτ : residual α β r τ ≠ 0 := mem_wordSupport.mp hτγ
  have hγσ : residual α β r σ = 0 := by
    change β σ - r * α σ = 0
    exact sub_eq_zero.mpr hβσ
  have hτσ : τ ≠ σ := by
    intro hEq
    subst τ
    exact hγτ hγσ
  have hsupport : ∀ ρ, ρ ∈ wordSupport α → ρ ≠ σ →
      ρ ∈ wordSupport (residual α β r) := by
    intro ρ hρ hρσ
    rw [hγsupport, hfiber]
    exact Finset.mem_sdiff.mpr
      ⟨hρ, by simpa only [Finset.mem_singleton] using hρσ⟩
  have hzeroα : ∀ ρ, α ρ = 0 → α ρ = 0 := fun _ h => h
  have hzeroβ : ∀ ρ, α ρ = 0 → β ρ = 0 := by
    intro ρ hρ
    exact Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      (by exact of_decide_eq_true rfl)
      (by exact of_decide_eq_true rfl) hP hρ
  have hαpair := partSum_eq_add_ite_of_isolatesIn_of_support_sdiff
    hσmem hτmem hτσ hsupport hisol hzeroα
  have hβpair := partSum_eq_add_ite_of_isolatesIn_of_support_sdiff
    hσmem hτmem hτσ hsupport hisol hzeroβ
  have hPres : PartitionProp α (residual α β r) 7 :=
    partitionProp_residual hP r
  obtain ⟨lam, hUminα, hγscalar, hlam⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hPres hK hUminγ hUcard
  have hβscalar : ∀ ρ, partSum β U ρ = (r + lam) * partSum α U ρ := by
    intro ρ
    have hEq := hγscalar ρ
    rw [partSum_residual] at hEq
    linear_combination hEq
  have hsne : r + lam ≠ r := by
    intro hEq
    have hzero : lam = 0 := by
      linear_combination hEq
    exact hlam hzero
  have hγscalar' : ∀ ρ, partSum (residual α β r) U ρ =
      ((r + lam) - r) * partSum α U ρ := by
    intro ρ
    rw [partSum_residual, hβscalar]
    ring
  exact ⟨U, τ, r, r + lam, rfl, hUcard, hUminα, hUminγ, hisol,
    hpart, hγτ, hτmem, hτσ, hαpair, hβpair, hβscalar, hsne, hγscalar'⟩


/-- Sharp endpoint isolation below the depth-five support threshold.  Only
`LowMarginKernel γ 4` is assumed: relative isolation by fewer than five labels
is upgraded to exactly four labels by nonvanishing of the endpoint coefficient. -/
theorem exists_sharp_minimalDetected_of_support_card_lt_thirtyTwo {m : ℕ}
    {γ : Equiv.Perm (Fin m) → F} (hγ : γ ≠ 0) (hK : LowMarginKernel γ 4)
    (hcard : (wordSupport γ).card < 32) :
    ∃ (U : Finset (Fin m)) (τ : Equiv.Perm (Fin m)),
      U.card = 4 ∧ τ ∈ wordSupport γ ∧
      IsolatesIn (wordSupport γ) U τ ∧
      partSum γ U τ = γ τ ∧ MinimalDetected γ U := by
  have hnonempty : (wordSupport γ).Nonempty := wordSupport_nonempty_of_ne_zero hγ
  have hpow : (2 : ℕ) ^ 5 = 32 := rfl
  have hcard' : (wordSupport γ).card < 2 ^ 5 := by
    rw [hpow]
    exact hcard
  obtain ⟨U, τ, hUle, hτmem, hisol⟩ :=
    Zpd.PaperM2.PartitionKernel.exists_isolatesIn_of_card_lt_two_pow
      5 (wordSupport γ) hnonempty hcard'
  have hpart : partSum γ U τ = γ τ :=
    partSum_eq_apply_of_isolatesIn_wordSupport hisol
  have hτne : γ τ ≠ 0 := mem_wordSupport.mp hτmem
  have hUge : 4 ≤ U.card := by
    by_contra hnot
    have hUcard : U.card < 4 := Nat.lt_of_not_ge hnot
    have hzero := hK U hUcard τ
    rw [hpart] at hzero
    exact hτne hzero
  have hUle4 : U.card ≤ 4 := Nat.le_of_lt_succ hUle
  have hUcard : U.card = 4 := Nat.le_antisymm hUle4 hUge
  have hUdet : Detected γ U := by
    refine ⟨τ, ?_⟩
    rw [hpart]
    exact hτne
  have hUmin : MinimalDetected γ U := by
    refine ⟨hUdet, ?_⟩
    intro V hVU hVdet
    obtain ⟨ρ, hρ⟩ := hVdet
    have hVlt : V.card < U.card := Finset.card_lt_card hVU
    have hVcard : V.card < 4 := by
      rw [← hUcard]
      exact hVlt
    exact hρ (hK V hVcard ρ)
  exact ⟨U, τ, hUcard, hτmem, hisol, hpart, hUmin⟩

/-- A relative endpoint for `γ` whose support is the source support with `E`
removed gives an exact block-sum formula.  The only possible additional
source-support contributors lie in the removed set `E`. -/
lemma partSum_eq_add_sum_filter_of_isolatesIn_of_support_sdiff {m : ℕ}
    {α γ δ : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)}
    {τ : Equiv.Perm (Fin m)} {E : Finset (Equiv.Perm (Fin m))}
    (hγsupport : wordSupport γ = wordSupport α \ E)
    (hEsub : E ⊆ wordSupport α) (hτγ : τ ∈ wordSupport γ)
    (hisol : IsolatesIn (wordSupport γ) U τ)
    (hδzero : ∀ ρ, α ρ = 0 → δ ρ = 0) :
    partSum δ U τ = δ τ +
      ∑ ρ ∈ E.filter (fun ρ => SameBlock U τ ρ), δ ρ := by
  have hτmem : τ ∈ wordSupport α := by
    rw [hγsupport] at hτγ
    exact (Finset.mem_sdiff.mp hτγ).1
  have hτnotE : τ ∉ E := by
    have hτcopy := hτγ
    rw [hγsupport] at hτcopy
    exact (Finset.mem_sdiff.mp hτcopy).2
  have hsumSource : partSum δ U τ =
      ∑ ρ ∈ (wordSupport α).filter (fun ρ => SameBlock U τ ρ), δ ρ := by
    unfold partSum
    symm
    apply Finset.sum_subset
    · intro ρ hρ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ ρ, (Finset.mem_filter.mp hρ).2⟩
    · intro ρ hρ hnot
      have hαzero : α ρ = 0 := by
        by_contra hne
        apply hnot
        exact Finset.mem_filter.mpr
          ⟨mem_wordSupport.mpr hne, (Finset.mem_filter.mp hρ).2⟩
      exact hδzero ρ hαzero
  have hset : (wordSupport α).filter (fun ρ => SameBlock U τ ρ) =
      insert τ (E.filter (fun ρ => SameBlock U τ ρ)) := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro hρ
      by_cases hρE : ρ ∈ E
      · exact Or.inr ⟨hρE, hρ.2⟩
      · have hργ : ρ ∈ wordSupport γ := by
          rw [hγsupport]
          exact Finset.mem_sdiff.mpr ⟨hρ.1, hρE⟩
        have hρτ : ρ = τ := hisol ρ hργ hρ.2
        exact Or.inl hρτ
    · intro hρ
      rcases hρ with hρτ | hρE
      · subst ρ
        exact ⟨hτmem, sameBlock_refl U τ⟩
      · exact ⟨hEsub hρE.1, hρE.2⟩
  have hτnotFilter : τ ∉ E.filter (fun ρ => SameBlock U τ ρ) := by
    intro hmem
    exact hτnotE (Finset.mem_filter.mp hmem).1
  rw [hsumSource, hset, Finset.sum_insert hτnotFilter]

/-- **Ratio-fiber sum coherence below support thirty-two.**  If a nonzero
residual `γ = β-rα` has fewer than thirty-two support words, a four-set `U`
is minimal for both source and residual.  At its relatively isolated detecting
word `τ`, the source and target block sums differ from the endpoint
coefficients only by contributions from the removed ratio fiber. -/
theorem exists_ratioFiber_sum_block_of_residual_support_card_lt_thirtyTwo
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) (r : F)
    (hcard : (wordSupport (residual α β r)).card < 32) :
    ∃ (U : Finset (Fin 10)) (τ : Equiv.Perm (Fin 10)) (s : F),
      U.card = 4 ∧ MinimalDetected α U ∧
      MinimalDetected (residual α β r) U ∧
      IsolatesIn (wordSupport (residual α β r)) U τ ∧
      partSum (residual α β r) U τ = residual α β r τ ∧
      residual α β r τ ≠ 0 ∧ τ ∈ wordSupport α ∧
      τ ∉ sourceRatioFiber α β r ∧
      partSum α U τ = α τ +
        ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ ∧
      partSum β U τ = β τ +
        ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), β ρ ∧
      (∀ ρ, partSum β U ρ = s * partSum α U ρ) ∧ s ≠ r ∧
      (∀ ρ, partSum (residual α β r) U ρ = (s - r) * partSum α U ρ) ∧
      partSum β U τ = β τ + r *
        (∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) ∧
      s * (α τ +
        ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) =
        β τ + r *
          (∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) ∧
      residual α β r τ = (s - r) * (α τ +
        ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) := by
  have hγ : residual α β r ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨r, ?_⟩
    funext ρ
    have hEq := congrFun hzero ρ
    change β ρ - r * α ρ = 0 at hEq
    change β ρ = r • α ρ
    exact sub_eq_zero.mp hEq
  have hKγ : LowMarginKernel (residual α β r) 4 :=
    Zpd.PaperM2.DepthFourResidualDescent.lowMarginKernel_residual_of_partitionProp
      (by exact of_decide_eq_true rfl) hP hK r
  obtain ⟨U, τ, hUcard, hτγ, hisol, hpart, hUminγ⟩ :=
    exists_sharp_minimalDetected_of_support_card_lt_thirtyTwo hγ hKγ hcard
  have hγsupport : wordSupport (residual α β r) =
      wordSupport α \ sourceRatioFiber α β r :=
    wordSupport_residual_eq_sdiff_sourceRatioFiber
      (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) hP r
  have hγτ : residual α β r τ ≠ 0 := mem_wordSupport.mp hτγ
  have hτmem : τ ∈ wordSupport α := by
    have hτcopy := hτγ
    rw [hγsupport] at hτcopy
    exact (Finset.mem_sdiff.mp hτcopy).1
  have hτnotfiber : τ ∉ sourceRatioFiber α β r := by
    intro hfiber
    have hEq : β τ = r * α τ := (Finset.mem_filter.mp hfiber).2
    apply hγτ
    change β τ - r * α τ = 0
    exact sub_eq_zero.mpr hEq
  have hEsub : sourceRatioFiber α β r ⊆ wordSupport α :=
    Finset.filter_subset _ _
  have hzeroα : ∀ ρ, α ρ = 0 → α ρ = 0 := fun _ h => h
  have hzeroβ : ∀ ρ, α ρ = 0 → β ρ = 0 := by
    intro ρ hρ
    exact Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
      (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) hP hρ
  have hαsum := partSum_eq_add_sum_filter_of_isolatesIn_of_support_sdiff
    hγsupport hEsub hτγ hisol hzeroα
  have hβsum := partSum_eq_add_sum_filter_of_isolatesIn_of_support_sdiff
    hγsupport hEsub hτγ hisol hzeroβ
  have hPres : PartitionProp α (residual α β r) 7 :=
    partitionProp_residual hP r
  obtain ⟨lam, hUminα, hγscalar, hlam⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hPres hK hUminγ hUcard
  have hβscalar : ∀ ρ, partSum β U ρ = (r + lam) * partSum α U ρ := by
    intro ρ
    have hEq := hγscalar ρ
    rw [partSum_residual] at hEq
    linear_combination hEq
  have hsne : r + lam ≠ r := by
    intro hEq
    have hzero : lam = 0 := by
      linear_combination hEq
    exact hlam hzero
  have hγscalar' : ∀ ρ, partSum (residual α β r) U ρ =
      ((r + lam) - r) * partSum α U ρ := by
    intro ρ
    rw [partSum_residual, hβscalar]
    ring
  have hβsumR : partSum β U τ = β τ + r *
      (∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) := by
    have hsumEq :
        (∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), β ρ) =
          ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), r * α ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hρfiber : ρ ∈ sourceRatioFiber α β r := (Finset.mem_filter.mp hρ).1
      exact (Finset.mem_filter.mp hρfiber).2
    rw [hβsum, hsumEq, Finset.mul_sum]
  have hscalarEndpoint : (r + lam) * (α τ +
      ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) =
      β τ + r *
        (∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) := by
    have hEq := hβscalar τ
    rw [hαsum, hβsumR] at hEq
    exact hEq.symm
  have hγendpoint : residual α β r τ = ((r + lam) - r) * (α τ +
      ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) := by
    calc
      residual α β r τ = partSum (residual α β r) U τ := hpart.symm
      _ = ((r + lam) - r) * partSum α U τ := hγscalar' τ
      _ = ((r + lam) - r) * (α τ +
          ∑ ρ ∈ (sourceRatioFiber α β r).filter (fun ρ => SameBlock U τ ρ), α ρ) := by
        rw [hαsum]
  exact ⟨U, τ, r + lam, hUcard, hUminα, hUminγ, hisol, hpart,
    hγτ, hτmem, hτnotfiber, hαsum, hβsum, hβscalar, hsne, hγscalar',
    hβsumR, hscalarEndpoint, hγendpoint⟩

end Zpd.PaperM2.RatioFiberCoherence
