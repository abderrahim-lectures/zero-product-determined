import Research.Zpd.PaperNullstellensatzM2TotalSumReduction
import Research.Zpd.PaperNullstellensatzM2CubeFiltration

/-!
# Isolating block codes imply the partition lemma

For a fixed word `σ`, consider all allowed staircase partitions that isolate
`σ`.  Their blocks give a linear code: a vector belongs to its kernel exactly
when its sum over every such block is zero.  If this kernel is trivial for
every `σ`, then `PartitionLemma` follows immediately by applying the condition
to the rows of the coordinate minors `α σ * β τ - α τ * β σ`.

This isolates a single partition-lattice span problem.  It does not assert the
row-vanishing property itself; proving it in the source range is the remaining
input to this reduction.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.IsolatingSpan

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeFiltration

variable {F : Type*} [Field F] {m d : ℕ}

/-- A vector lies in the `σ`-isolating block code when its sum vanishes on
all blocks of every allowed partition that isolates `σ`. -/
def IsolatingBlockKernel (d : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Equiv.Perm (Fin m) → F) : Prop :=
  ∀ U : Finset (Fin m), U.card < d → Isolates U σ →
    ∀ τ : Equiv.Perm (Fin m), partSum x U τ = 0

/-- The source-range span/vanishing property: every fixed-word isolating
block code has trivial kernel. -/
def IsolatingRowVanishing (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (x : Equiv.Perm (Fin m) → F),
    IsolatingBlockKernel d σ x → x = 0

/-- A source-range singleton cover gives an allowed isolating partition for
each prescribed word. -/
lemma exists_isolating_card_lt_of_source (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) (σ : Equiv.Perm (Fin m)) :
    ∃ U : Finset (Fin m), U.card < d ∧ Isolates U σ := by
  -- Use the canonical cover at size `min (d-1) m`.
  obtain ⟨U, hcard, hisol⟩ := singletonCover_source hd hm hsource σ
  have hu : min (d - 1) m < d := by
    exact lt_of_le_of_lt (min_le_left (d - 1) m)
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  exact ⟨U, hcard ▸ hu, hisol⟩

/-- If the left vector is zero, a singleton cover and `PartitionProp` force
the right vector to vanish too. -/
lemma right_eq_zero_of_left_eq_zero {α β : Equiv.Perm (Fin m) → F}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) (hα : α = 0) : β = 0 := by
  -- Isolate each coordinate and use its local proportionality equation.
  subst α
  funext σ
  obtain ⟨U, hU, hisol⟩ := exists_isolating_card_lt_of_source hd hm hsource σ
  obtain ⟨lam, hlam⟩ := hP U hU
  have h := hlam σ
  have hβsingle : partSum β U σ = β σ := partSum_of_singleton β hisol
  have hzerosingle : partSum (0 : Equiv.Perm (Fin m) → F) U σ = 0 := by
    rw [partSum_of_singleton (0 : Equiv.Perm (Fin m) → F) hisol]
    rfl
  rw [hβsingle, hzerosingle, mul_zero] at h
  exact h

/-- The sum of one coordinate-minor row over a staircase block is zero
whenever the partition isolates the row's fixed word. -/
lemma partSum_coordinateMinor_eq_zero {α β : Equiv.Perm (Fin m) → F}
    {U : Finset (Fin m)} (hU : U.card < d) (hP : PartitionProp α β d)
    {σ : Equiv.Perm (Fin m)} (hisol : Isolates U σ)
    (τ : Equiv.Perm (Fin m)) :
    partSum (fun ρ => α σ * β ρ - α ρ * β σ) U τ = 0 := by
  -- Factor the two constants out of the finite block sum.
  have hsum : partSum (fun ρ => α σ * β ρ - α ρ * β σ) U τ =
      α σ * partSum β U τ - partSum α U τ * β σ := by
    unfold partSum
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  -- Proportionality at the isolated coordinate identifies its local scalar.
  obtain ⟨lam, hlam⟩ := hP U hU
  have hσ := hlam σ
  have hαsingle : partSum α U σ = α σ := partSum_of_singleton α hisol
  have hβsingle : partSum β U σ = β σ := partSum_of_singleton β hisol
  rw [hαsingle, hβsingle] at hσ
  -- Substitute both the block and the isolated-coordinate equations.
  rw [hsum, hlam τ, hσ]
  ring

/-- **Partition lemma from isolating block codes.**  If every fixed-word
isolating block code has trivial kernel, then every `PartitionProp` pair in
the source range is globally proportional. -/
theorem partitionLemma_of_isolatingRowVanishing
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hvanish : IsolatingRowVanishing F d m) : PartitionLemma F d m := by
  intro α β hP
  -- The zero-left case is handled directly by any source singleton cover.
  by_cases hα : α = 0
  · have hβ : β = 0 := right_eq_zero_of_left_eq_zero hd hm hsource hP hα
    refine ⟨0, ?_⟩
    rw [hβ, zero_smul]
  -- Otherwise choose a nonzero left coordinate to normalize the global scalar.
  have hnonzero : ∃ σ : Equiv.Perm (Fin m), α σ ≠ 0 := by
    by_contra hn
    apply hα
    funext σ
    by_contra hσ
    exact hn ⟨σ, hσ⟩
  obtain ⟨σ₀, hσ₀⟩ := hnonzero
  refine ⟨(α σ₀)⁻¹ * β σ₀, ?_⟩
  funext τ
  -- Vanishing of the isolating block code kills this coordinate-minor row.
  have hrow : IsolatingBlockKernel d σ₀
      (fun ρ => α σ₀ * β ρ - α ρ * β σ₀) := by
    intro U hU hisol τ'
    exact partSum_coordinateMinor_eq_zero hU hP hisol τ'
  have hzero := congrFun (hvanish σ₀ (fun ρ => α σ₀ * β ρ - α ρ * β σ₀) hrow) τ
  have hprod : α σ₀ * β τ = α τ * β σ₀ := sub_eq_zero.mp hzero
  -- Divide by the chosen nonzero coordinate; no characteristic assumption is used.
  change β τ = ((α σ₀)⁻¹ * β σ₀) * α τ
  calc
    β τ = (α σ₀)⁻¹ * (α σ₀ * β τ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hσ₀, one_mul]
    _ = (α σ₀)⁻¹ * (α τ * β σ₀) := by rw [hprod]
    _ = ((α σ₀)⁻¹ * β σ₀) * α τ := by ring


/-- A two-word cover: every reference word `σ` and target word `τ` admit an
allowed partition isolating `σ` for which `τ` is gap-increasing. -/
def GapIsolatingCover (d m : ℕ) : Prop :=
  ∀ (σ τ : Equiv.Perm (Fin m)), ∃ U : Finset (Fin m),
    U.card < d ∧ Isolates U σ ∧ GapIncreasing τ U

/-- A gap-increasing two-word cover gives trivial isolating block kernels.
The proof chooses a minimum-weight support word and uses the block-maximality
of its gap-increasing representative. -/
theorem isolatingRowVanishing_of_gapIsolatingCover
    (hcover : GapIsolatingCover d m) : IsolatingRowVanishing F d m := by
  intro σ x hx
  -- Suppose the coefficient vector has a support word.
  by_contra hx0
  have hnonzero : ∃ τ : Equiv.Perm (Fin m), x τ ≠ 0 := by
    by_contra hn
    apply hx0
    funext τ
    by_contra hτ
    exact hn ⟨τ, hτ⟩
  obtain ⟨τ₀, hτ₀⟩ := hnonzero
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (fun τ => x τ ≠ 0)
  have hSnonempty : S.Nonempty := by
    exact ⟨τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ τ₀, hτ₀⟩⟩
  -- Choose the support word with minimal `wgt`.
  obtain ⟨τ, hτS, hmin⟩ := Finset.exists_min_image S wgt hSnonempty
  obtain ⟨U, hU, hisol, hgap⟩ := hcover σ τ
  have hzero := hx U hU hisol τ
  have hxτ : x τ ≠ 0 := (Finset.mem_filter.mp hτS).2
  -- Every other word in this block has strictly smaller weight, hence is outside S.
  have hpart : partSum x U τ = x τ := by
    unfold partSum
    apply Finset.sum_eq_single τ
    · intro ρ hρ hρne
      have hsame : SameBlock U τ ρ := (Finset.mem_filter.mp hρ).2
      have hleinfo := sameBlock_wgt_le_of_gapIncreasing hgap hsame
      have hlt : wgt ρ < wgt τ := by
        have hle : wgt ρ ≤ wgt τ := hleinfo.1
        have hne : wgt ρ ≠ wgt τ := by
          intro heq
          exact hρne (hleinfo.2 heq)
        exact lt_of_le_of_ne hle hne
      by_contra hxρ
      have hρS : ρ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hxρ⟩
      have hminρ := hmin ρ hρS
      exact (Nat.not_le_of_gt hlt) hminρ
    · intro hnotmem
      exfalso
      apply hnotmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ τ, sameBlock_refl U τ⟩
  -- The zero block sum therefore contradicts membership in the support.
  exact hxτ (hpart ▸ hzero)

/-- **Partition lemma from a two-word gap cover.**  This is the concrete
combinatorial input isolated by the position-weight block-maximum argument. -/
theorem partitionLemma_of_gapIsolatingCover
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hcover : GapIsolatingCover d m) : PartitionLemma F d m := by
  exact partitionLemma_of_isolatingRowVanishing hd hm hsource
    (isolatingRowVanishing_of_gapIsolatingCover hcover)

/-- The corrected source theorem follows from the same two-word gap cover.
No additional hypothesis is hidden in the statement beyond the cover itself. -/
theorem paper_thm_source_of_gapIsolatingCover
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hcover : GapIsolatingCover d m) : Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro _hd _hm f g hZ
  exact (partitionLemma_of_gapIsolatingCover hd hm hsource hcover) f g
    (Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ)

end Zpd.PaperM2.IsolatingSpan
