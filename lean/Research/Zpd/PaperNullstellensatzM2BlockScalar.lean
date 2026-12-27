import Research.Zpd.PaperNullstellensatzM2NearTopOddGap
import Research.Zpd.PaperNullstellensatzM2RunCover

/-!
# Blockwise scalar propagation from run covers

A staircase block has a constant run-cover cost.  Consequently, if one block
of a detected set satisfies the strict run-cover bound, the partition scalar at
that set synchronizes every nonzero coefficient in the whole block.  This is a
pointwise consequence of the support-run argument, not a middle-connectivity
claim.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

universe u

variable {m d : ℕ} {F : Type u} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- On a staircase block, every retained label has the same position in both
words.  Its predecessors are determined by the common ordered-gap key. -/
lemma symm_eq_of_sameBlock_of_mem {T : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} (h : SameBlock T σ τ)
    {a : Fin m} (ha : a ∈ T) : σ.symm a = τ.symm a := by
  have hkey := sameBlock_iff_blockKey.mp h
  have hset : (Finset.univ.filter (fun x : Fin m =>
        (σ.symm x).val < (σ.symm a).val)) =
      (Finset.univ.filter (fun x : Fin m =>
        (τ.symm x).val < (τ.symm a).val)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x ∈ T
    · rw [before_lt_iff_of_mem hx ha, before_lt_iff_of_mem (σ := τ) hx ha,
        congrFun hkey x, congrFun hkey a]
    · rw [lt_iff_before_le hx ha, lt_iff_before_le (σ := τ) hx ha,
        congrFun hkey x, congrFun hkey a]
  have hcard := congrArg Finset.card hset
  rw [card_before_pos σ a, card_before_pos τ a] at hcard
  exact Fin.ext hcard

/-- Two words in one staircase block have the same retained-label membership
at every position. -/
lemma mem_apply_iff_of_sameBlock {T : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} (h : SameBlock T σ τ) (i : Fin m) :
    σ i ∈ T ↔ τ i ∈ T := by
  constructor
  · intro hi
    have hpos := symm_eq_of_sameBlock_of_mem h hi
    have hσi : σ.symm (σ i) = i := Equiv.symm_apply_apply σ i
    have hτi : τ.symm (σ i) = i := by
      rw [← hpos, hσi]
    have happ : τ i = σ i := by
      calc
        τ i = τ (τ.symm (σ i)) := congrArg τ hτi.symm
        _ = σ i := Equiv.apply_symm_apply τ (σ i)
    rw [happ]
    exact hi
  · intro hi
    have hpos := symm_eq_of_sameBlock_of_mem (sameBlock_symm h) hi
    have hτi : τ.symm (τ i) = i := Equiv.symm_apply_apply τ i
    have hσi : σ.symm (τ i) = i := by
      rw [← hpos, hτi]
    have happ : σ i = τ i := by
      calc
        σ i = σ (σ.symm (τ i)) := congrArg σ hσi.symm
        _ = τ i := Equiv.apply_symm_apply σ (τ i)
    rw [happ]
    exact hi

/-- `runCoverCost` depends only on the pointwise pattern of retained labels,
not on the identities or ordering of outside labels. -/
lemma runCoverCost_congr_of_forall₂ (T : Finset (Fin m))
    {l₁ l₂ : List (Fin m)}
    (h : List.Forall₂ (fun x y => (x ∈ T ↔ y ∈ T)) l₁ l₂) (k : ℕ) :
    runCoverCost T l₁ k = runCoverCost T l₂ k := by
  induction h generalizing k with
  | nil => rfl
  | @cons x y l₁ l₂ hxy htail ih =>
      by_cases hx : x ∈ T
      · have hy : y ∈ T := hxy.mp hx
        rw [runCoverCost, runCoverCost, if_pos hx, if_pos hy, ih 0]
      · have hy : y ∉ T := fun hymem => hx (hxy.mpr hymem)
        rw [runCoverCost, runCoverCost, if_neg hx, if_neg hy, ih (k + 1)]

/-- The run-cover bound is constant on every staircase block. -/
lemma runCoverBound_congr_of_sameBlock {T : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} (h : SameBlock T σ τ) :
    runCoverBound σ T = runCoverBound τ T := by
  unfold runCoverBound
  apply runCoverCost_congr_of_forall₂
  apply List.forall₂_of_length_eq_of_get
  · rw [List.length_ofFn, List.length_ofFn]
  · intro i h₁ h₂
    simp only [List.length_ofFn] at h₁ h₂
    rw [List.get_ofFn, List.get_ofFn]
    exact mem_apply_iff_of_sameBlock h ⟨i, h₁⟩

/-- A detected root and a strict run-cover bound at one support word identify
that word's coefficient with the root partition scalar. -/
lemma apply_eq_of_runCoverBound {T : Finset (Fin m)}
    (hTdet : Detected α T) {lamT : F}
    (hT : ∀ τ, partSum β T τ = lamT * partSum α T τ)
    (hP : PartitionProp α β d) {σ : Equiv.Perm (Fin m)}
    (hbound : runCoverBound σ T < d) :
    β σ = lamT * α σ := by
  obtain ⟨σ₀, hσ₀⟩ := hTdet
  obtain ⟨U, hTU, hUisol, hUbound⟩ := exists_isolating_superset_runCover σ T
  have hUcard : U.card < d := lt_of_le_of_lt hUbound hbound
  obtain ⟨lamU, hU⟩ := hP U hUcard
  have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU σ₀ hσ₀
  have h := hU σ
  rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at h
  rw [← hlam] at h
  exact h

/-- The root scalar propagates to every support word in a staircase block
whose common run-cover bound is below the allowed partition depth. -/
lemma apply_eq_of_sameBlock_of_runCoverBound {T : Finset (Fin m)}
    (hTdet : Detected α T) {lamT : F}
    (hT : ∀ τ, partSum β T τ = lamT * partSum α T τ)
    (hP : PartitionProp α β d) {σ τ : Equiv.Perm (Fin m)}
    (hblock : SameBlock T σ τ) (hbound : runCoverBound σ T < d) :
    β τ = lamT * α τ := by
  apply apply_eq_of_runCoverBound hTdet hT hP
  rw [← runCoverBound_congr_of_sameBlock hblock]
  exact hbound

/-- At a detected set with a good run-cover block, there is a support word in
that block carrying the root scalar. -/
lemma exists_support_apply_eq_of_sameBlock_of_runCoverBound
    {T : Finset (Fin m)} {lamT : F}
    (hT : ∀ τ, partSum β T τ = lamT * partSum α T τ)
    (hP : PartitionProp α β d) {σ : Equiv.Perm (Fin m)}
    (hσ : partSum α T σ ≠ 0) (hbound : runCoverBound σ T < d) :
    ∃ τ, SameBlock T σ τ ∧ α τ ≠ 0 ∧ β τ = lamT * α τ := by
  have hTdet : Detected α T := ⟨σ, hσ⟩
  have hsum : (Finset.univ.filter (fun τ => SameBlock T σ τ)).sum α ≠ 0 := hσ
  obtain ⟨τ, hτmem, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hblock : SameBlock T σ τ := (Finset.mem_filter.mp hτmem).2
  exact ⟨τ, hblock, hτ,
    apply_eq_of_sameBlock_of_runCoverBound hTdet hT hP hblock hbound⟩

end Zpd.PaperM2.PartitionKernel
