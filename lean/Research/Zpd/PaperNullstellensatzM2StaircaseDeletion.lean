import Research.Zpd.PaperNullstellensatzM2ZeroTotalInterface
import Research.Zpd.PaperNullstellensatzM2StaircaseErase
import Research.Zpd.PaperNullstellensatzM2RetainedDeletion

/-!
# From retained grid deletion to detected immediate deletion

For a fixed retained key, `sliceSum` groups coefficient sums by outside-gap
grid point.  A collapsed push-forward is the sum over a `SliceFiber`.  The
erased-key characterization identifies every nonempty such fibre with one
block of the deleted staircase partition, so undetected deletion forces all
push-forwards to vanish.  Retained grid deletion then proves the canonical
`ImmediateDeletionProperty` when `m < 2 * W.card`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

open Zpd.PaperM2.Deletion

variable {m : ℕ} {F : Type*} [Field F]

/-- Coefficient sum on one retained-key/outside-gap grid point. -/
noncomputable def sliceSum (α : Equiv.Perm (Fin m) → F) (W : Finset (Fin m))
    (π : {j : Fin m // j ∈ W} → ℕ)
    (g : {j : Fin m // j ∉ W} → Fin (W.card + 1)) : F :=
  (Finset.univ.filter (fun τ => RetKey W τ = π ∧ GapKeyFin W τ = g)).sum α

/-- The fibre of a collapsed outside-gap key inside one retained-key slice. -/
noncomputable def SliceFiber (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (a : {j : Fin m // j ∈ W})
    (y : {j : Fin m // j ∉ W} → Fin W.card) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun τ =>
    RetKey W τ = RetKey W σ ∧ CollapsedGapKey W τ a = y)

/-- The diagonal slice sum is exactly the canonical staircase block sum. -/
lemma sliceSum_eq_partSum (α : Equiv.Perm (Fin m) → F)
    (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    sliceSum α W (RetKey W σ) (GapKeyFin W σ) = partSum α W σ := by
  unfold sliceSum partSum
  apply Finset.sum_congr
  · ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, hg⟩
      exact sameBlock_iff_retKey_gapKeyFin.mpr ⟨hr.symm, hg.symm⟩
    · intro h
      have hk := sameBlock_iff_retKey_gapKeyFin.mp h
      exact ⟨hk.1.symm, hk.2.symm⟩
  · intro τ _
    rfl

/-- A `SliceFiber` is also described by the fixed grid collapse at the
reference word's retained rank. -/
lemma sliceFiber_eq_filter_collapse (W : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (a : {j : Fin m // j ∈ W})
    (y : {j : Fin m // j ∉ W} → Fin W.card) :
    SliceFiber W σ a y = Finset.univ.filter (fun τ =>
      RetKey W τ = RetKey W σ ∧
        (fun c => gapCollapse W.card (retRank W σ a) (GapKeyFin W τ c)) = y) := by
  ext τ
  simp only [SliceFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, hg⟩
    refine ⟨hr, ?_⟩
    have hra : retRank W τ a = retRank W σ a := by
      apply Fin.ext
      exact congrFun hr a
    funext c
    have hg' := congrFun hg c
    change gapCollapse W.card (retRank W τ a) (gapFin W τ c.val) = y c at hg'
    rw [hra] at hg'
    exact hg'
  · rintro ⟨hr, hg⟩
    refine ⟨hr, ?_⟩
    have hra : retRank W τ a = retRank W σ a := by
      apply Fin.ext
      exact congrFun hr a
    funext c
    have hg' := congrFun hg c
    change gapCollapse W.card (retRank W σ a) (gapFin W τ c.val) = y c at hg'
    rw [← hra] at hg'
    exact hg'

/-- Summing `sliceSum` over one collapsed grid fibre gives the sum over the
corresponding `SliceFiber`.  This is a single application of finite
fiberwise summation; on each grid point the two filters agree because the
collapsed value is fixed. -/
lemma sum_sliceSum_collapse (α : Equiv.Perm (Fin m) → F)
    (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (a : {j : Fin m // j ∈ W})
    (y : {j : Fin m // j ∉ W} → Fin W.card) :
    (∑ g ∈ Finset.univ.filter (fun g : {j : Fin m // j ∉ W} → Fin (W.card + 1) =>
        (fun c => gapCollapse W.card (retRank W σ a) (g c)) = y),
      sliceSum α W (RetKey W σ) g) = (SliceFiber W σ a y).sum α := by
  rw [sliceFiber_eq_filter_collapse]
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (fun τ =>
    RetKey W τ = RetKey W σ ∧
      (fun c => gapCollapse W.card (retRank W σ a) (GapKeyFin W τ c)) = y)
  let G : Finset ({j : Fin m // j ∉ W} → Fin (W.card + 1)) :=
    Finset.univ.filter (fun g =>
      (fun c => gapCollapse W.card (retRank W σ a) (g c)) = y)
  have hmap : ∀ τ ∈ S, GapKeyFin W τ ∈ G := by
    intro τ hτ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hτ.2
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := G) (g := GapKeyFin W) (f := α) hmap
  change G.sum (fun g => sliceSum α W (RetKey W σ) g) = S.sum α
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro g hg
  have hgQ : (fun c => gapCollapse W.card (retRank W σ a) (g c)) = y := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact hg
  have hfilter : S.filter (fun τ => GapKeyFin W τ = g) =
      Finset.univ.filter (fun τ =>
        RetKey W τ = RetKey W σ ∧ GapKeyFin W τ = g) := by
    ext τ
    constructor
    · intro h
      have h' := Finset.mem_filter.mp h
      have hS : RetKey W τ = RetKey W σ ∧
          (fun c => gapCollapse W.card (retRank W σ a) (GapKeyFin W τ c)) = y := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using h'.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hS.1, h'.2⟩
    · intro h
      have h' : RetKey W τ = RetKey W σ ∧ GapKeyFin W τ = g := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨h'.1, ?_⟩, h'.2⟩
      rw [h'.2]
      exact hgQ
  rw [hfilter]
  rfl

/-- A nonempty `SliceFiber` is exactly one block of the erased partition. -/
lemma sliceFiber_eq_block {W : Finset (Fin m)} {σ τ₀ : Equiv.Perm (Fin m)}
    {a : {j : Fin m // j ∈ W}}
    {y : {j : Fin m // j ∉ W} → Fin W.card}
    (hτ₀ : τ₀ ∈ SliceFiber W σ a y) :
    SliceFiber W σ a y =
      Finset.univ.filter (fun τ => SameBlock (W.erase a.val) τ₀ τ) := by
  have h₀ : RetKey W τ₀ = RetKey W σ ∧ CollapsedGapKey W τ₀ a = y := by
    simpa only [SliceFiber, Finset.mem_filter, Finset.mem_univ, true_and] using hτ₀
  ext τ
  simp only [SliceFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h₁
    apply (sameBlock_erase_iff_retKey_collapsedGapKey a.property).mpr
    exact ⟨h₀.1.trans h₁.1.symm, h₀.2.trans h₁.2.symm⟩
  · intro h
    have hk := (sameBlock_erase_iff_retKey_collapsedGapKey a.property).mp h
    exact ⟨hk.1.symm.trans h₀.1, hk.2.symm.trans h₀.2⟩

/-- If the erased partition is undetected, every collapsed slice fibre has
zero coefficient sum. -/
lemma sliceFiber_sum_eq_zero_of_partSum_erase_eq_zero
    (α : Equiv.Perm (Fin m) → F) (W : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (a : {j : Fin m // j ∈ W})
    (y : {j : Fin m // j ∉ W} → Fin W.card)
    (hzero : ∀ τ, partSum α (W.erase a.val) τ = 0) :
    (SliceFiber W σ a y).sum α = 0 := by
  by_cases hS : (SliceFiber W σ a y).Nonempty
  · obtain ⟨τ₀, hτ₀⟩ := hS
    rw [sliceFiber_eq_block hτ₀]
    exact hzero τ₀
  · apply Finset.sum_eq_zero
    intro τ hτ
    exact (hS ⟨τ, hτ⟩).elim

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Deletion

variable {F : Type*} [Field F] {m : ℕ}

/-- The detected corollary of retained grid deletion: above half the word
length, every detected staircase set has a detected immediate subset. -/
theorem immediateDeletionProperty_of_gridDeletion (F : Type*) [Field F]
    (m : ℕ) : ImmediateDeletionProperty F m := by
  intro α W hmW hdet
  by_contra hno
  have hzeroDelete : ∀ a ∈ W, ∀ τ, partSum α (W.erase a) τ = 0 := by
    intro a ha τ
    by_contra hne
    apply hno
    exact ⟨a, ha, τ, hne⟩
  obtain ⟨σ, hσ⟩ := hdet
  let A : ({j : Fin m // j ∉ W} → Fin (W.card + 1)) → F :=
    fun g => sliceSum α W (RetKey W σ) g
  have hA0 : A ≠ 0 := by
    intro hA
    apply hσ
    rw [← sliceSum_eq_partSum α W σ]
    exact congrFun hA (GapKeyFin W σ)
  have hcardC : Fintype.card {j : Fin m // j ∉ W} = m - W.card := by
    rw [Fintype.card_subtype_compl (fun j => j ∈ W)]
    simp only [Fintype.card_fin, Fintype.card_coe]
  have hWle : W.card ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ W))
  have hcard : Fintype.card {j : Fin m // j ∉ W} <
      (Finset.univ : Finset (Fin W.card)).card := by
    rw [hcardC]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h1 : m - W.card + W.card = m := Nat.sub_add_cancel hWle
    have hm' : m - W.card + W.card < W.card + W.card := by
      calc m - W.card + W.card = m := h1
        _ < 2 * W.card := hmW
        _ = W.card + W.card := Nat.two_mul W.card
    exact Nat.lt_of_add_lt_add_right hm'
  have hpush : ∀ (r : Fin W.card) (y : {j : Fin m // j ∉ W} → Fin W.card),
      ∑ g ∈ Finset.univ.filter (fun g : {j : Fin m // j ∉ W} → Fin (W.card + 1) =>
        (fun c => gapCollapse W.card r (g c)) = y), A g = 0 := by
    intro r y
    dsimp only [A]
    obtain ⟨a, ha⟩ := retRank_surjective W σ r
    rw [← ha, sum_sliceSum_collapse]
    apply sliceFiber_sum_eq_zero_of_partSum_erase_eq_zero
    exact hzeroDelete a.val a.property
  obtain ⟨r, _hr, y, hy⟩ := exists_pushNonzero_of_ne_zero_retained
    (Finset.univ : Finset (Fin W.card)) hcard hA0
  exact hy (hpush r y)

end Zpd.PaperM2.Integration
