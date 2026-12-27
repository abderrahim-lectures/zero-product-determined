import Research.Zpd.PaperNullstellensatzM2ActiveGraph

/-!
# Empty-gap obstruction for minimal detected staircase partitions

This file proves a new structural lemma about closed sets of the staircase
partition `P_T` introduced in `PaperNullstellensatzM2PartitionKernel`.

For a word `σ` and a finite set `T` of labels, the `T`-skeleton of `σ`
records the relative order of the labels in `T` and, for every outside label
`x`, the number `before T σ x` of `T`-labels occurring before `x`.  The block
of `σ` in the staircase partition `P_T` consists of all permutations with the
same `T`-skeleton (`SameBlock T σ τ`).

The gap counts `gapCard T σ j` count the labels outside `T` occurring after
exactly `j` labels of `T` (that is, in the `j`-th gap of the `T`-skeleton).

Main result (`gapCard_ne_zero_or_succ_ne_zero_of_partSum_ne_zero`): let `T`
be a set whose immediate erasure `T.erase a` is undetected for some `a ∈ T`
(this holds in particular when `T` is a minimal detected set).  If the
`T`-block sum of `α` at `σ` is nonzero, then the two gaps adjacent to `a`
cannot both be empty:

  `gapCard T σ (before T σ a) ≠ 0 ∨ gapCard T σ (before T σ a + 1) ≠ 0`.

The proof is characteristic-free.  The key combinatorial identity
(`sameBlock_erase_iff_of_gap`) shows that when both adjacent gaps are empty,
the `P_T`-block and the coarser `P_{T.erase a}`-block of `σ` coincide; hence
the two block sums agree, contradicting non-detection of `T.erase a`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-! ### Basic gap-count identities -/

/-- Removing an element `a` from the retained set does not change `before` at
`a` itself, because `a` is never counted among the elements before itself. -/
lemma before_erase_self (U : Finset (Fin m)) (a : Fin m) (ρ : Equiv.Perm (Fin m)) :
    before (U.erase a) ρ a = before U ρ a := by
  unfold before
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hu⟩, hlt⟩
    exact ⟨hu, hlt⟩
  · rintro ⟨hu, hlt⟩
    refine ⟨⟨?_, hu⟩, hlt⟩
    rintro rfl
    exact absurd hlt (lt_irrefl _)

/-- Exact relation between `before T ρ j` and `before (T.erase a) ρ j`: deleting
`a` from `T` lowers the count by one exactly when `a` occurs before `j`. -/
lemma before_eq_erase_add_indicator {T : Finset (Fin m)} {a : Fin m} (ha : a ∈ T)
    {j : Fin m} (ρ : Equiv.Perm (Fin m)) :
    before T ρ j =
      before (T.erase a) ρ j +
        (if (ρ.symm a).val < (ρ.symm j).val then 1 else 0) := by
  unfold before
  have hT : T = insert a (T.erase a) := (Finset.insert_erase ha).symm
  conv_lhs => rw [hT]
  rw [Finset.filter_insert]
  by_cases hlt : (ρ.symm a).val < (ρ.symm j).val
  · rw [if_pos hlt, if_pos hlt]
    rw [Finset.card_insert_of_notMem]
    intro hm
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl
  · rw [if_neg hlt, if_neg hlt, add_zero]

/-- For `j` in the retained set `T.erase a`, inserting `a` into the skeleton
adds one to `before` at `j` exactly when `before (T.erase a) a ≤ before (T.erase a) j`. -/
lemma before_insert_eq_of_mem_erase {T : Finset (Fin m)} {a j : Fin m} (ha : a ∈ T)
    (hj : j ∈ T.erase a) (ρ : Equiv.Perm (Fin m)) :
    before T ρ j =
      before (T.erase a) ρ j +
        (if before (T.erase a) ρ a ≤ before (T.erase a) ρ j then 1 else 0) := by
  have hja : j ≠ a := (Finset.mem_erase.mp hj).1
  have hja' : a ∉ T.erase a := Finset.notMem_erase a T
  have hposne : (ρ.symm j).val ≠ (ρ.symm a).val := by
    intro h
    exact hja (ρ.symm.injective (Fin.ext h))
  rw [before_eq_erase_add_indicator ha ρ]
  have hiff : (ρ.symm a).val < (ρ.symm j).val ↔
      before (T.erase a) ρ a ≤ before (T.erase a) ρ j := by
    constructor
    · intro h
      by_contra hcon
      have hlt : before (T.erase a) ρ j < before (T.erase a) ρ a := by omega
      have hp : (ρ.symm j).val < (ρ.symm a).val :=
        (lt_iff_before_lt hj hja').mpr hlt
      exact absurd h (not_lt.mpr (le_of_lt hp))
    · intro h
      by_contra hcon
      have hp : (ρ.symm j).val < (ρ.symm a).val :=
        lt_of_le_of_ne (Nat.le_of_not_gt hcon) hposne
      have hlt : before (T.erase a) ρ j < before (T.erase a) ρ a :=
        (lt_iff_before_lt hj hja').mp hp
      exact absurd hlt (not_lt.mpr h)
  by_cases h : (ρ.symm a).val < (ρ.symm j).val
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh)), add_zero]

/-! ### The block equality when two adjacent gaps are empty -/

/-- If no label outside `T` sits either after `before T σ a` labels of `T` or
after `before T σ a + 1` labels of `T`, then the `P_T`-block and the
`P_{T.erase a}`-block of `σ` are the same set of permutations. -/
theorem sameBlock_erase_iff_of_gap {T : Finset (Fin m)} {a : Fin m}
    {σ τ : Equiv.Perm (Fin m)} (ha : a ∈ T)
    (hgap : ∀ x : Fin m, x ∉ T →
      before T σ x ≠ before T σ a ∧ before T σ x ≠ before T σ a + 1) :
    SameBlock T σ τ ↔ SameBlock (T.erase a) σ τ := by
  constructor
  · intro h
    exact sameBlock_of_subset (Finset.erase_subset a T) h
  · intro h'
    rw [sameBlock_iff_blockKey] at h' ⊢
    have h'j : ∀ j : Fin m, before (T.erase a) σ j = before (T.erase a) τ j :=
      fun j => congrFun h' j
    have h'a : before (T.erase a) σ a = before (T.erase a) τ a := h'j a
    rw [before_erase_self, before_erase_self] at h'a
    have hba : before T σ a = before T τ a := by rw [← h'a]
    funext j
    by_cases hja : j = a
    · subst j
      exact hba
    by_cases hjT : j ∈ T
    · -- `j` belongs to `T.erase a`: insert `a` using the comparison rule.
      have hj' : j ∈ T.erase a := Finset.mem_erase.mpr ⟨hja, hjT⟩
      rw [before_insert_eq_of_mem_erase ha hj' σ,
        before_insert_eq_of_mem_erase ha hj' τ]
      rw [h'j j, h'j a]
    · -- `j` is outside `T`: use the empty-gap hypothesis at `σ`.
      have hj' : j ∉ T.erase a := fun h => hjT (Finset.mem_of_mem_erase h)
      set b : ℕ := before T σ a with hb
      set c : ℕ := before T σ j with hc
      have hcne : c ≠ b ∧ c ≠ b + 1 := by
        have hh := hgap j hjT
        constructor
        · intro h
          exact hh.1 (by rw [← hc, h, hb])
        · intro h
          exact hh.2 (by rw [← hc, h, hb])
      have hσpos : (σ.symm a).val < (σ.symm j).val ↔ b < c := by
        rw [hb, hc]
        exact lt_iff_before_lt ha hjT
      have hτa : before T τ a = b := by
        rw [← hba]
      have hτcmp : (τ.symm a).val < (τ.symm j).val ↔ b < before T τ j := by
        rw [← hτa]
        exact lt_iff_before_lt ha hjT
      set d : ℕ := before (T.erase a) σ j with hd
      have hkeyd : before (T.erase a) τ j = d := by
        rw [← h'j j]
      have hσsum :
          d + (if (σ.symm a).val < (σ.symm j).val then 1 else 0) = c := by
        rw [hc, hd]
        exact (before_eq_erase_add_indicator ha σ).symm
      have hτsum :
          before (T.erase a) τ j +
              (if (τ.symm a).val < (τ.symm j).val then 1 else 0) = before T τ j :=
        (before_eq_erase_add_indicator ha τ).symm
      have hτeq : before T τ j = c := by
        by_cases hcase : c < b
        · -- `σ`-side gap value is `c`, so `d = c`.
          have hσ0 : (if (σ.symm a).val < (σ.symm j).val then 1 else 0) = 0 := by
            rw [if_neg]
            intro hh
            exact absurd (hσpos.mp hh) (not_lt.mpr (le_of_lt hcase))
          have hd_eq : d = c := by omega
          have hτval : before T τ j = d +
              (if (τ.symm a).val < (τ.symm j).val then 1 else 0) := by
            rw [← hkeyd]
            exact hτsum.symm
          by_cases hp : (τ.symm a).val < (τ.symm j).val
          · rw [if_pos hp] at hτval
            have hlt : b < before T τ j := hτcmp.mp hp
            rw [hτval, hd_eq] at hlt
            exact absurd hlt (not_lt.mpr (Nat.succ_le_of_lt hcase))
          · rw [if_neg hp] at hτval
            rw [hτval, hd_eq, Nat.add_zero]
        · -- `b < c`; the empty-gap hypothesis gives `b + 1 < c`, so `d + 1 = c`.
          have hbc : b < c := lt_of_le_of_ne (le_of_not_gt hcase) (fun h => hcne.1 h.symm)
          have hbc2 : b + 1 < c := by
            refine lt_of_le_of_ne (by omega) ?_
            intro h
            exact hcne.2 h.symm
          have hσ1 : (if (σ.symm a).val < (σ.symm j).val then 1 else 0) = 1 := by
            rw [if_pos]
            exact hσpos.mpr hbc
          have hd_eq : d + 1 = c := by omega
          have hτval : before T τ j = d +
              (if (τ.symm a).val < (τ.symm j).val then 1 else 0) := by
            rw [← hkeyd]
            exact hτsum.symm
          by_cases hp : (τ.symm a).val < (τ.symm j).val
          · rw [if_pos hp] at hτval
            rw [hτval, hd_eq]
          · rw [if_neg hp] at hτval
            have hle : ¬ b < before T τ j := fun h => hp (hτcmp.mpr h)
            rw [hτval, Nat.add_zero] at hle
            rw [← hd_eq] at hbc2
            have hbd : b < d := Nat.succ_lt_succ_iff.mp hbc2
            exact False.elim (absurd hbd (not_lt.mpr (le_of_not_gt hle)))
      rw [hτeq]

/-- Consequently, when both gaps adjacent to `a` are empty, the `α`-block sums
of `σ` for `P_T` and for `P_{T.erase a}` coincide. -/
theorem partSum_erase_eq_of_gap {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {a : Fin m} {σ : Equiv.Perm (Fin m)} (ha : a ∈ T)
    (hgap : ∀ x : Fin m, x ∉ T →
      before T σ x ≠ before T σ a ∧ before T σ x ≠ before T σ a + 1) :
    partSum α T σ = partSum α (T.erase a) σ := by
  unfold partSum
  congr 1
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact sameBlock_erase_iff_of_gap (σ := σ) (τ := τ) ha hgap

/-! ### Gap counts and the main obstruction -/

/-- `gapCard T σ j` is the number of labels outside `T` occurring after
exactly `j` labels of `T` in the word `σ`. -/
noncomputable def gapCard (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin m => x ∉ T ∧ before T σ x = j)).card

lemma gapCard_eq_zero_iff (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (j : ℕ) :
    gapCard T σ j = 0 ↔ ∀ x : Fin m, x ∉ T → before T σ x ≠ j := by
  unfold gapCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x hx hbefore
    exact h (Finset.mem_univ x) ⟨hx, hbefore⟩
  · intro h x _
    rintro ⟨hx, hbefore⟩
    exact h x hx hbefore

lemma gapCard_pos_iff_exists (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (j : ℕ) :
    0 < gapCard T σ j ↔ ∃ x : Fin m, x ∉ T ∧ before T σ x = j := by
  unfold gapCard
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨x, hx.1, hx.2⟩
  · rintro ⟨x, hx, hb⟩
    refine ⟨x, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hx, hb⟩

/-- **Empty-gap obstruction.**  Let `T` be a set such that `T.erase a` is
undetected, and let the `T`-block sum of `α` at `σ` be nonzero.  Then the two
gaps of the `T`-skeleton adjacent to `a` cannot both be empty. -/
theorem gapCard_ne_zero_or_succ_ne_zero_of_partSum_ne_zero
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {a : Fin m} (ha : a ∈ T)
    (hdet : partSum α T σ ≠ 0)
    (hmin : ¬ Detected α (T.erase a)) :
    gapCard T σ (before T σ a) ≠ 0 ∨ gapCard T σ (before T σ a + 1) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h0, h1⟩ := hcon
  have hz0 := (gapCard_eq_zero_iff T σ (before T σ a)).mp h0
  have hz1 := (gapCard_eq_zero_iff T σ (before T σ a + 1)).mp h1
  have hgap : ∀ x : Fin m, x ∉ T →
      before T σ x ≠ before T σ a ∧ before T σ x ≠ before T σ a + 1 := by
    intro x hx
    exact ⟨hz0 x hx, hz1 x hx⟩
  have heq := partSum_erase_eq_of_gap (α := α) (σ := σ) ha hgap
  have hzero : partSum α (T.erase a) σ = 0 := by
    by_contra hne
    exact hmin ⟨σ, hne⟩
  rw [heq, hzero] at hdet
  exact hdet rfl

/-- Minimal detected sets have no two consecutive empty gaps in any detecting
block.  Here minimality of `T` is expressed by non-detection of every
immediate erasure `T.erase a`. -/
theorem minimal_detected_gap_obstruction
    {α : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hmin : ∀ a ∈ T, ¬ Detected α (T.erase a))
    (hdet : partSum α T σ ≠ 0)
    (a : Fin m) (ha : a ∈ T) :
    gapCard T σ (before T σ a) ≠ 0 ∨ gapCard T σ (before T σ a + 1) ≠ 0 :=
  gapCard_ne_zero_or_succ_ne_zero_of_partSum_ne_zero ha hdet (hmin a ha)

end Zpd.PaperM2.PartitionKernel
