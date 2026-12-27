import Research.Zpd.PaperNullstellensatzM2StaircaseBlocks
import Research.Zpd.PaperNullstellensatzM2GridDeletion

/-!
# Keys for staircase partitions and deletion of one retained label

`RetKey` records the gap ranks of retained labels and `GapKeyFin` records
those of outside labels.  The main formula `before_erase_eq_gapCollapse`
shows that deleting a retained label applies `gapCollapse` coordinatewise to
the complete ordered-gap key.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

open Zpd.PaperM2.Deletion
open Zpd.PaperM2.StaircasePencil

variable {m : ℕ} {F : Type*} [Field F]

/-- Gap ranks of the retained labels. -/
noncomputable def RetKey {m : ℕ} (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    {j : Fin m // j ∈ W} → ℕ :=
  fun j => before W σ j.val

/-- Gap ranks of all labels, packed into `Fin (W.card + 1)`. -/
noncomputable def gapFin {m : ℕ} (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    Fin (W.card + 1) :=
  ⟨before W σ j, Nat.lt_succ_of_le (before_le_card W σ j)⟩

/-- Gap ranks of the outside labels. -/
noncomputable def GapKeyFin {m : ℕ} (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    {j : Fin m // j ∉ W} → Fin (W.card + 1) :=
  fun j => gapFin W σ j.val

/-- The rank of a retained label, packed into `Fin W.card`. -/
noncomputable def retRank {m : ℕ} (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (a : {j : Fin m // j ∈ W}) : Fin W.card :=
  ⟨before W σ a.val, before_lt_card_of_mem a.property⟩

/-- A retained label's position relative to any other label is detected by
strict comparison of ordered-gap ranks. -/
lemma lt_iff_before_lt_of_mem_left {W : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {a j : Fin m} (ha : a ∈ W) :
    (σ.symm a).val < (σ.symm j).val ↔ before W σ a < before W σ j := by
  by_cases hj : j ∈ W
  · exact before_lt_iff_of_mem ha hj
  · exact lt_iff_before_lt ha hj

/-- Retained ranks are injective. -/
lemma retRank_injective (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Function.Injective (retRank W σ) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  apply Subtype.ext
  rcases lt_trichotomy (σ.symm a).val (σ.symm b).val with hlt | heq | hgt
  · have hbefore := before_lt_of_lt ha hb hlt
    have hval := congrArg Fin.val hab
    change before W σ a = before W σ b at hval
    exact absurd hval (Nat.ne_of_lt hbefore)
  · exact σ.symm.injective (Fin.ext heq)
  · have hbefore := before_lt_of_lt hb ha hgt
    have hval := congrArg Fin.val hab
    change before W σ a = before W σ b at hval
    exact absurd hval.symm (Nat.ne_of_lt hbefore)

/-- Retained ranks form a bijection onto `Fin W.card`. -/
lemma retRank_surjective (W : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Function.Surjective (retRank W σ) := by
  apply Function.Bijective.surjective
  apply (Fintype.bijective_iff_injective_and_card (retRank W σ)).mpr
  constructor
  · exact retRank_injective W σ
  · simp

/-- Deleting a retained label decreases exactly the gap ranks strictly above
its own rank.  This formula holds for retained and outside labels alike. -/
lemma before_erase_eq {W : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {a : Fin m} (ha : a ∈ W) (j : Fin m) :
    before (W.erase a) σ j =
      if before W σ a < before W σ j then before W σ j - 1 else before W σ j := by
  by_cases h : (σ.symm a).val < (σ.symm j).val
  · have hrank : before W σ a < before W σ j :=
      (lt_iff_before_lt_of_mem_left ha).mp h
    rw [if_pos hrank]
    unfold before
    have hfilter : W.filter (fun u => (σ.symm u).val < (σ.symm j).val) =
        insert a ((W.erase a).filter (fun u => (σ.symm u).val < (σ.symm j).val)) := by
      ext u
      by_cases hua : u = a
      · subst u
        constructor
        · intro _hu
          exact Finset.mem_insert_self a _
        · intro _hu
          apply Finset.mem_filter.mpr
          exact ⟨ha, h⟩
      · simp [hua, Finset.mem_erase, and_assoc]
    rw [hfilter, Finset.card_insert_of_notMem (by simp)]
    exact (Nat.add_sub_cancel _ 1).symm
  · have hrank : ¬ before W σ a < before W σ j := by
      intro hh
      exact h ((lt_iff_before_lt_of_mem_left ha).mpr hh)
    rw [if_neg hrank]
    unfold before
    have hfilter : W.filter (fun u => (σ.symm u).val < (σ.symm j).val) =
        (W.erase a).filter (fun u => (σ.symm u).val < (σ.symm j).val) := by
      ext u
      by_cases hua : u = a
      · subst u
        constructor
        · intro hu
          exact (h (Finset.mem_filter.mp hu).2).elim
        · intro hu
          exact ((Finset.notMem_erase a W) (Finset.mem_filter.mp hu).1).elim
      · simp [hua, Finset.mem_erase, and_assoc]
    rw [hfilter]

/-- The deletion formula is precisely the grid `gapCollapse` used in the
retained deletion theorem. -/
lemma before_erase_eq_gapCollapse {W : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {a : Fin m} (ha : a ∈ W) (j : Fin m) :
    before (W.erase a) σ j =
      (gapCollapse W.card (retRank W σ ⟨a, ha⟩) (gapFin W σ j)).val := by
  rw [before_erase_eq ha j, gapCollapse_val]
  dsimp only [retRank, gapFin]
  by_cases h : before W σ a < before W σ j
  · have hle : ¬ before W σ j ≤ before W σ a := by omega
    simp [h, hle]
  · have hle : before W σ j ≤ before W σ a := by omega
    simp [h, hle]

/-- The two parts of the ordered-gap key determine `SameBlock`. -/
lemma sameBlock_iff_retKey_gapKeyFin {W : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} :
    SameBlock W σ τ ↔ RetKey W σ = RetKey W τ ∧ GapKeyFin W σ = GapKeyFin W τ := by
  constructor
  · intro h
    have hk := sameBlock_iff_blockKey.mp h
    constructor
    · funext j
      exact congrFun hk j.val
    · funext j
      apply Fin.ext
      exact congrFun hk j.val
  · rintro ⟨hr, hg⟩
    rw [sameBlock_iff_blockKey]
    funext j
    by_cases hj : j ∈ W
    · exact congrFun hr ⟨j, hj⟩
    · have h := congrArg Fin.val (congrFun hg ⟨j, hj⟩)
      exact h

end Zpd.PaperM2.PartitionKernel
