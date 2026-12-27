import Research.Zpd.PaperNullstellensatzM2MatrixUnitCore
import Research.Zpd.PaperNullstellensatzM2PartitionKernel

/-!
# Matrix-unit tuples attached to ordered-gap staircase blocks

The tuple for a word `σ` puts a forward edge on each retained label and a
diagonal loop on each other label.  Its nonzero permutation products are
exactly the products from the `SameBlock` class of `σ`.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The gap rank of a label is bounded by the number of retained labels. -/
lemma before_le_card (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    before U σ i ≤ U.card := by
  unfold before
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A retained label has strictly smaller gap rank than `U.card`. -/
lemma before_lt_card_of_mem {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {i : Fin m} (hi : i ∈ U) : before U σ i < U.card := by
  unfold before
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : i ∈ U.filter
      (fun u => (σ.symm u).val < (σ.symm i).val) := by
    rw [heq]
    exact hi
  simp only [Finset.mem_filter] at hmem
  exact Nat.lt_irrefl _ hmem.2

/-- The number of diagonal steps taken at one label. -/
def step (U : Finset (Fin m)) (i : Fin m) : ℕ := if i ∈ U then 1 else 0

/-- The vertex after the matrix unit assigned to a label. -/
def after (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ :=
  before U σ i + step U i

/-- The next vertex is still at most the number of retained labels. -/
lemma after_le_card (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    after U σ i ≤ U.card := by
  unfold after step
  by_cases hi : i ∈ U
  · rw [if_pos hi]
    exact before_lt_card_of_mem hi
  · rw [if_neg hi, Nat.add_zero]
    exact before_le_card U σ i

/-- Source vertex of the matrix unit assigned to a label. -/
def srcIdx (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hs : U.card < d) (i : Fin m) : Fin d :=
  ⟨before U σ i, lt_of_le_of_lt (before_le_card U σ i) hs⟩

/-- Target vertex of the matrix unit assigned to a label. -/
def tgtIdx (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hs : U.card < d) (i : Fin m) : Fin d :=
  ⟨after U σ i, lt_of_le_of_lt (after_le_card U σ i) hs⟩

/-- The matrix-unit tuple attached to `U` and `σ`. -/
def unitPoint (F : Type*) [Field F] (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (hs : U.card < d) :
    Fin m → Matrix (Fin d) (Fin d) F :=
  fun i => mu F d (srcIdx U σ hs i) (tgtIdx U σ hs i)

/-- The first label has gap rank zero. -/
lemma before_first (U : Finset (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 1))) :
    before U σ (σ 0) = 0 := by
  unfold before
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro u _hu
  rw [Equiv.symm_apply_apply]
  exact Nat.not_lt_zero _

/-- Moving one position forward adds exactly the step of the current label. -/
lemma before_next (U : Finset (Fin m)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) (hj : j.val + 1 < m) :
    before U τ (τ ⟨j.val + 1, hj⟩) = before U τ (τ j) + step U (τ j) := by
  classical
  unfold before step
  by_cases hi : τ j ∈ U
  · simp only [if_pos hi]
    have hnot : τ j ∉ U.filter (fun u => (τ.symm u).val < (τ.symm (τ j)).val) := by
      intro hmem
      have hlt := (Finset.mem_filter.mp hmem).2
      rw [Equiv.symm_apply_apply] at hlt
      exact Nat.lt_irrefl _ hlt
    have hset :
        U.filter (fun u => (τ.symm u).val < (τ.symm (τ ⟨j.val + 1, hj⟩)).val) =
          insert (τ j)
            (U.filter (fun u => (τ.symm u).val < (τ.symm (τ j)).val)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Equiv.symm_apply_apply]
      constructor
      · rintro ⟨hu, hlt⟩
        by_cases huτ : u = τ j
        · exact Or.inl huτ
        · refine Or.inr ⟨hu, ?_⟩
          have hne : (τ.symm u).val ≠ j.val := by
            intro he
            have heq : τ.symm u = j := Fin.ext he
            have hval := congrArg τ heq
            simp only [Equiv.apply_symm_apply] at hval
            exact huτ hval
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
      · rintro (rfl | ⟨hu, hlt⟩)
        · refine ⟨hi, ?_⟩
          rw [Equiv.symm_apply_apply]
          exact Nat.lt_succ_self _
        · refine ⟨hu, ?_⟩
          linarith
    rw [hset, Finset.card_insert_of_notMem hnot]
  · simp only [if_neg hi, Nat.add_zero]
    have hset :
        U.filter (fun u => (τ.symm u).val < (τ.symm (τ ⟨j.val + 1, hj⟩)).val) =
          U.filter (fun u => (τ.symm u).val < (τ.symm (τ j)).val) := by
      ext u
      simp only [Finset.mem_filter, Equiv.symm_apply_apply]
      constructor
      · rintro ⟨hu, hlt⟩
        refine ⟨hu, ?_⟩
        have hne : (τ.symm u).val ≠ j.val := by
          intro he
          have heq : τ.symm u = j := Fin.ext he
          have hval := congrArg τ heq
          simp only [Equiv.apply_symm_apply] at hval
          subst u
          exact hi hu
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
      · rintro ⟨hu, hlt⟩
        exact ⟨hu, by linarith⟩
    rw [hset]

/-- A position is before the last position exactly when its label differs
from the last label. -/
lemma pos_lt_last_iff (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    (σ.symm u).val < m ↔ u ≠ σ (Fin.last m) := by
  constructor
  · intro h heq
    subst u
    rw [Equiv.symm_apply_apply] at h
    exact (Nat.lt_irrefl _ h)
  · intro hne
    have hlt := (σ.symm u).isLt
    have hval : (σ.symm u).val ≠ m := by
      intro he
      have heq : σ.symm u = Fin.last m := Fin.ext he
      have hcongr := congrArg σ heq
      simp only [Equiv.apply_symm_apply] at hcongr
      exact hne hcongr
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hval

/-- After the last matrix unit, the path has taken all `U.card` forward
steps. -/
lemma after_last (U : Finset (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 1))) :
    after U σ (σ (Fin.last m)) = U.card := by
  classical
  unfold after step before
  by_cases hi : σ (Fin.last m) ∈ U
  · simp only [if_pos hi]
    have hset :
        U.filter (fun u => (σ.symm u).val < (σ.symm (σ (Fin.last m))).val) =
          U.erase (σ (Fin.last m)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase, Equiv.symm_apply_apply,
        Fin.val_last, pos_lt_last_iff, and_comm]
    rw [hset, Finset.card_erase_of_mem hi]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨σ (Fin.last m), hi⟩)
  · simp only [if_neg hi, Nat.add_zero]
    have hset :
        U.filter (fun u => (σ.symm u).val < (σ.symm (σ (Fin.last m))).val) = U := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply, Fin.val_last, pos_lt_last_iff]
      constructor
      · exact And.left
      · intro hu
        refine ⟨hu, ?_⟩
        intro heq
        subst u
        exact hi hu
    rw [hset]

end

end Zpd.PaperM2.StaircasePencil
