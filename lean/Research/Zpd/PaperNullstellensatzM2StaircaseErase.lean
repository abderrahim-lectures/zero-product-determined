import Research.Zpd.PaperNullstellensatzM2StaircaseKeys

/-!
# Exact key characterization after deleting a retained label

The erased staircase block is determined by the original retained key and
the coordinatewise collapsed outside-gap key.  This is the combinatorial
bridge between `partSum` and the grid deletion theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

open Zpd.PaperM2.Deletion

variable {m : ℕ} {F : Type*} [Field F]

/-- Outside gap ranks after collapsing the two gaps adjacent to a retained
label `a`. -/
noncomputable def CollapsedGapKey {m : ℕ} (W : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (a : {j : Fin m // j ∈ W}) :
    {j : Fin m // j ∉ W} → Fin W.card :=
  fun j => gapCollapse W.card (retRank W σ a) (gapFin W σ j.val)

/-- The original retained key is recoverable from an erased staircase block. -/
lemma retKey_eq_of_sameBlock_erase {W : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} {a : Fin m} (ha : a ∈ W)
    (h : SameBlock (W.erase a) σ τ) : RetKey W σ = RetKey W τ := by
  have haErase := h.2 a (Finset.notMem_erase a W)
  have ha0 : before W σ a = before W τ a := by
    have hh := haErase
    rw [before_erase_eq (σ := σ) ha a, before_erase_eq (σ := τ) ha a] at hh
    simpa only [lt_irrefl, if_false] using hh
  funext b
  change before W σ b.val = before W τ b.val
  by_cases hba : b.val = a
  · rw [hba]
    exact ha0
  · have hbW : b.val ∈ W.erase a := Finset.mem_erase.mpr ⟨hba, b.property⟩
    have hb0 := before_eq_of_mem h hbW
    have hcompσ := lt_iff_before_le (U := W.erase a) (σ := σ)
      (y := a) (x := b.val) (Finset.notMem_erase a W) hbW
    have hcompτ := lt_iff_before_le (U := W.erase a) (σ := τ)
      (y := a) (x := b.val) (Finset.notMem_erase a W) hbW
    have hpos : (σ.symm a).val < (σ.symm b.val).val ↔
        (τ.symm a).val < (τ.symm b.val).val := by
      rw [hcompσ, hcompτ, haErase, hb0]
    have hrankcomp : before W σ a < before W σ b.val ↔
        before W τ a < before W τ b.val := by
      rw [← lt_iff_before_lt_of_mem_left (σ := σ) ha,
        ← lt_iff_before_lt_of_mem_left (σ := τ) ha]
      exact hpos
    rw [before_erase_eq (σ := σ) ha b.val,
      before_erase_eq (σ := τ) ha b.val] at hb0
    by_cases hlt : before W σ a < before W σ b.val
    · have hltτ : before W τ a < before W τ b.val := hrankcomp.mp hlt
      rw [if_pos hlt, if_pos hltτ] at hb0
      have hposσ : 0 < before W σ b.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hposτ : 0 < before W τ b.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hltτ
      have hsucc := congrArg (fun x => x + 1) hb0
      rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt hposσ),
        Nat.sub_add_cancel (Nat.succ_le_of_lt hposτ)] at hsucc
    · have hltτ : ¬ before W τ a < before W τ b.val := by
        intro hh
        exact hlt (hrankcomp.mpr hh)
      rw [if_neg hlt, if_neg hltτ] at hb0
      exact hb0

/-- Exact erased-block characterization in terms of the original retained
key and the collapsed outside-gap key. -/
lemma sameBlock_erase_iff_retKey_collapsedGapKey {W : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} {a : Fin m} (ha : a ∈ W) :
    SameBlock (W.erase a) σ τ ↔
      RetKey W σ = RetKey W τ ∧
        CollapsedGapKey W σ ⟨a, ha⟩ = CollapsedGapKey W τ ⟨a, ha⟩ := by
  constructor
  · intro h
    refine ⟨retKey_eq_of_sameBlock_erase ha h, ?_⟩
    funext j
    apply Fin.ext
    have hj : j.val ∉ W.erase a := by
      intro hjE
      exact j.property (Finset.mem_of_mem_erase hjE)
    have hh := h.2 j.val hj
    rw [before_erase_eq_gapCollapse (σ := σ) ha j.val,
      before_erase_eq_gapCollapse (σ := τ) ha j.val] at hh
    exact hh
  · rintro ⟨hr, hg⟩
    rw [sameBlock_iff_blockKey]
    funext j
    rw [before_erase_eq_gapCollapse (σ := σ) ha j,
      before_erase_eq_gapCollapse (σ := τ) ha j]
    have hra : retRank W σ ⟨a, ha⟩ = retRank W τ ⟨a, ha⟩ := by
      apply Fin.ext
      exact congrFun hr ⟨a, ha⟩
    rw [hra]
    by_cases hj : j ∈ W
    · have hjg : gapFin W σ j = gapFin W τ j := by
        apply Fin.ext
        exact congrFun hr ⟨j, hj⟩
      rw [hjg]
    · have hgj := congrFun hg ⟨j, hj⟩
      simp only [CollapsedGapKey] at hgj
      rw [hra] at hgj
      exact congrArg Fin.val hgj

end Zpd.PaperM2.PartitionKernel
