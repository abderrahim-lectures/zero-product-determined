import Research.Zpd.PaperNullstellensatzM2SourceTranspositionJoin
import Research.Zpd.PaperNullstellensatzM2PencilTrails
import Research.Zpd.PaperNullstellensatzM2ParityCover

/-!
# Fixed-label tails for the contiguous all-transposition join

The new matrices in a joining block need not have a common column support.
We first generalize the old-prefix/new-suffix decomposition to a family of
column-support vertices.  We then append a rigid matrix-unit staircase to the
P140 all-transposition tuple.  The staircase has exactly one surviving word,
so the exact transposition-distance argument applies unchanged.
-/

open scoped BigOperators
open Matrix
open Classical

set_option linter.unusedTactic false

namespace Zpd.PaperM2.SourceTranspositionJoin

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.FixedPointJoin
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- Old/new decomposition when each new matrix has its own column-support
vertex.  Every old matrix avoids every one of those vertices. -/
theorem exists_old_prefix_new_suffix_of_columnSupport_family
    {α β : Type*} {d : ℕ} {b : β → Fin d}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    {w : List (α ⊕ β)}
    (hOld : ∀ a, Sum.inl a ∈ w → ∀ c, Avoid (b c) (x a))
    (hNew : ∀ c, ColumnSupport (b c) (y c))
    (hprod : blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x y w = (P.map x).prod * (N.map y).prod := by
  induction w with
  | nil =>
      refine ⟨[], [], rfl, ?_⟩
      change (1 : Matrix (Fin d) (Fin d) F) = 1 * 1
      rw [mul_one]
  | cons z zs ih =>
      have htail : blockProd x y zs ≠ 0 := by
        intro hz
        apply hprod
        change blockMatrix x y z * blockProd x y zs = 0
        rw [hz, mul_zero]
      have hOldTail : ∀ a, Sum.inl a ∈ zs → ∀ c, Avoid (b c) (x a) := by
        intro a ha c
        exact hOld a (List.mem_cons_of_mem z ha) c
      obtain ⟨P, N, hsplit, hprodTail⟩ := ih hOldTail htail
      cases z with
      | inl a =>
          refine ⟨a :: P, N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change x a * blockProd x y zs =
              ((a :: P).map x).prod * (N.map y).prod
            rw [hprodTail]
            change x a * ((P.map x).prod * (N.map y).prod) =
              (x a * (P.map x).prod) * (N.map y).prod
            rw [mul_assoc]
      | inr c =>
          have hP : P = [] := by
            cases P with
            | nil => rfl
            | cons a P =>
                exfalso
                apply hprod
                change y c * blockProd x y zs = 0
                rw [hprodTail]
                change y c * ((x a * (P.map x).prod) * (N.map y).prod) = 0
                have haZs : Sum.inl a ∈ zs := by
                  rw [hsplit]
                  exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩)
                have hzero : y c * x a = 0 :=
                  mul_eq_zero_of_columnSupport_of_avoid (hNew c)
                    (hOld a (List.mem_cons_of_mem (Sum.inr c) haZs) c)
                rw [← mul_assoc, ← mul_assoc, hzero, zero_mul, zero_mul]
          subst P
          refine ⟨[], c :: N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change y c * blockProd x y zs =
              (1 : Matrix (Fin d) (Fin d) F) * ((c :: N).map y).prod
            rw [hprodTail]
            change y c * ((1 : Matrix (Fin d) (Fin d) F) * (N.map y).prod) =
              1 * (y c * (N.map y).prod)
            rw [one_mul, one_mul]

/-- Split labels below `n` from labels at or above `n`. -/
def splitTail (n i : ℕ) : ℕ ⊕ ℕ :=
  if i < n then Sum.inl i else Sum.inr (i - n)

/-- Reassemble the two label classes. -/
def unsplitTail (n : ℕ) : ℕ ⊕ ℕ → ℕ
  | Sum.inl i => i
  | Sum.inr j => n + j

theorem unsplit_splitTail (n i : ℕ) :
    unsplitTail n (splitTail n i) = i := by
  by_cases hold : i < n
  · simp [splitTail, unsplitTail, hold]
  · have hin : n ≤ i := Nat.le_of_not_gt hold
    simp [splitTail, unsplitTail, hold, Nat.add_sub_cancel' hin]

/-- The canonical suffix on offsets `0,...,r-1`. -/
def tailWord (n r : ℕ) : List ℕ :=
  (List.range r).map (fun j => n + j)

theorem mem_tailWord {n r x : ℕ} (hx : x ∈ tailWord n r) : n ≤ x ∧ x < n + r := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hj' : j < r := List.mem_range.mp hj
  exact ⟨Nat.le_add_right n j, Nat.add_lt_add_left hj' n⟩

theorem tailWord_nodup (n r : ℕ) : (tailWord n r).Nodup := by
  apply List.Nodup.map_on
  · intro a ha b hb hab
    have heq : a = b := Nat.add_left_cancel hab
    exact heq
  · exact List.nodup_range

theorem mem_inl_splitTail {n a : ℕ} {w : List ℕ}
    (ha : Sum.inl a ∈ w.map (splitTail n)) : a ∈ w ∧ a < n := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp ha
  by_cases hold : i < n
  · simp [splitTail, hold] at heq
    subst i
    exact ⟨hi, hold⟩
  · simp [splitTail, hold] at heq

theorem mem_inr_splitTail {n b : ℕ} {w : List ℕ}
    (hb : Sum.inr b ∈ w.map (splitTail n)) :
    ∃ i, i ∈ w ∧ n ≤ i ∧ b = i - n := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp hb
  by_cases hold : i < n
  · simp [splitTail, hold] at heq
  · have hni : n ≤ i := Nat.le_of_not_gt hold
    have hib : b = i - n := by
      simpa [splitTail, hold] using heq.symm
    exact ⟨i, hi, hni, hib⟩

/-- Completeness splits along the old/new boundary. -/
theorem complete_splitTail {n r : ℕ} {w P N : List ℕ}
    (hw : Complete (n + r) w)
    (hsplit : w.map (splitTail n) = P.map Sum.inl ++ N.map Sum.inr) :
    Complete n P ∧ Complete r N ∧ w = P ++ N.map (fun j => n + j) := by
  have hnodupMap : (w.map (splitTail n)).Nodup := by
    apply hw.1.map_on
    intro x hx y hy heq
    have hu := congrArg (unsplitTail n) heq
    rw [unsplit_splitTail, unsplit_splitTail] at hu
    exact hu
  have hnodupSplit : (P.map Sum.inl ++ N.map Sum.inr).Nodup := by
    rwa [← hsplit]
  have hnodupParts := List.nodup_append.mp hnodupSplit
  have hPnodup : P.Nodup := List.Nodup.of_map Sum.inl hnodupParts.1
  have hNnodup : N.Nodup := List.Nodup.of_map Sum.inr hnodupParts.2.1
  have hPcomplete : Complete n P := by
    refine ⟨hPnodup, ?_⟩
    intro i
    constructor
    · intro hiP
      have ha : Sum.inl i ∈ w.map (splitTail n) := by
        rw [hsplit]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i, hiP, rfl⟩)
      exact (mem_inl_splitTail ha).2
    · intro hi
      have hiw : i ∈ w := (hw.2 i).mpr
        (Nat.lt_of_lt_of_le hi (Nat.le_add_right n r))
      have ha : Sum.inl i ∈ w.map (splitTail n) := by
        apply List.mem_map.mpr
        have hsplit : splitTail n i = Sum.inl i := by
          unfold splitTail
          rw [if_pos hi]
        exact ⟨i, hiw, hsplit⟩
      rw [hsplit] at ha
      rcases List.mem_append.mp ha with hp | hn
      · obtain ⟨j, hj, heq⟩ := List.mem_map.mp hp
        cases heq
        exact hj
      · obtain ⟨j, hj, heq⟩ := List.mem_map.mp hn
        cases heq
  have hNcomplete : Complete r N := by
    refine ⟨hNnodup, ?_⟩
    intro j
    constructor
    · intro hjN
      have hb : Sum.inr j ∈ w.map (splitTail n) := by
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨j, hjN, rfl⟩)
      obtain ⟨i, hi, hni, hji⟩ := mem_inr_splitTail hb
      have hir : i < n + r := (hw.2 i).mp hi
      have hjr : j < r := by
        omega; done
      exact hjr
    · intro hj
      have hiw : n + j ∈ w := (hw.2 (n + j)).mpr (Nat.add_lt_add_left hj n)
      have hb : Sum.inr j ∈ w.map (splitTail n) := by
        apply List.mem_map.mpr
        have hsplit : splitTail n (n + j) = Sum.inr j := by
          unfold splitTail
          have hn : ¬ n + j < n := Nat.not_lt.mpr (Nat.le_add_right n j)
          rw [if_neg hn, Nat.add_sub_cancel_left]
        exact ⟨n + j, hiw, hsplit⟩
      rw [hsplit] at hb
      rcases List.mem_append.mp hb with hp | hn
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hp
        cases heq
      · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hn
        cases heq
        exact hi
  have hwEq : w = P ++ N.map (fun j => n + j) := by
    have hu := congrArg (fun L => L.map (unsplitTail n)) hsplit
    have hleft : (w.map (splitTail n)).map (unsplitTail n) = w := by
      rw [List.map_map]
      calc
        w.map (unsplitTail n ∘ splitTail n) = w.map id := by
          apply List.map_congr_left
          intro i hi
          exact unsplit_splitTail n i
        _ = w := List.map_id w
    rw [hleft] at hu
    simpa [List.map_map, Function.comp_def, unsplitTail] using hu
  exact ⟨hPcomplete, hNcomplete, hwEq⟩

/-- The forward labels of the rigid staircase on `r+1` labels. -/
def tailU (r : ℕ) : Finset (Fin (r + 1)) :=
  baseForward (1 : Equiv.Perm (Fin (r + 1)))

theorem card_tailU (r : ℕ) : (tailU r).card = (r + 2) / 2 := by
  exact card_baseForward (1 : Equiv.Perm (Fin (r + 1)))

/-- Shifted source vertex of a staircase matrix unit. -/
def tailSrc (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d)
    (i : Fin (r + 1)) : Fin (d + 1) :=
  ⟨s + before (tailU r) 1 i, by
    have hb := before_le_card (tailU r) (1 : Equiv.Perm (Fin (r + 1))) i
    rw [card_tailU] at hb
    have hle : s + before (tailU r) 1 i ≤ d :=
      (Nat.add_le_add_left hb s).trans hd
    exact Nat.lt_succ_of_le hle⟩

/-- Shifted target vertex of a staircase matrix unit. -/
def tailTgt (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d)
    (i : Fin (r + 1)) : Fin (d + 1) :=
  ⟨s + after (tailU r) 1 i, by
    have hb := after_le_card (tailU r) (1 : Equiv.Perm (Fin (r + 1))) i
    rw [card_tailU] at hb
    have hle : s + after (tailU r) 1 i ≤ d :=
      (Nat.add_le_add_left hb s).trans hd
    exact Nat.lt_succ_of_le hle⟩

/-- A shifted matrix-unit staircase. -/
def tailMatrix (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d)
    (i : Fin (r + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  mu F (d + 1) (tailSrc s d r hd i) (tailTgt s d r hd i)

/-- Natural-label wrapper used before a complete word is identified with a
permutation. -/
def tailNatMatrix (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d) (j : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  tailMatrix (F := F) s d r hd (finOfNat (r + 1) j)

/-- Product of staircase matrices selected by a natural-label word. -/
def tailEval (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d) (w : List ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  (w.map (tailNatMatrix (F := F) s d r hd)).prod

theorem tailEval_ofFn (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d)
    (ρ : Equiv.Perm (Fin (r + 1))) :
    tailEval (F := F) s d r hd (List.ofFn (fun i => (ρ i).val)) =
      Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ (tailMatrix s d r hd) := by
  unfold tailEval Zpd.PaperM2.wordEvalPm
  rw [← List.ofFn_comp']
  have hfun : (fun i : Fin (r + 1) =>
      tailNatMatrix (F := F) s d r hd (ρ i).val) =
      (fun i => tailMatrix s d r hd (ρ i)) := by
    funext i
    unfold tailNatMatrix
    rw [finOfNat_eq (ρ i).isLt]
  rw [hfun]
  exact listProd_ofFn_eq_wordProd (r + 1)
    (fun i => tailMatrix (F := F) s d r hd (ρ i))

/-- On the reference staircase block the shifted tuple gives the full path
from `s` to `s + |tailU|`. -/
theorem wordEvalPm_tailMatrix_of_sameBlock (s d r : ℕ)
    (hd : s + (r + 2) / 2 ≤ d) (ρ : Equiv.Perm (Fin (r + 1)))
    (hblock : SameBlock (tailU r) 1 ρ) :
    Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ (tailMatrix s d r hd) =
      mu F (d + 1) ⟨s, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right s ((r + 2) / 2)) hd)⟩ ⟨s + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  let p : Fin (r + 1) → Fin (d + 1) := tailSrc s d r hd
  let q : Fin (r + 1) → Fin (d + 1) := tailTgt s d r hd
  have htrail : ∀ j : Fin (r + 1), ∀ hj : j.val + 1 < r + 1,
      q (ρ j) = p (ρ ⟨j.val + 1, hj⟩) := by
    intro j hj
    apply Fin.ext
    have hstep := unitTrailNat_of_sameBlock hblock j hj
    exact congrArg (fun x : ℕ => s + x) hstep
  rw [show Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ (tailMatrix s d r hd) =
    Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ
      (fun i => mu F (d + 1) (p i) (q i)) from rfl]
  rw [wordEvalPm_mu_trail F (Nat.succ_le_succ (Nat.zero_le r) : 1 ≤ r + 1) p q ρ, if_pos htrail]
  have hfirst : p (ρ ⟨0, Nat.zero_lt_succ r⟩) = ⟨s, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right s ((r + 2) / 2)) hd)⟩ := by
    apply Fin.ext
    have hzero : (ρ ⟨0, Nat.zero_lt_succ r⟩) = ρ 0 := by
      apply congrArg ρ
      apply Fin.ext
      rfl
    rw [hzero]
    have hkey := sameBlock_iff_blockKey.mp hblock
    have hk := congrFun hkey (ρ 0)
    change s + before (tailU r) 1 (ρ 0) = s
    rw [hk, before_first]
    exact Nat.add_zero s
  have hlast : q (ρ ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.zero_lt_one⟩) =
      ⟨s + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
    apply Fin.ext
    have hkey := sameBlock_iff_blockKey.mp hblock
    have hk := congrFun hkey (ρ ⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.zero_lt_one⟩)
    have hlastFin : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_pos r) Nat.zero_lt_one⟩ : Fin (r + 1)) = Fin.last r := by
      apply Fin.ext
      simp only [Fin.val_last]
      exact Nat.add_sub_cancel r 1
    rw [hlastFin] at hk
    change s + after (tailU r) 1 (ρ (Fin.last r)) = s + (r + 2) / 2
    unfold after
    rw [hk]
    have ha := congrArg (fun x : ℕ => s + x) (after_last (tailU r) ρ)
    simpa only [after, card_tailU] using ha
  rw [hfirst, hlast]

/-- Outside the reference staircase block the shifted tuple vanishes. -/
theorem wordEvalPm_tailMatrix_of_not_sameBlock (s d r : ℕ)
    (hd : s + (r + 2) / 2 ≤ d) (ρ : Equiv.Perm (Fin (r + 1)))
    (hblock : ¬ SameBlock (tailU r) 1 ρ) :
    Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ (tailMatrix s d r hd) = 0 := by
  let p : Fin (r + 1) → Fin (d + 1) := tailSrc s d r hd
  let q : Fin (r + 1) → Fin (d + 1) := tailTgt s d r hd
  have htrail : ¬ (∀ j : Fin (r + 1), ∀ hj : j.val + 1 < r + 1,
      q (ρ j) = p (ρ ⟨j.val + 1, hj⟩)) := by
    intro h
    apply hblock
    apply sameBlock_of_unitTrailNat (tailU r) 1 ρ
    intro j hj
    have hval := congrArg Fin.val (h j hj)
    change s + after (tailU r) 1 (ρ j) =
      s + before (tailU r) 1 (ρ ⟨j.val + 1, hj⟩) at hval
    exact Nat.add_left_cancel hval
  rw [show Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ (tailMatrix s d r hd) =
    Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ
      (fun i => mu F (d + 1) (p i) (q i)) from rfl]
  rw [wordEvalPm_mu_trail F (Nat.succ_le_succ (Nat.zero_le r) : 1 ≤ r + 1) p q ρ, if_neg htrail]

/-- The rigid staircase has exactly one surviving permutation. -/
theorem wordEvalPm_tailMatrix (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d)
    (ρ : Equiv.Perm (Fin (r + 1))) :
    Zpd.PaperM2.wordEvalPm F (r + 1) (d + 1) ρ (tailMatrix s d r hd) =
      if ρ = 1 then
        mu F (d + 1) ⟨s, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right s ((r + 2) / 2)) hd)⟩ ⟨s + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ else 0 := by
  by_cases hρ : ρ = 1
  · subst ρ
    rw [if_pos rfl]
    exact wordEvalPm_tailMatrix_of_sameBlock s d r hd 1 (sameBlock_refl _ _)
  · rw [if_neg hρ]
    apply wordEvalPm_tailMatrix_of_not_sameBlock
    intro hblock
    have heq := baseForward_isolates (1 : Equiv.Perm (Fin (r + 1))) ρ hblock
    exact hρ heq

theorem zero_mem_tailU (r : ℕ) : (0 : Fin (r + 1)) ∈ tailU r := by
  change (0 : Fin (r + 1)) ∈ baseForward (1 : Equiv.Perm (Fin (r + 1)))
  apply mem_baseForward.mpr
  rfl

/-- Every staircase target is at least one step beyond its initial vertex. -/
theorem one_le_after_tailU (r : ℕ) (i : Fin (r + 1)) :
    1 ≤ after (tailU r) 1 i := by
  by_cases hi : i = 0
  · subst i
    have hstep : StaircasePencil.step (tailU r) (0 : Fin (r + 1)) = 1 := by
      unfold StaircasePencil.step
      rw [if_pos (zero_mem_tailU r)]
    unfold after
    rw [hstep]
    exact Nat.le_add_left 1 _
  · have hpos : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    have hlt : ((1 : Equiv.Perm (Fin (r + 1))).symm 0).val <
        ((1 : Equiv.Perm (Fin (r + 1))).symm i).val := by
      change 0 < i.val
      exact hpos
    have hmem : (0 : Fin (r + 1)) ∈ (tailU r).filter
        (fun u => ((1 : Equiv.Perm (Fin (r + 1))).symm u).val <
          ((1 : Equiv.Perm (Fin (r + 1))).symm i).val) := by
      exact Finset.mem_filter.mpr ⟨zero_mem_tailU r, hlt⟩
    have hb : 0 < before (tailU r) 1 i := by
      exact Finset.card_pos.mpr ⟨0, hmem⟩
    unfold after
    exact Nat.le_trans hb (Nat.le_add_right _ _)

/-- The P140 active tuple followed by the rigid staircase. -/
def joinTailMatrix (γ : F) (k d r : ℕ) (hd : k + 1 + (r + 2) / 2 ≤ d)
    (i : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  if i < 2 * (k + 2) then joinMatrix γ d i
  else tailNatMatrix (F := F) (k + 1) d r hd (i - 2 * (k + 2))

/-- Evaluation of the active-plus-tail tuple. -/
def joinTailEval (γ : F) (k d r : ℕ) (hd : k + 1 + (r + 2) / 2 ≤ d)
    (w : List ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  joinEval (joinTailMatrix γ k d r hd) w

theorem blockMatrix_splitTail_joinTail (γ : F) {k d r i : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) :
    blockMatrix (joinMatrix γ d) (tailNatMatrix (k + 1) d r hd)
      (splitTail (2 * (k + 2)) i) = joinTailMatrix γ k d r hd i := by
  by_cases hi : i < 2 * (k + 2)
  · simp [splitTail, blockMatrix, joinTailMatrix, hi]
  · simp [splitTail, blockMatrix, joinTailMatrix, hi]

theorem blockProd_splitTail_joinTail (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) {w : List ℕ} :
    blockProd (joinMatrix γ d) (tailNatMatrix (k + 1) d r hd)
      (w.map (splitTail (2 * (k + 2)))) = joinTailEval γ k d r hd w := by
  unfold blockProd joinTailEval joinEval
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact blockMatrix_splitTail_joinTail γ hd

/-- Every nonzero complete active-plus-tail word consists of a P140 allowed
active prefix followed by the unique rigid staircase word. -/
theorem exists_allowed_tail_of_joinTailEval_ne_zero (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) {w : List ℕ}
    (hw : Complete (2 * (k + 2) + (r + 1)) w)
    (hprod : joinTailEval γ k d r hd w ≠ 0) :
    ∃ P, Allowed k P ∧ w = P ++ tailWord (2 * (k + 2)) (r + 1) := by
  let b : ℕ → Fin (d + 1) := fun c => tailTgt (k + 1) d r hd (finOfNat (r + 1) c)
  have hOld : ∀ a, Sum.inl a ∈ w.map (splitTail (2 * (k + 2))) →
      ∀ c, Avoid (b c) (joinMatrix γ d a) := by
    intro a ha c
    have haBound := (mem_inl_splitTail ha).2
    let j : Fin (r + 1) := finOfNat (r + 1) c
    have hafter : 1 ≤ after (tailU r) 1 j := one_le_after_tailU r j
    have hv : b c = vtx d (k + 1 + after (tailU r) 1 j) := by
      apply Fin.ext
      change k + 1 + after (tailU r) 1 j =
        (vtx d (k + 1 + after (tailU r) 1 j)).val
      have hH : k + 1 + after (tailU r) 1 j < d + 1 :=
        (tailTgt (k + 1) d r hd j).isLt
      rw [vtx_eq_of_lt (j := k + 1 + after (tailU r) 1 j) hH]
    rw [hv]
    apply avoid_joinMatrix γ (h := k + 1 + after (tailU r) 1 j)
    · have hh : 2 ≤ k + 1 + after (tailU r) 1 j := by
        calc
          2 = 1 + 1 := rfl
          _ ≤ k + 1 + after (tailU r) 1 j :=
            Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le k)) hafter
      exact hh
    · exact Nat.le_of_lt_succ (tailTgt (k + 1) d r hd j).isLt
    · have hkH : k + 2 ≤ k + 1 + after (tailU r) 1 j := by
        calc
          k + 2 = k + 1 + 1 := rfl
          _ ≤ k + 1 + after (tailU r) 1 j := Nat.add_le_add_left hafter _
      have haH : a < 2 * (k + 1 + after (tailU r) 1 j) :=
        lt_of_lt_of_le haBound (Nat.mul_le_mul_left 2 hkH)
      exact haH
  have hNew : ∀ c, ColumnSupport (b c)
      (tailNatMatrix (F := F) (k + 1) d r hd c) := by
    intro c
    exact columnSupport_mu _ _
  have hblock : blockProd (joinMatrix γ d) (tailNatMatrix (k + 1) d r hd)
      (w.map (splitTail (2 * (k + 2)))) ≠ 0 := by
    rw [blockProd_splitTail_joinTail γ hd]
    exact hprod
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_of_columnSupport_family hOld hNew hblock
  rw [blockProd_splitTail_joinTail γ hd] at hproduct
  obtain ⟨hP, hN, hwEq⟩ := complete_splitTail hw hsplit
  have hdActive : k + 2 ≤ d := by
    have hr : 1 ≤ (r + 2) / 2 := by
      omega; done
    calc
      k + 2 = k + 1 + 1 := rfl
      _ ≤ k + 1 + (r + 2) / 2 := Nat.add_le_add_left hr _
      _ ≤ d := hd
  have hPprod : evalWord γ d P ≠ 0 := by
    intro hzero
    apply hprod
    rw [hproduct]
    change evalWord γ d P * tailEval (k + 1) d r hd N = 0
    rw [hzero, zero_mul]
  have hPallowed : Allowed k P := allowed_of_eval_ne_zero γ k hdActive hP hPprod
  have hNprod : tailEval (F := F) (k + 1) d r hd N ≠ 0 := by
    intro hzero
    apply hprod
    rw [hproduct]
    change (P.map (joinMatrix γ d)).prod * tailEval (k + 1) d r hd N = 0
    rw [hzero, mul_zero]
  obtain ⟨ρ, hρword⟩ := hN.exists_perm
  have hρ : ρ = 1 := by
    by_contra hne
    have heval := wordEvalPm_tailMatrix (F := F) (k + 1) d r hd ρ
    rw [if_neg hne] at heval
    apply hNprod
    rw [hρword, tailEval_ofFn, heval]
  subst ρ
  refine ⟨P, hPallowed, ?_⟩
  rw [hwEq, hρword, ofFn_one_values]
  rfl

/-- The identity and full-transposition endpoints with a fixed tail. -/
def idTail (k r : ℕ) : List ℕ :=
  idWord k ++ tailWord (2 * (k + 2)) (r + 1)

def fullTail (k r : ℕ) : List ℕ :=
  fullWord k ++ tailWord (2 * (k + 2)) (r + 1)

theorem idTail_eq_range (k r : ℕ) :
    idTail k r = List.range (2 * (k + 2) + (r + 1)) := by
  rw [List.range_add]
  unfold idTail tailWord
  rw [range_idWord]

theorem complete_idTail (k r : ℕ) :
    Complete (2 * (k + 2) + (r + 1)) (idTail k r) := by
  have h := complete_ofFn (1 : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))))
  rw [ofFn_one_values, ← idTail_eq_range] at h
  exact h

theorem wordPerm_idTail (k r : ℕ) :
    wordPerm (2 * (k + 2) + (r + 1)) (idTail k r) = 1 := by
  apply perm_eq_of_value_words
  rw [← wordPerm_spec (complete_idTail k r), idTail_eq_range, ← ofFn_one_values]

theorem tailWord_fresh {n r : ℕ} : ∀ x ∈ tailWord n r, n ≤ x := by
  intro x hx
  exact (mem_tailWord hx).1

theorem goodSwaps_pairProgram_tail {k N : ℕ} (hN : 2 * (k + 2) ≤ N) :
    GoodSwaps N (pairProgram k) :=
  goodSwaps_lift hN (goodSwaps_pairProgram k)

theorem swapWords_pairProgram_idTail (k r : ℕ) :
    swapWords (pairProgram k) (idTail k r) = fullTail k r := by
  unfold idTail fullTail
  rw [swapWords_append_fresh (goodSwaps_pairProgram k).1 tailWord_fresh,
    swapWords_pairProgram_id]

theorem complete_fullTail (k r : ℕ) :
    Complete (2 * (k + 2) + (r + 1)) (fullTail k r) := by
  rw [← swapWords_pairProgram_idTail]
  exact complete_swapWords (complete_idTail k r)
    (goodSwaps_pairProgram_tail (Nat.le_add_right _ _)).1

theorem wordPerm_fullTail (k r : ℕ) :
    letI : NeZero (2 * (k + 2) + (r + 1)) := ⟨Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos r))⟩
    wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) =
      ((pairProgram k).map (finSwapPair (2 * (k + 2) + (r + 1)))).prod := by
  letI : NeZero (2 * (k + 2) + (r + 1)) := ⟨Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos r))⟩
  have h := wordPerm_swapWords (complete_idTail k r)
    (goodSwaps_pairProgram_tail (Nat.le_add_right _ _)).1
  rw [swapWords_pairProgram_idTail, wordPerm_idTail, mul_one] at h
  exact h

/-- Disjointness of the canonical program is preserved by every larger
ambient permutation type. -/
theorem pairwise_pairProgram_tail {k N : ℕ} [NeZero N] (hN : 2 * (k + 2) ≤ N) :
    ((pairProgram k).map (finSwapPair N)).Pairwise Equiv.Perm.Disjoint := by
  apply List.pairwise_map.mpr
  apply List.pairwise_ofFn.mpr
  intro i j hij
  apply Equiv.Perm.disjoint_swap_swap
  apply (pairProgram_four_nodup i j hij).map_on
  intro x hx y hy heq
  have hxn : x < 2 * (k + 2) := by
    simp at hx
    have hbound : x < 2 * (k + 2) := by
      omega; done
    exact hbound
  have hyn : y < 2 * (k + 2) := by
    simp at hy
    have hbound : y < 2 * (k + 2) := by
      omega; done
    exact hbound
  have hxN : x < N := lt_of_lt_of_le hxn hN
  have hyN : y < N := lt_of_lt_of_le hyn hN
  by_contra hxy
  exact (finOfNat_ne hxN hyN hxy) heq

theorem transpositionRank_pairProgram_tail {k N : ℕ} [NeZero N]
    (hN : 2 * (k + 2) ≤ N) :
    Zpd.PaperM2.JoinDistance.transpositionRank
      ((pairProgram k).map (finSwapPair N)).prod = k + 2 := by
  rw [Zpd.PaperM2.JoinDistance.transpositionRank_listProd_eq_sum _
    (pairwise_pairProgram_tail hN)]
  have hsum := sum_transpositionRank_swapProgram (goodSwaps_pairProgram_tail hN)
  rw [hsum, pairProgram_length]

/-- The fixed tail does not change the exact endpoint distance. -/
theorem transpositionDistance_one_fullTail (k r : ℕ) :
    Zpd.PaperM2.JoinDistance.transpositionDistance
      (1 : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))))
      (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) = k + 2 := by
  letI : NeZero (2 * (k + 2) + (r + 1)) := ⟨Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos r))⟩
  unfold Zpd.PaperM2.JoinDistance.transpositionDistance
  rw [wordPerm_fullTail]
  simp only [mul_one, inv_one]
  exact transpositionRank_pairProgram_tail (Nat.le_add_right _ _)

/-- Both strict-lens programs lift to a word with a fixed tail. -/
theorem strict_lens_of_allowed_tail {k r : ℕ} {P : List ℕ}
    (hP : Allowed k P) {w : List ℕ}
    (hw : Complete (2 * (k + 2) + (r + 1)) w)
    (hwEq : w = P ++ tailWord (2 * (k + 2)) (r + 1))
    (hid : w ≠ idTail k r) (hfull : w ≠ fullTail k r) :
    Zpd.PaperM2.JoinDistance.transpositionDistance
        (wordPerm (2 * (k + 2) + (r + 1)) w) 1 < k + 2 ∧
      Zpd.PaperM2.JoinDistance.transpositionDistance
        (wordPerm (2 * (k + 2) + (r + 1)) w)
        (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) < k + 2 := by
  letI : NeZero (2 * (k + 2) + (r + 1)) := ⟨Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos r))⟩
  have hPid : P ≠ idWord k := by
    intro heq
    apply hid
    rw [hwEq, heq]
    rfl
  have hPfull : P ≠ fullWord k := by
    intro heq
    apply hfull
    rw [hwEq, heq]
    rfl
  obtain ⟨ps, hps, hgood, hlen, hlt⟩ := exists_swaps_to_id hP
  have hgoodN := goodSwaps_lift (Nat.le_add_right (2 * (k + 2)) (r + 1)) hgood
  have hswapId : swapWords ps w = idTail k r := by
    rw [hwEq, swapWords_append_fresh hgood.1 tailWord_fresh, hps]
    rfl
  have hdistId := transpositionDistance_wordPerm_swapWords hw hgoodN.1 hgoodN.2
  rw [hswapId, wordPerm_idTail] at hdistId
  have hleft : Zpd.PaperM2.JoinDistance.transpositionDistance
      (wordPerm (2 * (k + 2) + (r + 1)) w) 1 < k + 2 :=
    lt_of_le_of_lt hdistId (hlt hPfull)
  obtain ⟨qs, hqs, hqgood, hqlen, hqlt⟩ := exists_swaps_to_full hP
  have hqgoodN := goodSwaps_lift (Nat.le_add_right (2 * (k + 2)) (r + 1)) hqgood
  have hswapFull : swapWords qs w = fullTail k r := by
    rw [hwEq, swapWords_append_fresh hqgood.1 tailWord_fresh, hqs]
    rfl
  have hdistFull := transpositionDistance_wordPerm_swapWords hw hqgoodN.1 hqgoodN.2
  rw [hswapFull] at hdistFull
  have hright : Zpd.PaperM2.JoinDistance.transpositionDistance
      (wordPerm (2 * (k + 2) + (r + 1)) w)
      (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) < k + 2 :=
    lt_of_le_of_lt hdistFull (hqlt hPid)
  exact ⟨hleft, hright⟩

theorem joinTailEval_ofFn (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d)
    (σ : Equiv.Perm (Fin (2 * (k + 2) + (r + 1)))) :
    joinTailEval γ k d r hd (List.ofFn (fun i => (σ i).val)) =
      Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) σ
        (fun i => joinTailMatrix γ k d r hd i.val) := by
  unfold joinTailEval joinEval Zpd.PaperM2.wordEvalPm
  rw [← List.ofFn_comp']
  exact listProd_ofFn_eq_wordProd (2 * (k + 2) + (r + 1))
    (fun i => joinTailMatrix γ k d r hd (σ i).val)

/-- Permutation form of the strict-lens consequence with a fixed tail. -/
theorem strict_lens_of_joinTailEval_ne_zero (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d)
    (σ : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))))
    (hprod : Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) σ
      (fun i => joinTailMatrix γ k d r hd i.val) ≠ 0)
    (hid : σ ≠ 1)
    (hfull : σ ≠ wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) :
    Zpd.PaperM2.JoinDistance.transpositionDistance σ 1 < k + 2 ∧
      Zpd.PaperM2.JoinDistance.transpositionDistance σ
        (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) < k + 2 := by
  let w := List.ofFn (fun i => (σ i).val)
  have hw : Complete (2 * (k + 2) + (r + 1)) w := complete_ofFn σ
  have hprod' : joinTailEval γ k d r hd w ≠ 0 := by
    rw [joinTailEval_ofFn]
    exact hprod
  obtain ⟨P, hP, hwEq⟩ := exists_allowed_tail_of_joinTailEval_ne_zero γ hd hw hprod'
  have hwId : w ≠ idTail k r := by
    intro heq
    apply hid
    have hp := wordPerm_ofFn σ
    change wordPerm (2 * (k + 2) + (r + 1)) w = σ at hp
    rw [heq, wordPerm_idTail] at hp
    exact hp.symm
  have hwFull : w ≠ fullTail k r := by
    intro heq
    apply hfull
    have hp := wordPerm_ofFn σ
    change wordPerm (2 * (k + 2) + (r + 1)) w = σ at hp
    rw [heq] at hp
    exact hp.symm
  have hlens := strict_lens_of_allowed_tail hP hw hwEq hwId hwFull
  rw [wordPerm_ofFn] at hlens
  exact hlens

/-- The canonical word evaluates to the whole shifted staircase. -/
theorem tailEval_range (s d r : ℕ) (hd : s + (r + 2) / 2 ≤ d) :
    tailEval (F := F) s d r hd (List.range (r + 1)) =
      mu F (d + 1) ⟨s, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right s ((r + 2) / 2)) hd)⟩ ⟨s + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  rw [← ofFn_one_values, tailEval_ofFn, wordEvalPm_tailMatrix, if_pos rfl]

/-- Active and tail factors split at the canonical tail boundary. -/
theorem joinTailEval_append (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) {P : List ℕ}
    (hP : Complete (2 * (k + 2)) P) :
    joinTailEval γ k d r hd (P ++ tailWord (2 * (k + 2)) (r + 1)) =
      evalWord γ d P * tailEval (k + 1) d r hd (List.range (r + 1)) := by
  unfold joinTailEval joinEval evalWord tailEval tailWord
  rw [List.map_append, List.prod_append, List.map_map]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    have hin := (hP.2 i).mp hi
    simp [joinTailMatrix, hin]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    have hir : i < r + 1 := List.mem_range.mp hi
    have hn : ¬ 2 * (k + 2) + i < 2 * (k + 2) :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp [joinTailMatrix, hn]

/-- Identity endpoint evaluation with a fixed tail. -/
theorem joinTailEval_idTail (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) :
    joinTailEval γ k d r hd (idTail k r) =
      γ • mu F (d + 1) (vtx d 0) ⟨k + 1 + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  have hdActive : k + 2 ≤ d := by
    have hr : 1 ≤ (r + 2) / 2 := by
      omega; done
    calc
      k + 2 = k + 1 + 1 := rfl
      _ ≤ k + 1 + (r + 2) / 2 := Nat.add_le_add_left hr _
      _ ≤ d := hd
  have hstart : vtx d (k + 1) = ⟨k + 1, Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_add_right (k + 1) ((r + 2) / 2)) hd)⟩ :=
    vtx_eq_of_lt (Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_add_right (k + 1) ((r + 2) / 2)) hd))
  unfold idTail
  rw [joinTailEval_append γ hd (complete_idWord k), evalWord_id γ k hdActive,
    tailEval_range, hstart, Matrix.smul_mul, mu_mul, if_pos rfl]

/-- Full-transposition endpoint evaluation with a fixed tail. -/
theorem joinTailEval_fullTail (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) :
    joinTailEval γ k d r hd (fullTail k r) =
      mu F (d + 1) (vtx d 0) ⟨k + 1 + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  have hdActive : k + 2 ≤ d := by
    have hr : 1 ≤ (r + 2) / 2 := by
      omega; done
    calc
      k + 2 = k + 1 + 1 := rfl
      _ ≤ k + 1 + (r + 2) / 2 := Nat.add_le_add_left hr _
      _ ≤ d := hd
  have hstart : vtx d (k + 1) = ⟨k + 1, Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_add_right (k + 1) ((r + 2) / 2)) hd)⟩ :=
    vtx_eq_of_lt (Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_add_right (k + 1) ((r + 2) / 2)) hd))
  unfold fullTail
  rw [joinTailEval_append γ hd (complete_fullWord k), evalWord_full γ k hdActive,
    tailEval_range, hstart, mu_mul, if_pos rfl]

/-- Evaluation of a complete word agrees with its permutation. -/
theorem wordEval_joinTail_wordPerm (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) {w : List ℕ}
    (hw : Complete (2 * (k + 2) + (r + 1)) w) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1)
      (wordPerm (2 * (k + 2) + (r + 1)) w)
      (fun i => joinTailMatrix γ k d r hd i.val) = joinTailEval γ k d r hd w := by
  have h := joinTailEval_ofFn γ hd (wordPerm (2 * (k + 2) + (r + 1)) w)
  rw [← wordPerm_spec hw] at h
  exact h.symm

theorem wordEval_idTail (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) 1
      (fun i => joinTailMatrix γ k d r hd i.val) =
      γ • mu F (d + 1) (vtx d 0) ⟨k + 1 + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  rw [← wordPerm_idTail k r]
  exact (wordEval_joinTail_wordPerm γ hd (complete_idTail k r)).trans
    (joinTailEval_idTail γ hd)

theorem wordEval_fullTail (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1)
      (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r))
      (fun i => joinTailMatrix γ k d r hd i.val) =
      mu F (d + 1) (vtx d 0) ⟨k + 1 + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  exact (wordEval_joinTail_wordPerm γ hd (complete_fullTail k r)).trans
    (joinTailEval_fullTail γ hd)

theorem one_ne_fullTail (k r : ℕ) :
    (1 : Equiv.Perm (Fin (2 * (k + 2) + (r + 1)))) ≠
      wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) := by
  have hdist := transpositionDistance_one_fullTail k r
  intro h
  rw [← h, Zpd.PaperM2.JoinDistance.transpositionDistance_self] at hdist
  have hk : 0 ≠ k + 2 := (Nat.succ_pos (k + 1)).ne
  exact hk hdist

/-- If all nonendpoint terms vanish, the whole evaluation is the displayed
scalar matrix unit. -/
theorem evalPm_eq_endpoint_of_extra_tail (γ : F) {k d r : ℕ}
    (hd : k + 1 + (r + 2) / 2 ≤ d)
    (δ : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))) → F)
    (hzero : ∀ η, η ≠ 1 →
      η ≠ wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) →
      δ η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val) = 0) :
    Zpd.PaperM2.evalPm F (2 * (k + 2) + (r + 1)) (d + 1) δ
        (fun i => joinTailMatrix γ k d r hd i.val) =
      (δ 1 * γ + δ (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r))) •
        mu F (d + 1) (vtx d 0) ⟨k + 1 + (r + 2) / 2, Nat.lt_succ_of_le hd⟩ := by
  have hsum : (∑ η, δ η • Zpd.PaperM2.wordEvalPm F
      (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val)) =
      δ 1 • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) 1
          (fun i => joinTailMatrix γ k d r hd i.val) +
        δ (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) •
          Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1)
            (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r))
            (fun i => joinTailMatrix γ k d r hd i.val) := by
    have hsub : ({1, wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)} :
        Finset (Equiv.Perm (Fin (2 * (k + 2) + (r + 1))))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have htwo := Finset.sum_subset hsub (fun η _hηuniv hηpair => by
      have hη1 : η ≠ 1 := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_self 1
          {wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)})
      have hητ : η ≠ wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hzero η hη1 hητ)
    rw [Finset.sum_pair (one_ne_fullTail k r)] at htwo
    exact htwo.symm
  unfold Zpd.PaperM2.evalPm
  rw [hsum, wordEval_idTail γ hd, wordEval_fullTail γ hd,
    smul_smul, add_smul]

/-- **All-transposition minimal-pair exclusion with an arbitrary fixed tail.**
The source-range dimension budget is sufficient for the rigid staircase. -/
theorem false_of_minimal_scalar_pair_allTranspositions_fixedTail
    {k d r : ℕ} (hd : k + 1 + (r + 2) / 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))) → F)
    (hσ : α 1 ≠ 0)
    (hτ : α (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) ≠ 0)
    (hst : lam 1 ≠ lam (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)))
    (hmin : ∀ π₁ π₂, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2) + (r + 1)) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2) + (r + 1)) (d + 1) β) : False := by
  let γ : F := -(α (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) / α 1)
  have hcoef : ∀ η, η ≠ 1 →
      η ≠ wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) →
      Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val) ≠ 0 → α η = 0 := by
    intro η hη1 hητ hEval
    have hlens := strict_lens_of_joinTailEval_ne_zero γ hd η hEval hη1 hητ
    exact Zpd.PaperM2.TranspositionSync.eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
      α lam (fun σ τ => Zpd.PaperM2.JoinDistance.transpositionDistance σ τ)
      hmin hσ hτ hst hlens.1 hlens.2
  have hzeroα : ∀ η, η ≠ 1 →
      η ≠ wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) →
      α η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val) = 0 := by
    intro η hη1 hητ
    by_cases hEval : Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val) = 0
    · rw [hEval, smul_zero]
    · rw [hcoef η hη1 hητ hEval, zero_smul]
  have hzeroβ : ∀ η, η ≠ 1 →
      η ≠ wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r) →
      β η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val) = 0 := by
    intro η hη1 hητ
    by_cases hEval : Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + (r + 1)) (d + 1) η
        (fun i => joinTailMatrix γ k d r hd i.val) = 0
    · rw [hEval, smul_zero]
    · rw [hβ η, hcoef η hη1 hητ hEval, mul_zero, zero_smul]
  have hscalarα : α 1 * γ +
      α (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) = 0 := by
    dsimp [γ]
    field_simp [hσ]
    ring
  have hαzero : Zpd.PaperM2.evalPm F (2 * (k + 2) + (r + 1)) (d + 1) α
      (fun i => joinTailMatrix γ k d r hd i.val) = 0 := by
    rw [evalPm_eq_endpoint_of_extra_tail γ hd α hzeroα, hscalarα, zero_smul]
  have hβzero : Zpd.PaperM2.evalPm F (2 * (k + 2) + (r + 1)) (d + 1) β
      (fun i => joinTailMatrix γ k d r hd i.val) = 0 := hZ hαzero
  rw [evalPm_eq_endpoint_of_extra_tail γ hd β hzeroβ] at hβzero
  have hscalarβ : β 1 * γ +
      β (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) = 0 :=
    smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r))] at hscalarβ
  have hfactor : (lam 1 -
      lam (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r))) *
      (α 1 * γ) = 0 := by
    linear_combination hscalarβ -
      lam (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) * hscalarα
  have hαγ : α 1 * γ ≠ 0 := by
    intro hzero
    have hzeroτ : α (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) = 0 := by
      rw [hzero, zero_add] at hscalarα
      exact hscalarα
    exact hτ hzeroτ
  have hdiff : lam 1 -
      lam (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact hst (sub_eq_zero.mp hdiff)

/-- The original source-range inequality supplies the staircase dimension. -/
theorem tail_dimension_of_source_range {k d r : ℕ}
    (hsource : 2 * (k + 2) + (r + 1) < 2 * (d + 1) - 3) :
    k + 1 + (r + 2) / 2 ≤ d := by
  have hdim : k + 1 + (r + 2) / 2 ≤ d := by
    omega; done
  exact hdim

/-- Source-range form of fixed-tail all-transposition exclusion. -/
theorem false_of_minimal_scalar_pair_allTranspositions_fixedTail_sourceRange
    {k d r : ℕ} (hsource : 2 * (k + 2) + (r + 1) < 2 * (d + 1) - 3)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2) + (r + 1))) → F)
    (hσ : α 1 ≠ 0)
    (hτ : α (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)) ≠ 0)
    (hst : lam 1 ≠ lam (wordPerm (2 * (k + 2) + (r + 1)) (fullTail k r)))
    (hmin : ∀ π₁ π₂, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2) + (r + 1)) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2) + (r + 1)) (d + 1) β) : False := by
  exact false_of_minimal_scalar_pair_allTranspositions_fixedTail
    (tail_dimension_of_source_range hsource) α β lam hσ hτ hst hmin hβ hZ

end

end Zpd.PaperM2.SourceTranspositionJoin
