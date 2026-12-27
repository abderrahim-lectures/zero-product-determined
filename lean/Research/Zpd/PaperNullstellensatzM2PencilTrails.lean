import Research.Zpd.PaperNullstellensatzM2StaircaseBlocks

/-!
# Matrix-unit trails are precisely staircase blocks

For the matrix-unit tuple attached to `U` and `σ`, a permutation word `τ`
has a nonzero contiguous trail exactly when `τ` has the same ordered-gap
key as `σ`.  Adjacent trail equations determine all gap ranks up to one
additive constant; the bound at the last vertex forces that constant to be
zero.  This is the combinatorial core of the staircase pencil evaluation.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- Adjacent compatibility of the matrix units assigned by `σ`, read along
the word `τ`.  Only natural-number vertex values are used here. -/
def UnitTrailNat (U : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ j : Fin m, ∀ hj : j.val + 1 < m,
    after U σ (τ j) = before U σ (τ ⟨j.val + 1, hj⟩)

/-- Equal staircase keys give every adjacent matrix-unit compatibility. -/
lemma unitTrailNat_of_sameBlock {U : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (h : SameBlock U σ τ) : UnitTrailNat U σ τ := by
  intro j hj
  have hkey := (sameBlock_iff_blockKey.mp h)
  have hcur := congrFun hkey (τ j)
  have hnext := congrFun hkey (τ ⟨j.val + 1, hj⟩)
  unfold after
  rw [hcur, hnext]
  exact (before_next U τ j hj).symm

/-- An adjacent trail for the tuple assigned by `σ` forces `τ` into the same
staircase block.  The proof is for positive word length; the induction records
the initial rank as a constant and the last-vertex bound shows it vanishes. -/
lemma sameBlock_of_unitTrailNat {m : ℕ} (U : Finset (Fin (m + 1)))
    (σ τ : Equiv.Perm (Fin (m + 1))) (h : UnitTrailNat U σ τ) :
    SameBlock U σ τ := by
  let c : ℕ := before U σ (τ 0)
  have hpos : ∀ j : Fin (m + 1),
      before U σ (τ j) = before U τ (τ j) + c := by
    intro j
    induction j using Fin.induction with
    | zero =>
        rw [before_first U τ]
        simp only [c, Nat.zero_add]
    | succ j ih =>
        have hj : j.castSucc.val + 1 < m + 1 := by
          change j.val + 1 < m + 1
          exact Nat.succ_lt_succ j.isLt
        have hnext : (⟨j.castSucc.val + 1, hj⟩ : Fin (m + 1)) = j.succ := by
          apply Fin.ext
          rfl
        have hstep := h j.castSucc hj
        have hτstep := before_next U τ j.castSucc hj
        rw [hnext] at hstep hτstep
        unfold after at hstep
        rw [ih] at hstep
        dsimp only [c]
        linarith
  have hlast := hpos (Fin.last m)
  have hτlast := after_last U τ
  have hσbound := after_le_card U σ (τ (Fin.last m))
  unfold after at hτlast hσbound
  have hc : c = 0 := by
    dsimp only [c] at hlast ⊢
    linarith
  rw [sameBlock_iff_blockKey]
  funext i
  let j : Fin (m + 1) := τ.symm i
  have hi : τ j = i := Equiv.apply_symm_apply τ i
  rw [← hi]
  have hj := hpos j
  simpa only [hc, Nat.add_zero] using hj

/-- Vertex zero in the matrix dimension, available because `|U| < d`. -/
def zeroIdx (U : Finset (Fin m)) (hs : U.card < d) : Fin d :=
  ⟨0, lt_of_le_of_lt (Nat.zero_le U.card) hs⟩

/-- The final staircase vertex `|U|` in the matrix dimension. -/
def cardIdx (U : Finset (Fin m)) (hs : U.card < d) : Fin d :=
  ⟨U.card, hs⟩

/-- Evaluating the matrix-unit tuple attached to `σ` on a word `τ` gives the
single matrix unit `E_{0,|U|}` on the staircase block of `σ`, and zero on
every other word. -/
lemma wordEval_unitPoint {m : ℕ} (U : Finset (Fin (m + 1)))
    (σ τ : Equiv.Perm (Fin (m + 1))) (hs : U.card < d) :
    wordEvalPm F (m + 1) d τ (unitPoint F U σ hs) =
      if SameBlock U σ τ then mu F d (zeroIdx U hs) (cardIdx U hs) else 0 := by
  classical
  let p : Fin (m + 1) → Fin d := srcIdx U σ hs
  let q : Fin (m + 1) → Fin d := tgtIdx U σ hs
  have htrail_iff : (
      ∀ j : Fin (m + 1), ∀ hj : j.val + 1 < m + 1,
        q (τ j) = p (τ ⟨j.val + 1, hj⟩)) ↔ SameBlock U σ τ := by
    constructor
    · intro htrail
      apply sameBlock_of_unitTrailNat U σ τ
      intro j hj
      exact congrArg Fin.val (htrail j hj)
    · intro hblock j hj
      apply Fin.ext
      exact unitTrailNat_of_sameBlock hblock j hj
  rw [show wordEvalPm F (m + 1) d τ (unitPoint F U σ hs) =
      wordEvalPm F (m + 1) d τ (fun i => mu F d (p i) (q i)) from rfl]
  rw [wordEvalPm_mu_trail F (by linarith : 1 ≤ m + 1) p q τ]
  by_cases hblock : SameBlock U σ τ
  · have htrail := htrail_iff.mpr hblock
    rw [if_pos htrail, if_pos hblock]
    have hkey := sameBlock_iff_blockKey.mp hblock
    have hfirst : p (τ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (by linarith : 1 ≤ m + 1)⟩) =
        zeroIdx U hs := by
      apply Fin.ext
      have hzero : (τ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (by linarith : 1 ≤ m + 1)⟩) = τ 0 := by
        apply Fin.ext
        rfl
      rw [hzero]
      have hk := congrFun hkey (τ 0)
      change before U σ (τ 0) = 0
      rw [hk, before_first U τ]
    have hlastIdx : (⟨m + 1 - 1, Nat.sub_lt (by linarith : 1 ≤ m + 1) Nat.zero_lt_one⟩ : Fin (m + 1)) =
        Fin.last m := by
      apply Fin.ext
      simp only [Fin.val_last]
      exact Nat.add_sub_cancel m 1
    have hlast : q (τ ⟨m + 1 - 1, Nat.sub_lt (by linarith : 1 ≤ m + 1) Nat.zero_lt_one⟩) =
        cardIdx U hs := by
      rw [hlastIdx]
      apply Fin.ext
      have hk := congrFun hkey (τ (Fin.last m))
      change after U σ (τ (Fin.last m)) = U.card
      unfold after
      rw [hk]
      simpa only [after] using after_last U τ
    rw [hfirst, hlast]
  · have htrail : ¬ (∀ j : Fin (m + 1), ∀ hj : j.val + 1 < m + 1,
        q (τ j) = p (τ ⟨j.val + 1, hj⟩)) := by
      intro h
      exact hblock (htrail_iff.mp h)
    rw [if_neg htrail, if_neg hblock]

end

end Zpd.PaperM2.StaircasePencil
