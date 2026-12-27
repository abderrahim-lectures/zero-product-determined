import Research.Zpd.PaperNullstellensatzM2StaircaseBlocks

/-!
# Rank trails for arbitrary staircase parameters

A choice of one coordinate per label assigns a natural-number rank to each
label.  Adjacent matrix-unit compatibility says that the rank increases by
`step U` along the word.  Such a rank trail is necessarily the ordered-gap
function `before U τ`, up to an initial constant; the final rank bound forces
that constant to vanish.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The coordinate indexed by the ordered-gap rank of a label. -/
def rankIdx (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    Fin (U.card + 1) :=
  ⟨before U σ i, Nat.lt_succ_of_le (before_le_card U σ i)⟩

@[simp] lemma rankIdx_val (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (rankIdx U σ i).val = before U σ i := rfl

/-- Adjacent rank compatibility along `τ`. -/
def RankTrail (U : Finset (Fin m)) (r : Fin m → Fin (U.card + 1))
    (τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ j : Fin m, ∀ hj : j.val + 1 < m,
    (r (τ j)).val + step U (τ j) = (r (τ ⟨j.val + 1, hj⟩)).val

/-- The target vertex of any nonzero selected unit is at most `|U|`. -/
lemma rank_add_step_le (U : Finset (Fin m)) (r : Fin m → Fin (U.card + 1))
    (hr : ∀ i : Fin m, i ∈ U → (r i).val < U.card) (i : Fin m) :
    (r i).val + step U i ≤ U.card := by
  by_cases hi : i ∈ U
  · have hri := hr i hi
    simp only [step, if_pos hi]
    linarith
  · have hri := (r i).isLt
    simp only [step, if_neg hi, Nat.add_zero]
    linarith

/-- A rank trail on a positive-length word equals the ordered-gap ranks. -/
lemma rank_eq_before_of_rankTrail {m : ℕ} (U : Finset (Fin (m + 1)))
    (r : Fin (m + 1) → Fin (U.card + 1))
    (hr : ∀ i : Fin (m + 1), i ∈ U → (r i).val < U.card)
    (τ : Equiv.Perm (Fin (m + 1))) (h : RankTrail U r τ) :
    ∀ j : Fin (m + 1), (r (τ j)).val = before U τ (τ j) := by
  let c : ℕ := (r (τ 0)).val
  have hpos : ∀ j : Fin (m + 1),
      (r (τ j)).val = before U τ (τ j) + c := by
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
        rw [ih] at hstep
        dsimp only [c]
        linarith
  have hlast := hpos (Fin.last m)
  have hτlast := after_last U τ
  have hbound := rank_add_step_le U r hr (τ (Fin.last m))
  unfold after at hτlast
  have hc : c = 0 := by
    dsimp only [c] at hlast ⊢
    linarith
  intro j
  have hj := hpos j
  simpa only [hc, Nat.add_zero] using hj

/-- Ordered-gap ranks satisfy every adjacent rank-trail equation. -/
lemma rankTrail_of_eq_before (U : Finset (Fin m)) (r : Fin m → Fin (U.card + 1))
    (τ : Equiv.Perm (Fin m))
    (h : ∀ j : Fin m, (r (τ j)).val = before U τ (τ j)) : RankTrail U r τ := by
  intro j hj
  have hcur := h j
  have hnext := h (⟨j.val + 1, hj⟩ : Fin m)
  rw [hcur, hnext]
  exact (before_next U τ j hj).symm

end

end Zpd.PaperM2.StaircasePencil
