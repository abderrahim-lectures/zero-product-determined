import Research.Zpd.AffineRankMonomialS2Reduction

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace ZpdAffineRank
namespace Monomial

open ZpdAffineRank.MonomialS2

lemma topRightMat_block_zero (M : Mat52 F2) (i j : Fin 7)
    (h : ¬ (i.val < 5 ∧ 5 ≤ j.val)) : topRightMat M i j = 0 := by
  unfold topRightMat
  rw [dif_neg h]

lemma topRightMat_topLeft_zero (M : Mat52 F2) (i j : Fin 5) :
    topRightMat M (fin5to7 i) (fin5to7 j) = 0 := by
  apply topRightMat_block_zero
  intro h
  have hj : (fin5to7 j).val < 5 := by simpa only [fin5to7_val] using j.isLt
  exact Nat.not_le_of_gt hj h.2

lemma topRightMat_bottomLeft_zero (M : Mat52 F2) (i : Fin 2) (j : Fin 5) :
    topRightMat M (fin2to7 i) (fin5to7 j) = 0 := by
  apply topRightMat_block_zero
  intro h
  have hi : 5 ≤ (fin2to7 i).val := by simp only [fin2to7_val]; exact Nat.le_add_left 5 i.val
  have hlt : (fin2to7 i).val < 5 := h.1
  exact Nat.not_lt_of_le hi hlt

lemma topRightMat_bottomRight_zero (M : Mat52 F2) (i j : Fin 2) :
    topRightMat M (fin2to7 i) (fin2to7 j) = 0 := by
  apply topRightMat_block_zero
  intro h
  have hi : 5 ≤ (fin2to7 i).val := by simp only [fin2to7_val]; exact Nat.le_add_left 5 i.val
  exact Nat.not_lt_of_le hi h.1

lemma bottomLeftMat_block_zero (N : Mat25 F2) (i j : Fin 7)
    (h : ¬ (5 ≤ i.val ∧ j.val < 5)) : bottomLeftMat N i j = 0 := by
  unfold bottomLeftMat
  rw [dif_neg h]

lemma bottomLeftMat_topLeft_zero (N : Mat25 F2) (i j : Fin 5) :
    bottomLeftMat N (fin5to7 i) (fin5to7 j) = 0 := by
  apply bottomLeftMat_block_zero
  intro h
  have hi : (fin5to7 i).val < 5 := by simpa only [fin5to7_val] using i.isLt
  exact Nat.not_le_of_gt hi h.1

lemma bottomLeftMat_eval (N : Mat25 F2) (i : Fin 2) (j : Fin 5) :
    bottomLeftMat N (fin2to7 i) (fin5to7 j) = N i j := by
  unfold bottomLeftMat
  have h : 5 ≤ (fin2to7 i).val ∧ (fin5to7 j).val < 5 := by
    simp only [fin2to7_val, fin5to7_val]
    exact ⟨Nat.le_add_left 5 i.val, j.isLt⟩
  rw [dif_pos h]
  rfl

lemma bottomLeftMat_bottomRight_zero (N : Mat25 F2) (i j : Fin 2) :
    bottomLeftMat N (fin2to7 i) (fin2to7 j) = 0 := by
  apply bottomLeftMat_block_zero
  intro h
  have hj : 5 ≤ (fin2to7 j).val := by simp only [fin2to7_val]; exact Nat.le_add_left 5 j.val
  exact Nat.not_lt_of_le hj h.2

/-- Top-right entries of an element of `borderU`. -/
def topRightOfBorder (B : borderU F2) : Mat52 F2 :=
  fun i j => B.1 (fin5to7 i) (fin2to7 j)

/-- Bottom-left entries of an element of `borderU`. -/
def bottomLeftOfBorder (B : borderU F2) : Mat25 F2 :=
  fun i j => B.1 (fin2to7 i) (fin5to7 j)

/-- Bottom-right entries of an element of `borderU`. -/
def bottomRightOfBorder (B : borderU F2) : Mat2 F2 :=
  fun i j => B.1 (fin2to7 i) (fin2to7 j)

end Monomial
end ZpdAffineRank
