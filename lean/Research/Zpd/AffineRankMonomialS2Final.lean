import Research.Zpd.AffineRankMonomialS2Reduction
import Research.Zpd.AffineRankMonomialS2BlockAux
import Research.Zpd.AffineRankMonomialS2Degenerate

/-!
# Closure of `StratumExclusion 2`

Integrates m1's degenerate-block theorem
`ZpdAffineRank.MonomialDeg.monomial_s2_degenerate` with the reduction and
transpose-symmetry layer of `S2Reduction`, yielding `StratumExclusion 2`
in the actual `Mat7`/`Vmon`/`borderRank` definitions.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace ZpdAffineRank
namespace Monomial

open ZpdAffineRank.MonomialS2

lemma topRightMat_eq_blockMat (A : Mat52 F2) :
    topRightMat A = blockMat 0 A 0 0 := by
  funext i j
  by_cases hi : i.val < 5
  · let i5 : Fin 5 := ⟨i.val, hi⟩
    have hie : i = fin5to7 i5 := Fin.ext rfl
    by_cases hj : j.val < 5
    · let j5 : Fin 5 := ⟨j.val, hj⟩
      have hje : j = fin5to7 j5 := Fin.ext rfl
      rw [hie, hje, topRightMat_topLeft_zero, blockMat_apply_11]
      rfl
    · let j2 : Fin 2 := fin2Of7 j hj
      have hje : j = fin2to7 j2 := eq_fin2to7_of_not_lt hj
      rw [hie, hje, topRightMat_eval, blockMat_apply_12]
  · let i2 : Fin 2 := fin2Of7 i hi
    have hie : i = fin2to7 i2 := eq_fin2to7_of_not_lt hi
    by_cases hj : j.val < 5
    · let j5 : Fin 5 := ⟨j.val, hj⟩
      have hje : j = fin5to7 j5 := Fin.ext rfl
      rw [hie, hje, topRightMat_bottomLeft_zero, blockMat_apply_21]
      rfl
    · let j2 : Fin 2 := fin2Of7 j hj
      have hje : j = fin2to7 j2 := eq_fin2to7_of_not_lt hj
      rw [hie, hje, topRightMat_bottomRight_zero, blockMat_apply_22]
      rfl

lemma bottomLeftMat_eq_blockMat (B : Mat25 F2) :
    bottomLeftMat B = blockMat 0 0 B 0 := by
  funext i j
  by_cases hi : i.val < 5
  · let i5 : Fin 5 := ⟨i.val, hi⟩
    have hie : i = fin5to7 i5 := Fin.ext rfl
    by_cases hj : j.val < 5
    · let j5 : Fin 5 := ⟨j.val, hj⟩
      have hje : j = fin5to7 j5 := Fin.ext rfl
      rw [hie, hje, bottomLeftMat_topLeft_zero, blockMat_apply_11]
      rfl
    · let j2 : Fin 2 := fin2Of7 j hj
      have hje : j = fin2to7 j2 := eq_fin2to7_of_not_lt hj
      rw [hie, hje, bottomLeftMat_block_zero, blockMat_apply_12]
      · rfl
      · intro h; exact Nat.not_le_of_gt (by simpa only [fin5to7_val] using i5.isLt) h.1
  · let i2 : Fin 2 := fin2Of7 i hi
    have hie : i = fin2to7 i2 := eq_fin2to7_of_not_lt hi
    by_cases hj : j.val < 5
    · let j5 : Fin 5 := ⟨j.val, hj⟩
      have hje : j = fin5to7 j5 := Fin.ext rfl
      rw [hie, hje, bottomLeftMat_eval, blockMat_apply_21]
    · let j2 : Fin 2 := fin2Of7 j hj
      have hje : j = fin2to7 j2 := eq_fin2to7_of_not_lt hj
      rw [hie, hje, bottomLeftMat_bottomRight_zero, blockMat_apply_22]
      rfl

lemma embAInV_eq_border_topRight (A : Mat52 F2) :
    embAInV F2 A = borderInVmon (topRightBorderLin A) := by
  apply Subtype.ext
  change blockMat 0 A 0 0 = topRightMat A
  rw [topRightMat_eq_blockMat A]

lemma embBInV_eq_border_bottomLeft (B : Mat25 F2) :
    embBInV F2 B = borderInVmon (bottomLeftBorderLin B) := by
  apply Subtype.ext
  change blockMat 0 0 B 0 = bottomLeftMat B
  rw [bottomLeftMat_eq_blockMat B]

/-- The doubly-degenerate fibre criterion, proved by m1's theorem. -/
theorem s2BothDegenerateCriterion_proved : S2BothDegenerateCriterion := by
  intro φ b hWdim hb hne hA hB
  have hW : ZpdAffineRank.MonomialDeg.Wborder φ =
      LinearMap.range (φ.comp borderInVmon) := rfl
  have hAc : Module.finrank F2
      (LinearMap.range (φ.comp (embAInV F2))) ≤ 1 := by
    have hcomp : φ.comp (embAInV F2) =
        (φ.comp borderInVmon).comp topRightBorderLin := by
      apply LinearMap.ext
      intro A
      change φ (embAInV F2 A) =
        φ (borderInVmon (topRightBorderLin A))
      rw [embAInV_eq_border_topRight]
    rw [hcomp]
    exact hA
  have hBc : Module.finrank F2
      (LinearMap.range (φ.comp (embBInV F2))) ≤ 1 := by
    have hcomp : φ.comp (embBInV F2) =
        (φ.comp borderInVmon).comp bottomLeftBorderLin := by
      apply LinearMap.ext
      intro B
      change φ (embBInV F2 B) =
        φ (borderInVmon (bottomLeftBorderLin B))
      rw [embBInV_eq_border_bottomLeft]
    rw [hcomp]
    exact hB
  exact ZpdAffineRank.MonomialDeg.monomial_s2_degenerate φ b
    (by rw [hW]; exact hWdim)
    (by rw [hW]; exact hb)
    hne hAc hBc

/-- `StratumExclusion 2` in the actual definitions. -/
theorem stratumExclusion2_proved : StratumExclusion 2 :=
  stratumExclusion2_of_both_degenerate s2BothDegenerateCriterion_proved

/-- The fibre form `FibreStratumExclusion 2` in the quotient-map presentation. -/
theorem fibreStratumExclusion2_proved : FibreStratumExclusion 2 :=
  (stratumExclusion_iff_fibre 2).mp stratumExclusion2_proved

end Monomial
end ZpdAffineRank
