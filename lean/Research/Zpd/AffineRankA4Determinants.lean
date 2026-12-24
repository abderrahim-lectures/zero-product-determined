import Research.Zpd.AffineRankA4Statements
import Research.Zpd.AffineRankK3Data

/-!
# Coordinate determinants for the rank-one bases (`lem:rank-one-bases`)

This module proves the determinant part of Lemma `lem:rank-one-bases` of
`papers/zpd-affine-rank-a4.tex` over an arbitrary field `K`:
the coordinate matrix of the 23-element `K_3` rank-one basis has determinant
`-1`, and that of the 16-element `K_4` rank-one basis has determinant `1`.

Both proofs exhibit a permutation matrix and an upper-triangular unipotent
matrix, using the PEquiv row-action lemma and `Matrix.det_of_isUpperTriangular`.
-/

open Matrix
open scoped BigOperators Matrix

set_option maxHeartbeats 1000000
namespace Zpd.A4Paper

/-- Inverse permutation used for the K3 coordinate determinant proof. -/
def tau3Fun : Fin 23 → Fin 23 :=
  ![0,1,2,3,4,5,20,6,7,8,21,9,10,11,12,13,22,14,15,16,17,18,19]
def tau3InvFun : Fin 23 → Fin 23 :=
  ![0,1,2,3,4,5,7,8,9,11,12,13,14,15,17,18,19,20,21,22,6,10,16]
lemma tau3_left : Function.LeftInverse tau3InvFun tau3Fun := by decide
lemma tau3_right : Function.RightInverse tau3InvFun tau3Fun := by decide
def tau3 : Equiv.Perm (Fin 23) := Equiv.mk tau3Fun tau3InvFun tau3_left tau3_right

/-- Sparse triangular matrix in the K3 determinant factorization. -/
def T3K (K : Type*) [Field K] : Matrix (Fin 23) (Fin 23) K :=
  1 + Matrix.single 6 20 (1 : K) - Matrix.single 14 20 1 +
    Matrix.single 9 21 1 - Matrix.single 17 21 1 +
      Matrix.single 13 22 1 - Matrix.single 18 22 1

lemma T3K_upper (K : Type*) [Field K] : (T3K K).IsUpperTriangular := by
  intro i j hij
  simp only [T3K, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp_all

lemma T3K_diag (K : Type*) [Field K] (i : Fin 23) : T3K K i i = 1 := by
  simp [T3K, Matrix.single_apply]
  fin_cases i <;> simp

lemma T3K_det (K : Type*) [Field K] : (T3K K).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (T3K_upper K)]
  simp [T3K_diag]

lemma coordMatrix_K3_factor (K : Type*) [Field K] :
    ZpdPaperAudit.coordMatrix (ZpdPaperAudit.K3coord (K := K))
        (ZpdPaperAudit.K3Basis (K := K)) =
      (tau3.permMatrix K) * T3K K := by
  ext i k
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_mul_apply]
  simp only [Equiv.toPEquiv_apply]
  fin_cases i <;> fin_cases k <;>
    simp [ZpdPaperAudit.coordMatrix, ZpdPaperAudit.K3coord, ZpdPaperAudit.K3Basis,
      ZpdAffineA3.K3Data.K3Basis, ZpdAffineA3.matE74, ZpdAffineA3.K3Data.out,
      ZpdAffineA3.K3Data.e7v, ZpdAffineA3.K3Data.e4v, T3K, tau3, tau3Fun,
      Matrix.single_apply, Matrix.vecMulVec_apply]


lemma tau3_sign : Equiv.Perm.sign tau3 = -1 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [tau3, tau3Fun]
  decide

theorem coordMatrix_K3_det (K : Type*) [Field K] :
    (ZpdPaperAudit.coordMatrix (ZpdPaperAudit.K3coord (K := K))
      (ZpdPaperAudit.K3Basis (K := K))).det = -1 := by
  rw [coordMatrix_K3_factor, Matrix.det_mul, Matrix.det_permutation, T3K_det, tau3_sign]
  norm_num


/-- Inverse permutation used for the K4 coordinate determinant proof. -/
def tau4Fun : Fin 16 → Fin 16 :=
  ![14,10,12,0,2,4,6,8,15,13,1,3,5,7,9,11]
def tau4InvFun : Fin 16 → Fin 16 :=
  ![3,10,4,11,5,12,6,13,7,14,1,15,2,9,0,8]
lemma tau4_left : Function.LeftInverse tau4InvFun tau4Fun := by decide
lemma tau4_right : Function.RightInverse tau4InvFun tau4Fun := by decide
def tau4 : Equiv.Perm (Fin 16) := Equiv.mk tau4Fun tau4InvFun tau4_left tau4_right

/-- Sparse triangular matrix in the K4 determinant factorization. -/
def T4K (K : Type*) [Field K] : Matrix (Fin 16) (Fin 16) K :=
  1 + Matrix.single 9 14 (1 : K) - Matrix.single 12 14 1 +
    Matrix.single 11 15 1 - Matrix.single 13 15 1

lemma T4K_upper (K : Type*) [Field K] : (T4K K).IsUpperTriangular := by
  intro i j hij
  simp only [T4K, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp_all

lemma T4K_diag (K : Type*) [Field K] (i : Fin 16) : T4K K i i = 1 := by
  simp [T4K, Matrix.single_apply]
  fin_cases i <;> simp

lemma T4K_det (K : Type*) [Field K] : (T4K K).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (T4K_upper K)]
  simp [T4K_diag]

lemma coordMatrix_K4_factor (K : Type*) [Field K] :
    ZpdPaperAudit.coordMatrix (ZpdPaperAudit.K4coord (K := K))
        (ZpdAffineRankA4.K4Basis (K := K)) =
      (tau4.permMatrix K) * T4K K := by
  ext i k
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_mul_apply]
  simp only [Equiv.toPEquiv_apply]
  fin_cases i <;> fin_cases k <;>
    simp [ZpdPaperAudit.coordMatrix, ZpdPaperAudit.K4coord,
      ZpdAffineRankA4.K4Basis, ZpdAffineRankA4.outer, ZpdAffineRankA4.e7,
      ZpdAffineRankA4.e3, T4K, tau4, tau4Fun, Matrix.single_apply,
      Matrix.vecMulVec_apply]

lemma tau4_sign : Equiv.Perm.sign tau4 = 1 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [tau4, tau4Fun]
  decide

theorem coordMatrix_K4_det (K : Type*) [Field K] :
    (ZpdPaperAudit.coordMatrix (ZpdPaperAudit.K4coord (K := K))
      (ZpdAffineRankA4.K4Basis (K := K))).det = 1 := by
  rw [coordMatrix_K4_factor, Matrix.det_mul, Matrix.det_permutation, T4K_det, tau4_sign]
  norm_num

end Zpd.A4Paper
