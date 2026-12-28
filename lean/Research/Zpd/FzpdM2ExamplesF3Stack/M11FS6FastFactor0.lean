import M11FS6Factor0
import M11FastCalc

/-! Fast polynomial checker for the normalized row-factor proof of `witness0`. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2 Zpd.FzpdM2.Squarefree4 Zpd.FZPDM2.Bits4 Module
open scoped Matrix
local notation "F3" => ZMod 3
open Zpd.FzpdM2.ExamplesF3.FastCalc

namespace Zpd.FzpdM2.ExamplesF3.FS6
open Zpd.FzpdM2.ExamplesF3

/-- Entry 0,0 of the slice matrix as a polynomial. -/
def fastM00 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b1*c2 + 2*(a2*b3*c1) + 2*(a2*b1*c0) + a1*b3*c2 + a1*b2*c0 + a1*b0*c2 + 2*(a0*b2*c1) + a0*b1*c2)) % 3
/-- Entry 0,1 of the slice matrix as a polynomial. -/
def fastM01 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b2*c0) + 2*(a2*b3*c3) + a2*b1*c2 + 2*(a2*b0*c0) + a1*b2*c2 + 2*(a0*b2*c3) + 2*(a0*b0*c2))) % 3
/-- Entry 0,2 of the slice matrix as a polynomial. -/
def fastM02 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b1*c3 + 2*(a3*b1*c0) + a2*b1*c1 + a1*b3*c3 + a1*b3*c0 + a1*b0*c3 + 2*(a1*b0*c0) + a0*b1*c3 + a0*b1*c0 + a0*b0*c1)) % 3
/-- Entry 0,3 of the slice matrix as a polynomial. -/
def fastM03 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b2*c1) + 2*(a3*b1*c2) + 2*(a2*b0*c1) + a1*b3*c2 + 2*(a1*b0*c2) + a0*b1*c2)) % 3
/-- Entry 1,0 of the slice matrix as a polynomial. -/
def fastM10 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b3*c1) + 2*(a3*b1*c0) + 2*(a2*b1*c1) + 2*(a1*b3*c0) + 2*(a1*b0*c0) + 2*(a0*b1*c0))) % 3
/-- Entry 1,1 of the slice matrix as a polynomial. -/
def fastM11 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b3*c3) + 2*(a3*b3*c0) + 2*(a2*b1*c3) + a1*b3*c2 + a1*b2*c0 + a0*b1*c2 + 2*(a0*b0*c0))) % 3
/-- Entry 1,2 of the slice matrix as a polynomial. -/
def fastM12 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b1*c1) + 2*(a1*b0*c1))) % 3
/-- Entry 1,3 of the slice matrix as a polynomial. -/
def fastM13 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b3*c1) + 2*(a1*b3*c3) + a1*b2*c1 + 2*(a0*b1*c3) + 2*(a0*b0*c1))) % 3
/-- Entry 2,0 of the slice matrix as a polynomial. -/
def fastM20 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b3*c2) + 2*(a3*b2*c0) + a2*b1*c2 + 2*(a2*b0*c0) + 2*(a0*b0*c2))) % 3
/-- Entry 2,1 of the slice matrix as a polynomial. -/
def fastM21 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a2*b3*c2) + 2*(a0*b2*c2))) % 3
/-- Entry 2,2 of the slice matrix as a polynomial. -/
def fastM22 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b3*c3) + a3*b2*c1 + a2*b1*c3 + a2*b0*c1 + 2*(a1*b2*c0) + 2*(a0*b0*c3) + 2*(a0*b0*c0))) % 3
/-- Entry 2,3 of the slice matrix as a polynomial. -/
def fastM23 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b2*c3) + 2*(a2*b3*c3) + 2*(a2*b0*c3) + 2*(a1*b2*c2) + 2*(a0*b2*c3) + 2*(a0*b0*c2))) % 3
/-- Entry 3,0 of the slice matrix as a polynomial. -/
def fastM30 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b2*c1 + 2*(a2*b3*c1) + a2*b0*c1 + 2*(a1*b3*c2) + 2*(a0*b2*c1) + 2*(a0*b1*c2))) % 3
/-- Entry 3,1 of the slice matrix as a polynomial. -/
def fastM31 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b3*c2 + a3*b2*c3 + a3*b2*c0 + 2*(a2*b3*c3) + a2*b3*c0 + a2*b0*c3 + a2*b0*c0 + a1*b2*c2 + 2*(a0*b2*c3) + a0*b2*c0)) % 3
/-- Entry 3,2 of the slice matrix as a polynomial. -/
def fastM32 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((2*(a3*b3*c1) + 2*(a3*b1*c0) + a2*b1*c1 + 2*(a1*b3*c3) + a1*b2*c1 + 2*(a1*b0*c0) + 2*(a0*b1*c3))) % 3
/-- Entry 3,3 of the slice matrix as a polynomial. -/
def fastM33 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b2*c1 + 2*(a3*b1*c2) + a2*b3*c1 + a2*b1*c3 + a2*b0*c1 + 2*(a1*b2*c3) + 2*(a1*b0*c2) + a0*b2*c1)) % 3
/-- Coefficient 0 of the sparse form as a polynomial. -/
def fastE0 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a2*b3*c1 + 2*(a2*b1*c0) + a1*b3*c2 + a1*b2*c0 + a0*b2*c1 + a0*b1*c2)) % 3
/-- Coefficient 1 of the sparse form as a polynomial. -/
def fastE1 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a2*b3*c3 + a2*b3*c0 + a2*b1*c2 + a0*b2*c3 + a0*b2*c0 + a0*b0*c2)) % 3
/-- Coefficient 2 of the sparse form as a polynomial. -/
def fastE2 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b1*c0 + a1*b3*c3 + 2*(a1*b3*c0) + 2*(a1*b2*c1) + a1*b0*c0 + a0*b1*c3 + 2*(a0*b1*c0) + 2*(a0*b0*c1))) % 3
/-- Coefficient 3 of the sparse form as a polynomial. -/
def fastE3 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Nat) : Nat :=
  ((a3*b1*c2 + a2*b3*c1 + 2*(a2*b1*c3) + 2*(a1*b3*c2) + a1*b2*c3 + a1*b0*c2 + a0*b2*c1 + 2*(a0*b1*c2))) % 3

/-- A fast slice matrix using expanded scalar polynomials. -/
def fastSlice (a b c : Vec3) : Matrix (Fin 4) (Fin 4) Nat :=
  fun r s =>
    match r.val, s.val with
    | 0, 0 => fastM00 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 0, 1 => fastM01 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 0, 2 => fastM02 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 0, 3 => fastM03 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 1, 0 => fastM10 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 1, 1 => fastM11 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 1, 2 => fastM12 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 1, 3 => fastM13 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 2, 0 => fastM20 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 2, 1 => fastM21 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 2, 2 => fastM22 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 2, 3 => fastM23 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 3, 0 => fastM30 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 3, 1 => fastM31 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 3, 2 => fastM32 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 3, 3 => fastM33 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | _, _ => 0

/-- A fast coefficient vector using expanded scalar polynomials. -/
def fastEll (a b c : Vec3) : Vec3 :=
  fun r =>
    match r.val with
    | 0 => fastE0 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 1 => fastE1 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 2 => fastE2 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | 3 => fastE3 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3)
    | _ => 0

/-- Fast Boolean row-factor check. -/
def fastCheck (a b c u : Vec3) : Bool :=
  allFin 4 fun r => decide (rowComb u (fastSlice a b c) r = fastEll a b c r)

lemma cast_fastM00 (a b c : Vec3) :
    ((fastM00 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 0 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 0]
  unfold fastM00 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM01 (a b c : Vec3) :
    ((fastM01 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 1 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 1]
  unfold fastM01 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM02 (a b c : Vec3) :
    ((fastM02 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 2 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 2]
  unfold fastM02 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM03 (a b c : Vec3) :
    ((fastM03 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 3 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 0 3]
  unfold fastM03 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM10 (a b c : Vec3) :
    ((fastM10 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 0 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 0]
  unfold fastM10 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM11 (a b c : Vec3) :
    ((fastM11 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 1 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 1]
  unfold fastM11 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM12 (a b c : Vec3) :
    ((fastM12 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 2 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 2]
  unfold fastM12 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM13 (a b c : Vec3) :
    ((fastM13 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 3 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 1 3]
  unfold fastM13 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM20 (a b c : Vec3) :
    ((fastM20 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 0 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 0]
  unfold fastM20 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM21 (a b c : Vec3) :
    ((fastM21 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 1 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 1]
  unfold fastM21 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM22 (a b c : Vec3) :
    ((fastM22 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 2 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 2]
  unfold fastM22 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM23 (a b c : Vec3) :
    ((fastM23 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 3 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 2 3]
  unfold fastM23 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM30 (a b c : Vec3) :
    ((fastM30 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 0 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 0]
  unfold fastM30 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM31 (a b c : Vec3) :
    ((fastM31 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 1 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 1]
  unfold fastM31 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM32 (a b c : Vec3) :
    ((fastM32 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 2 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 2]
  unfold fastM32 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastM33 (a b c : Vec3) :
    ((fastM33 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) =
      M4 (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 3 := by
  rw [← eval_Tpoly_apply (fs6coeff F3) (matOfVec a) (matOfVec b) (matOfVec c) 3 3]
  unfold fastM33 Tpoly eval4R
  simp [ZMod.natCast_mod, Zpd.M2Deg4.sum_fin24, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Zpd.M2Deg4.w4, Zpd.M2Deg4.tr4, basisMat4, coord4, fs6coeff,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X, evalPoint,
    word4R, polyMat3Var, matOfVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastE0 (a b c : Vec3) :
    ((fastE0 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) = (ellTerms witness0 a b c 0 : F3) := by
  unfold fastE0 ellTerms evalTerms coordCode
  simp only [witness0, evalTerms, coordCode, cast_add3, cast_mul3, ZMod.natCast_mod]
  simp only [digit4, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [basisVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastE1 (a b c : Vec3) :
    ((fastE1 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) = (ellTerms witness0 a b c 1 : F3) := by
  unfold fastE1 ellTerms evalTerms coordCode
  simp only [witness0, evalTerms, coordCode, cast_add3, cast_mul3, ZMod.natCast_mod]
  simp only [digit4, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [basisVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastE2 (a b c : Vec3) :
    ((fastE2 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) = (ellTerms witness0 a b c 2 : F3) := by
  unfold fastE2 ellTerms evalTerms coordCode
  simp only [witness0, evalTerms, coordCode, cast_add3, cast_mul3, ZMod.natCast_mod]
  simp only [digit4, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [basisVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]
lemma cast_fastE3 (a b c : Vec3) :
    ((fastE3 (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) (c 0) (c 1) (c 2) (c 3) : Nat) : F3) = (ellTerms witness0 a b c 3 : F3) := by
  unfold fastE3 ellTerms evalTerms coordCode
  simp only [witness0, evalTerms, coordCode, cast_add3, cast_mul3, ZMod.natCast_mod]
  simp only [digit4, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [basisVec]
  have h3 : (3 : F3) = 0 := by exact of_decide_eq_true rfl
  ring_nf
  all_goals simp only [show (3 : F3) = 0 from by exact of_decide_eq_true rfl, show (4 : F3) = 1 from by exact of_decide_eq_true rfl, show (5 : F3) = 2 from by exact of_decide_eq_true rfl, show (6 : F3) = 0 from by exact of_decide_eq_true rfl, show (7 : F3) = 1 from by exact of_decide_eq_true rfl, show (8 : F3) = 2 from by exact of_decide_eq_true rfl, show (9 : F3) = 0 from by exact of_decide_eq_true rfl, show (10 : F3) = 1 from by exact of_decide_eq_true rfl, show (11 : F3) = 2 from by exact of_decide_eq_true rfl, show (12 : F3) = 0 from by exact of_decide_eq_true rfl, show (13 : F3) = 1 from by exact of_decide_eq_true rfl, show (14 : F3) = 2 from by exact of_decide_eq_true rfl, show (15 : F3) = 0 from by exact of_decide_eq_true rfl, mul_zero, add_zero, mul_one]

lemma fastSlice_lt3 (a b c : Vec3) (r s : Fin 4) : fastSlice a b c r s < 3 := by
  fin_cases r <;> fin_cases s <;>
    (dsimp [fastSlice, fastM00, fastM01, fastM02, fastM03, fastM10, fastM11, fastM12, fastM13, fastM20, fastM21, fastM22, fastM23, fastM30, fastM31, fastM32, fastM33]; exact Nat.mod_lt _ (by norm_num))

lemma fastEll_lt3 (a b c : Vec3) (r : Fin 4) : fastEll a b c r < 3 := by
  fin_cases r <;>
    (dsimp [fastEll, fastE0, fastE1, fastE2, fastE3]; exact Nat.mod_lt _ (by norm_num))

lemma fastSlice_eq (a b c : Vec3) : fastSlice a b c = sliceVec αcode a b c := by
  funext r s
  apply val_inj3 (fastSlice_lt3 a b c r s) (sliceVec_lt3 αcode a b c r s)
  rw [cast_sliceVec (α := fs6coeff F3) αcode αcode_spec]
  fin_cases r <;> fin_cases s <;> simp only [fastSlice] <;>
    first
      | exact cast_fastM00 a b c
      | exact cast_fastM01 a b c
      | exact cast_fastM02 a b c
      | exact cast_fastM03 a b c
      | exact cast_fastM10 a b c
      | exact cast_fastM11 a b c
      | exact cast_fastM12 a b c
      | exact cast_fastM13 a b c
      | exact cast_fastM20 a b c
      | exact cast_fastM21 a b c
      | exact cast_fastM22 a b c
      | exact cast_fastM23 a b c
      | exact cast_fastM30 a b c
      | exact cast_fastM31 a b c
      | exact cast_fastM32 a b c
      | exact cast_fastM33 a b c

lemma fastEll_eq (a b c : Vec3) : fastEll a b c = ellTerms witness0 a b c := by
  funext r
  apply val_inj3 (fastEll_lt3 a b c r) (ellTerms_lt3 witness0 a b c r)
  fin_cases r <;> simp only [fastEll] <;>
    first
      | exact cast_fastE0 a b c
      | exact cast_fastE1 a b c
      | exact cast_fastE2 a b c
      | exact cast_fastE3 a b c


lemma factorCheck0_eq_fast (i j k : NormRep) :
    factorCheck0 i j k =
      fastCheck (normOfV i) (normOfV j) (normOfV k) (factorU0 i j k) := by
  unfold factorCheck0 fastCheck
  simp only [fastSlice_eq, fastEll_eq]

def fastFactorCheckOuter0 (i : NormRep) : Bool :=
  allNorm fun j => allNorm fun k =>
    fastCheck (normOfV i) (normOfV j) (normOfV k) (factorU0 i j k)

lemma factorCheckOuter0_eq_fast (i : NormRep) :
    factorCheckOuter0 i = fastFactorCheckOuter0 i := by
  unfold factorCheckOuter0 fastFactorCheckOuter0
  simp only [factorCheck0_eq_fast]

end Zpd.FzpdM2.ExamplesF3.FS6
