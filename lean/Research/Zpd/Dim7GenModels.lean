import Research.Zpd.Dim7ModelMain
import Research.Zpd.Dim7Gen

/-!
# The thirteen models with arbitrary-field structure constants

Each model below is the cast of its proved natural-table presentation.  The
exact values and isomorphism-transport corollaries are therefore inherited
from `ZpdDim7ModelMain` through `Dim7Gen.mAlgGen_ofAlg7`.
-/

namespace Zpd.Dim7Gen

open Zpd.Dim7

variable {K : Type*} [Field K]

/-- `K`-valued presentation of the explicit model `R2`. -/
def mR2 : Alg7Gen K := Alg7Gen.ofAlg7 (R2 (K := K))

/-- The exact affine rank-avoidance value of `mR2`. -/
theorem mAlgGen_R2 : mAlgGen (mR2 (K := K)) = 41 := by
  simpa only [mR2, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R2 (K := K))

/-- `K`-valued presentation of the explicit model `R3a`. -/
def mR3a : Alg7Gen K := Alg7Gen.ofAlg7 (R3a (K := K))

/-- The exact affine rank-avoidance value of `mR3a`. -/
theorem mAlgGen_R3a : mAlgGen (mR3a (K := K)) = 40 := by
  simpa only [mR3a, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R3a (K := K))

/-- `K`-valued presentation of the explicit model `R3b`. -/
def mR3b : Alg7Gen K := Alg7Gen.ofAlg7 (R3b (K := K))

/-- The exact affine rank-avoidance value of `mR3b`. -/
theorem mAlgGen_R3b : mAlgGen (mR3b (K := K)) = 41 := by
  simpa only [mR3b, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R3b (K := K))

/-- `K`-valued presentation of the explicit model `R3c`. -/
def mR3c : Alg7Gen K := Alg7Gen.ofAlg7 (R3c (K := K))

/-- The exact affine rank-avoidance value of `mR3c`. -/
theorem mAlgGen_R3c : mAlgGen (mR3c (K := K)) = 41 := by
  simpa only [mR3c, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R3c (K := K))

/-- `K`-valued presentation of the explicit model `R3d`. -/
def mR3d : Alg7Gen K := Alg7Gen.ofAlg7 (R3d (K := K))

/-- The exact affine rank-avoidance value of `mR3d`. -/
theorem mAlgGen_R3d : mAlgGen (mR3d (K := K)) = 41 := by
  simpa only [mR3d, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R3d (K := K))

/-- `K`-valued presentation of the explicit model `R4i`. -/
def mR4i : Alg7Gen K := Alg7Gen.ofAlg7 (R4i (K := K))

/-- The exact affine rank-avoidance value of `mR4i`. -/
theorem mAlgGen_R4i : mAlgGen (mR4i (K := K)) = 40 := by
  simpa only [mR4i, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R4i (K := K))

/-- `K`-valued presentation of the explicit model `R4p`. -/
def mR4p : Alg7Gen K := Alg7Gen.ofAlg7 (R4p (K := K))

/-- The exact affine rank-avoidance value of `mR4p`. -/
theorem mAlgGen_R4p : mAlgGen (mR4p (K := K)) = 40 := by
  simpa only [mR4p, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R4p (K := K))

/-- `K`-valued presentation of the explicit model `R6`. -/
def mR6 : Alg7Gen K := Alg7Gen.ofAlg7 (R6 (K := K))

/-- The exact affine rank-avoidance value of `mR6`. -/
theorem mAlgGen_R6 : mAlgGen (mR6 (K := K)) = 40 := by
  simpa only [mR6, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_R6 (K := K))

/-- `K`-valued presentation of the explicit model `Nall`. -/
def mNall : Alg7Gen K := Alg7Gen.ofAlg7 (Nall (K := K))

/-- The exact affine rank-avoidance value of `mNall`. -/
theorem mAlgGen_Nall : mAlgGen (mNall (K := K)) = 41 := by
  simpa only [mNall, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_Nall (K := K))

/-- `K`-valued presentation of the explicit model `Nmn`. -/
def mNmn : Alg7Gen K := Alg7Gen.ofAlg7 (Nmn (K := K))

/-- The exact affine rank-avoidance value of `mNmn`. -/
theorem mAlgGen_Nmn : mAlgGen (mNmn (K := K)) = 41 := by
  simpa only [mNmn, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_Nmn (K := K))

/-- `K`-valued presentation of the explicit model `Nml`. -/
def mNml : Alg7Gen K := Alg7Gen.ofAlg7 (Nml (K := K))

/-- The exact affine rank-avoidance value of `mNml`. -/
theorem mAlgGen_Nml : mAlgGen (mNml (K := K)) = 41 := by
  simpa only [mNml, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_Nml (K := K))

/-- `K`-valued presentation of the explicit model `Nnl`. -/
def mNnl : Alg7Gen K := Alg7Gen.ofAlg7 (Nnl (K := K))

/-- The exact affine rank-avoidance value of `mNnl`. -/
theorem mAlgGen_Nnl : mAlgGen (mNnl (K := K)) = 41 := by
  simpa only [mNnl, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_Nnl (K := K))

/-- `K`-valued presentation of the explicit model `Ndist`. -/
def mNdist : Alg7Gen K := Alg7Gen.ofAlg7 (Ndist (K := K))

/-- The exact affine rank-avoidance value of `mNdist`. -/
theorem mAlgGen_Ndist : mAlgGen (mNdist (K := K)) = 41 := by
  simpa only [mNdist, mAlgGen_ofAlg7] using
    (ZpdDim7ModelMain.mAlg_Ndist (K := K))

/-- All thirteen exact model values in the `K`-valued encoding. -/
theorem mAlgGen_models :
    mAlgGen (mR2 (K := K)) = 41 ∧ mAlgGen (mR3a (K := K)) = 40 ∧
      mAlgGen (mR3b (K := K)) = 41 ∧ mAlgGen (mR3c (K := K)) = 41 ∧
      mAlgGen (mR3d (K := K)) = 41 ∧ mAlgGen (mR4i (K := K)) = 40 ∧
      mAlgGen (mR4p (K := K)) = 40 ∧ mAlgGen (mR6 (K := K)) = 40 ∧
      mAlgGen (mNall (K := K)) = 41 ∧ mAlgGen (mNmn (K := K)) = 41 ∧
      mAlgGen (mNml (K := K)) = 41 ∧ mAlgGen (mNnl (K := K)) = 41 ∧
      mAlgGen (mNdist (K := K)) = 41 :=
  ⟨mAlgGen_R2, mAlgGen_R3a, mAlgGen_R3b, mAlgGen_R3c, mAlgGen_R3d,
    mAlgGen_R4i, mAlgGen_R4p, mAlgGen_R6, mAlgGen_Nall, mAlgGen_Nmn,
    mAlgGen_Nml, mAlgGen_Nnl, mAlgGen_Ndist⟩

/-! ## Isomorphism transport for the `K`-valued models -/

theorem mAlgGen_eq_41_of_iso_R2 {A : Alg7Gen K}
    (h : IsIso A (mR2 (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R2]

theorem mAlgGen_eq_40_of_iso_R3a {A : Alg7Gen K}
    (h : IsIso A (mR3a (K := K))) : mAlgGen A = 40 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R3a]

theorem mAlgGen_eq_41_of_iso_R3b {A : Alg7Gen K}
    (h : IsIso A (mR3b (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R3b]

theorem mAlgGen_eq_41_of_iso_R3c {A : Alg7Gen K}
    (h : IsIso A (mR3c (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R3c]

theorem mAlgGen_eq_41_of_iso_R3d {A : Alg7Gen K}
    (h : IsIso A (mR3d (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R3d]

theorem mAlgGen_eq_40_of_iso_R4i {A : Alg7Gen K}
    (h : IsIso A (mR4i (K := K))) : mAlgGen A = 40 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R4i]

theorem mAlgGen_eq_40_of_iso_R4p {A : Alg7Gen K}
    (h : IsIso A (mR4p (K := K))) : mAlgGen A = 40 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R4p]

theorem mAlgGen_eq_40_of_iso_R6 {A : Alg7Gen K}
    (h : IsIso A (mR6 (K := K))) : mAlgGen A = 40 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_R6]

theorem mAlgGen_eq_41_of_iso_Nall {A : Alg7Gen K}
    (h : IsIso A (mNall (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_Nall]

theorem mAlgGen_eq_41_of_iso_Nmn {A : Alg7Gen K}
    (h : IsIso A (mNmn (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_Nmn]

theorem mAlgGen_eq_41_of_iso_Nml {A : Alg7Gen K}
    (h : IsIso A (mNml (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_Nml]

theorem mAlgGen_eq_41_of_iso_Nnl {A : Alg7Gen K}
    (h : IsIso A (mNnl (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_Nnl]

theorem mAlgGen_eq_41_of_iso_Ndist {A : Alg7Gen K}
    (h : IsIso A (mNdist (K := K))) : mAlgGen A = 41 := by
  rw [mAlgGen_eq_of_iso h, mAlgGen_Ndist]

end Zpd.Dim7Gen
