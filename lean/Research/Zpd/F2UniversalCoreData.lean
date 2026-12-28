import Research.Zpd.FzpdM2CoreLem

/-!
# A universal 47-dimensional binary core certificate

The coded quadruples below are zeros of every binary quartic, since every one
of the 24 word products vanishes.  Their coordinate rows in the 81-dimensional
quotient tensor space have an explicit invertible 47-coordinate minor.  Thus
these are not external rank assertions: both the zero semantics and the matrix
inverse are reduced by Lean's kernel.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.F2UniversalCore

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough

local notation "F2" => ZMod 2

def universalZ0 : Fin 47 → Nat := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 15, 15, 15, 15, 15]

def universalZ1 : Fin 47 → Nat := ![1, 1, 1, 2, 2, 2, 4, 4, 4, 15, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4, 15, 3, 3, 15, 15, 1, 1, 1, 2, 2, 4, 4, 4, 4, 4, 4, 15, 3, 5, 15, 15, 1, 3, 3, 15, 15]

def universalZ2 : Fin 47 → Nat := ![1, 2, 4, 1, 2, 2, 1, 4, 4, 15, 1, 2, 2, 1, 1, 2, 2, 2, 4, 2, 4, 15, 3, 15, 3, 15, 1, 4, 4, 2, 4, 1, 1, 2, 4, 4, 4, 15, 15, 5, 3, 15, 15, 3, 15, 1, 3]

def universalZ3 : Fin 47 → Nat := ![8, 2, 4, 2, 1, 2, 4, 1, 4, 15, 2, 1, 2, 1, 2, 1, 2, 4, 2, 2, 4, 15, 10, 15, 15, 3, 4, 1, 4, 2, 4, 1, 4, 4, 1, 2, 4, 15, 15, 12, 15, 3, 15, 15, 3, 15, 3]

def universalPiv : Fin 47 → Fin 81 := ![0, 36, 72, 30, 12, 39, 60, 24, 78, 75, 28, 10, 37, 4, 31, 13, 40, 67, 49, 43, 79, 76, 27, 73, 70, 52, 56, 20, 74, 41, 77, 8, 62, 71, 26, 53, 80, 68, 69, 54, 66, 51, 61, 65, 50, 25, 44]

def universalLeft : Matrix (Fin 47) (Fin 47) Bool :=
  ![![true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, true, true, true, true, true, true, true, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, false, true, true, false, false, true, true, false, false, false, false, true],
   ![false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, false, false, true, false, false, false, false, false, true, false, true, false, true, false, true, true, true, true, false, false, false, true, false, false, false, true],
   ![true, true, false, true, true, true, false, false, false, false, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, false, false, false, true, true, true, false, true],
   ![false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, false, true, true, false],
   ![false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, false, false, true, false, false, true, true, false, true, false, false, false, false, true, false, true, false, true, false, true, true, true],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, true, true, false, true, false, true, true, true, false, false, false, false, false, false, true, false, true],
   ![false, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, true, true, false, false, true, false, false, true, false, true, false, false, true],
   ![true, false, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, false, true, false, true, false, false, true, false, false, false, false, false, false, false],
   ![false, true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, false, true, true, false, true],
   ![false, false, false, false, true, true, false, true, false, false, false, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, true, false, false, false, false, false, true, false, false, true, false, true],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
   ![false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, true, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false, false, false, true, true, false, true],
   ![false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false, true, false, true, true, true, false, false, true, false],
   ![false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]]

/-- The four natural codes of the `i`-th universal zero quadruple. -/
def universalZ (i : Fin 47) : Fin 4 → Nat :=
  Zpd.M2Deg4.tr4 (universalZ0 i) (universalZ1 i) (universalZ2 i) (universalZ3 i)

/-- The `i`-th coded quadruple as Boolean matrices. -/
def universalBit (i : Fin 47) : Fin 4 → BitMat :=
  fun s => matOfCode (universalZ i s)

/-- The `i`-th coded quadruple as binary matrices. -/
def universalMat (i : Fin 47) : Fin 4 → M2 F2 :=
  fun s => matBits (F := F2) (universalBit i s)

/-- Coordinate row of a coded quadruple in the `(h,x,y)` tensor basis. -/
def universalRow (i : Fin 47) (σ : Fin 4 → Fin 3) : F2 :=
  bitF (F := F2) (coordVBit σ (universalZ i))

/-- The selected 47-by-47 coordinate minor. -/
def universalMinor : Matrix (Fin 47) (Fin 47) F2 :=
  fun i j => universalRow i (triTuple (universalPiv j))

/-- Cast the Boolean left inverse to `ZMod 2`. -/
def universalLeftF : Matrix (Fin 47) (Fin 47) F2 :=
  fun i j => bitF (F := F2) (universalLeft i j)

/-- The coordinate minor before casting bits to `ZMod 2`. -/
def boolMinor : Matrix (Fin 47) (Fin 47) Bool :=
  fun i j => coordVBit (triTuple (universalPiv j)) (universalZ i)

/-- Boolean dot product, with addition computed as XOR. -/
def boolDot (a b : Fin 47 → Bool) : Bool :=
  xorFin 47 fun k => a k && b k

/-- Product of two Boolean matrices using `boolDot`. -/
def boolProduct (A B : Matrix (Fin 47) (Fin 47) Bool) :
    Matrix (Fin 47) (Fin 47) Bool :=
  fun i j => boolDot (A i) (fun k => B k j)

/-- The Boolean identity matrix. -/
def boolIdentity : Matrix (Fin 47) (Fin 47) Bool :=
  fun i j => if i = j then true else false

/-- Kernel-feasible check of the stored left inverse. -/
def universalInverseCheck : Bool :=
  allFin 47 fun i => allFin 47 fun j =>
    boolEq (boolProduct universalLeft boolMinor i j) (boolIdentity i j)

/-- All 2209 Boolean inverse entries check by kernel reduction. -/
theorem universalInverseCheck_true : universalInverseCheck = true := by
  rfl

/-- Casting the Boolean product agrees with multiplication over `ZMod 2`. -/
lemma bitF_boolProduct (i j : Fin 47) :
    bitF (F := F2) (boolProduct universalLeft boolMinor i j) =
      (universalLeftF * universalMinor) i j := by
  rw [boolProduct, boolDot, bitF_xorFin, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  change bitF (F := F2) (universalLeft i k && boolMinor k j) =
    bitF (F := F2) (universalLeft i k) * bitF (F := F2) (boolMinor k j)
  rw [bitF_mul]

/-- Casting the Boolean identity gives the matrix identity. -/
lemma bitF_boolIdentity (i j : Fin 47) :
    bitF (F := F2) (boolIdentity i j) = (1 : Matrix (Fin 47) (Fin 47) F2) i j := by
  by_cases h : i = j
  · subst j
    simp only [boolIdentity, Matrix.one_apply, if_pos, bitF, ite_true]
  · simp only [boolIdentity, Matrix.one_apply, h, if_neg, bitF,
      Bool.false_eq_true, ↓reduceIte]

/-- The displayed minor is invertible, with the stored matrix as left inverse. -/
theorem universalLeft_mul_minor : universalLeftF * universalMinor = 1 := by
  ext i j
  rw [← bitF_boolProduct, ← bitF_boolIdentity]
  have hcheck := allFin_spec (allFin_spec universalInverseCheck_true i) j
  rw [boolEq_true hcheck]

end Zpd.FzpdM2.F2UniversalCore
