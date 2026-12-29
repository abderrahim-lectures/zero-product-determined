import Research.Zpd.F2UniversalCoreCompletion
import Research.Zpd.FzpdM2TraceZeroMasks

/-! Data for an odd-sum binary 81-zero core certificate.

The mask has weight 13.  The three finite checks are proved in nine independent
slices; this file contains only compact data and checker definitions.
-/
open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZeroCore

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2TraceZero
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- The odd-weight binary coefficient mask. -/
def certMask : Nat := 0x3595ab

/-- Boolean coefficient bits in the canonical word order. -/
def certBits : Fin 24 → Bool := fun j => certMask.testBit j.val

/-- The concrete odd-sum binary quartic. -/
def certAlpha : P4c F2 := maskCoeff certMask

/-- Natural matrix codes in the four slots of the 81 zero quadruples. -/
def certZ0 : Fin 81 → Nat := ![4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 13, 4, 4, 4, 13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 11, 2, 2, 2, 2, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 8, 1, 1, 1, 8, 1, 1, 1, 1, 1, 1, 1, 8, 1, 1, 1, 8, 8, 1, 1]

def certZ1 : Fin 81 → Nat := ![4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 11, 11, 2, 2, 2, 2, 2, 1, 1, 1, 8, 1, 8, 1, 1, 1, 4, 13, 4, 4, 4, 13, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 1, 1, 8, 1, 1, 8, 1, 1, 4, 13, 4, 4, 13, 4, 4, 4, 4, 2, 11, 2, 2, 2, 2, 2, 2, 2, 1, 8, 1, 1, 1, 8, 8, 1, 1]

def certZ2 : Fin 81 → Nat := ![4, 4, 4, 2, 2, 2, 1, 1, 1, 4, 13, 13, 11, 2, 2, 1, 1, 1, 4, 4, 4, 2, 2, 2, 1, 8, 1, 4, 13, 4, 11, 2, 11, 8, 8, 1, 4, 4, 4, 2, 2, 2, 1, 1, 1, 4, 4, 4, 2, 2, 2, 1, 1, 1, 4, 4, 4, 2, 11, 2, 1, 8, 1, 4, 13, 4, 2, 2, 2, 1, 1, 8, 4, 13, 4, 11, 2, 2, 1, 8, 1]

def certZ3 : Fin 81 → Nat := ![4, 2, 1, 4, 2, 1, 4, 2, 1, 4, 11, 1, 13, 2, 1, 4, 11, 1, 4, 2, 1, 4, 2, 1, 4, 2, 1, 4, 11, 8, 13, 2, 8, 13, 2, 8, 4, 2, 1, 4, 2, 1, 4, 2, 1, 4, 2, 8, 4, 2, 1, 4, 2, 1, 4, 11, 1, 4, 2, 1, 4, 2, 8, 4, 2, 8, 4, 2, 1, 4, 2, 8, 4, 11, 8, 13, 2, 1, 4, 2, 8]

/-- The four natural codes of one quadruple. -/
def certZ (i : Fin 81) : Fin 4 → Nat :=
  Zpd.M2Deg4.tr4 (certZ0 i) (certZ1 i) (certZ2 i) (certZ3 i)

/-- Boolean matrices of the `i`-th quadruple. -/
def certBit (i : Fin 81) : Fin 4 → BitMat :=
  fun s => matOfCode (certZ i s)

/-- Packed rows of the full 81-coordinate minor. -/
def certMinorRow : Fin 81 → Nat := ![0x100000000000000000000, 0x20000000000000, 0x4000000, 0x800000000000000000, 0x100000000000, 0x20000, 0x4000000000000000, 0x800000000, 0x100, 0x20000000000000000000, 0x4000000000000, 0x800000, 0x100000000000000000, 0x20000000000, 0x4000, 0x800000000000000, 0x100000000, 0x20, 0x4000000000000000000, 0x800000000000, 0x100000, 0x20000000000000000, 0x4000000000, 0x800, 0x100000000000000, 0x20000000, 0x4, 0x80000000000000000000, 0x10000000000000, 0x2000000, 0x400000000000000000, 0x80000000000, 0x10000, 0x2000000000000000, 0x400000000, 0x80, 0x10000000000000000000, 0x2000000000000, 0x400000, 0x80000000000000000, 0x10000000000, 0x2000, 0x400000000000000, 0x80000000, 0x10, 0x2000000000000000000, 0x400000000000, 0x80000, 0x10000000000000000, 0x2000000000, 0x400, 0x80000000000000, 0x10000000, 0x2, 0x40000000000000000000, 0x8000000000000, 0x1000000, 0x200000000000000000, 0x40000000000, 0x8000, 0x1000000000000000, 0x200000000, 0x40, 0x8000000000000000000, 0x1000000000000, 0x200000, 0x40000000000000000, 0x8000000000, 0x1000, 0x200000000000000, 0x40000000, 0x8, 0x1000000000000000000, 0x200000000000, 0x40000, 0x8000000000000000, 0x1000000000, 0x200, 0x40000000000000, 0x8000000, 0x1]

/-- The Boolean coordinate matrix, read from packed rows. -/
def certMinorBool : Matrix (Fin 81) (Fin 81) Bool :=
  fun i q => (certMinorRow i).testBit q.val

/-- Packed rows of the proposed left inverse. -/
def certLeftRow : Fin 81 → Nat := ![0x100000000000000000000, 0x20000000000000, 0x4000000, 0x800000000000000000, 0x100000000000, 0x20000, 0x4000000000000000, 0x800000000, 0x100, 0x20000000000000000000, 0x4000000000000, 0x800000, 0x100000000000000000, 0x20000000000, 0x4000, 0x800000000000000, 0x100000000, 0x20, 0x4000000000000000000, 0x800000000000, 0x100000, 0x20000000000000000, 0x4000000000, 0x800, 0x100000000000000, 0x20000000, 0x4, 0x80000000000000000000, 0x10000000000000, 0x2000000, 0x400000000000000000, 0x80000000000, 0x10000, 0x2000000000000000, 0x400000000, 0x80, 0x10000000000000000000, 0x2000000000000, 0x400000, 0x80000000000000000, 0x10000000000, 0x2000, 0x400000000000000, 0x80000000, 0x10, 0x2000000000000000000, 0x400000000000, 0x80000, 0x10000000000000000, 0x2000000000, 0x400, 0x80000000000000, 0x10000000, 0x2, 0x40000000000000000000, 0x8000000000000, 0x1000000, 0x200000000000000000, 0x40000000000, 0x8000, 0x1000000000000000, 0x200000000, 0x40, 0x8000000000000000000, 0x1000000000000, 0x200000, 0x40000000000000000, 0x8000000000, 0x1000, 0x200000000000000, 0x40000000, 0x8, 0x1000000000000000000, 0x200000000000, 0x40000, 0x8000000000000000, 0x1000000000, 0x200, 0x40000000000000, 0x8000000, 0x1]

/-- The Boolean left inverse, read from packed rows. -/
def certLeftBool : Matrix (Fin 81) (Fin 81) Bool :=
  fun i j => (certLeftRow i).testBit j.val

/-- Cast the coordinate matrix to `ZMod 2`. -/
def certMinorF : Matrix (Fin 81) (Fin 81) F2 :=
  fun i q => bitF (F := F2) (certMinorBool i q)

/-- Cast the left inverse to `ZMod 2`. -/
def certLeftF : Matrix (Fin 81) (Fin 81) F2 :=
  fun i j => bitF (F := F2) (certLeftBool i j)

/-- Boolean dot product over `ZMod 2`, with addition as XOR. -/
def boolDot81 (a b : Fin 81 → Bool) : Bool :=
  xorFin 81 fun k => a k && b k

/-- Boolean identity matrix. -/
def boolIdentity81 : Matrix (Fin 81) (Fin 81) Bool :=
  fun i j => if i = j then true else false

/-- One row of the actual-zero semantic check. -/
def zeroCheckRow (i : Fin 81) : Bool :=
  bitMatEq (evalBit4 certBits (certBit i)) zeroBit

/-- One row of the coordinate-reconstruction check. -/
def minorSpecCheckRow (i : Fin 81) : Bool :=
  allFin 81 fun q => boolEq (certMinorBool i q) (coordVBit (triTuple q) (certZ i))

/-- One row of the left-inverse check. -/
def inverseCheckRow (i : Fin 81) : Bool :=
  allFin 81 fun j => boolEq
    (boolDot81 (certLeftBool i) (fun k => certMinorBool k j)) (boolIdentity81 i j)

end Zpd.FzpdM2.F2TraceZeroCore
