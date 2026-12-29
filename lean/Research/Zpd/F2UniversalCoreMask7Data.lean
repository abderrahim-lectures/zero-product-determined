import Research.Zpd.F2UniversalCoreCompletion
import Research.Zpd.FzpdM2TraceZeroMasks

/-!
# Data for a universal-prefix core completion of binary mask `0x7`

The first 47 rows are the canonical common-zero rows.  The remaining 34 rows
are zeros of mask `0x7`.  The 81-by-81 inverse is stored as 81-bit natural
row masks and checked with Boolean XOR arithmetic.  All mathematical checks
are performed again by Lean's kernel; the external search is not a dependency.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

namespace Zpd.FzpdM2.F2UniversalCore.Mask7

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- First-slot codes of the 81 selected quadruples. -/
def coreZ0 : Fin 81 → Nat := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4]

/-- Second-slot codes. -/
def coreZ1 : Fin 81 → Nat := ![1, 1, 1, 2, 2, 2, 4, 4, 4, 15, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4, 15, 3, 3, 15, 15, 1, 1, 1, 2, 2, 4, 4, 4, 4, 4, 4, 15, 3, 5, 15, 15, 1, 3, 3, 15, 15, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 1, 1, 1, 1, 2, 2, 3, 4, 4, 4, 4, 1, 1, 1, 1, 2, 2]

/-- Third-slot codes. -/
def coreZ2 : Fin 81 → Nat := ![1, 2, 4, 1, 2, 2, 1, 4, 4, 15, 1, 2, 2, 1, 1, 2, 2, 2, 4, 2, 4, 15, 3, 15, 3, 15, 1, 4, 4, 2, 4, 1, 1, 2, 4, 4, 4, 15, 15, 5, 3, 15, 15, 3, 15, 1, 3, 1, 1, 3, 4, 5, 10, 1, 1, 3, 4, 5, 12, 1, 1, 2, 2, 4, 1, 2, 4, 4, 1, 4, 4, 1, 1, 3, 8, 1, 2, 3, 10, 1, 1]

/-- Fourth-slot codes. -/
def coreZ3 : Fin 81 → Nat := ![8, 2, 4, 2, 1, 2, 4, 1, 4, 15, 2, 1, 2, 1, 2, 1, 2, 4, 2, 2, 4, 15, 10, 15, 15, 3, 4, 1, 4, 2, 4, 1, 4, 4, 1, 2, 4, 15, 15, 12, 15, 3, 15, 15, 3, 15, 3, 2, 4, 13, 1, 3, 3, 1, 4, 12, 4, 11, 5, 1, 2, 4, 8, 2, 4, 4, 4, 8, 4, 1, 5, 1, 4, 3, 2, 2, 2, 13, 3, 1, 2]

/-- The selected coded quadruples. -/
def coreZ (i : Fin 81) : Fin 4 → Nat :=
  Zpd.M2Deg4.tr4 (coreZ0 i) (coreZ1 i) (coreZ2 i) (coreZ3 i)

/-- Their Boolean matrices. -/
def coreBit (i : Fin 81) : Fin 4 → BitMat :=
  fun s => matOfCode (coreZ i s)

/-- Full 81-coordinate Boolean minor. -/
def coreBoolMinor : Matrix (Fin 81) (Fin 81) Bool :=
  fun i q => coordVBit (triTuple q) (coreZ i)

/-- Packed rows of the left inverse. -/
def coreLeftMask : Fin 81 → Nat :=
  ![1, 13510798886435896, 577868769754350021, 9007199254740992, 8192, 604462909807314587353088, 576460752303423488, 2361183241434822606848, 2147483648, 4644337115725827, 2048, 415568828361298533155269, 16, 32768, 2126577533799379079544069, 4611686018427387904, 30695382138652694413312, 567909282730318577699397, 1125899906842624, 147573952589676412928, 134217728, 387309567953862656, 590295810358705651712, 2112952648344394204051328, 128, 18243235413747987235008, 17179869184, 140737488355328, 1024, 37778931862957161709568, 8, 16384, 1208925819614629174706176, 1152921504606846976, 18889465931478580854784, 266805870033596680787776, 2, 4096, 75557863725914323419136, 32, 65536, 536870912, 11808438222965441336, 524288, 1992248364882672943104, 3518437208883201, 1955638457852257308735, 228666123128141028720703, 144115188075855880, 262144, 23917590836775139427136, 9223372036854775808, 25909839160210315559744, 34359738368, 281474976710656, 18446744073709551616, 67108864, 18014398509481984, 295147905179352825856, 1499048374192574805841728, 64, 4722366482869645213696, 4294967296, 844424930131968, 36893488147419103232, 151115727451828713947136, 63050394783186960, 131072, 25909839201408167396160, 2305843009213693952, 23917590800249681298240, 8589934592, 4, 73786976294838206464, 268435456, 72057594037927936, 1992248359960631574528, 1073741824, 256, 1048576, 68719476736]

/-- The Boolean left inverse, unpacked from natural row masks. -/
def coreLeft : Matrix (Fin 81) (Fin 81) Bool :=
  fun i j => bitAt (coreLeftMask i) j.val

/-- Boolean XOR dot product of two 81-vectors. -/
def boolDot81 (a b : Fin 81 → Bool) : Bool :=
  xorFin 81 fun k => a k && b k

/-- Boolean matrix product using XOR addition. -/
def boolProduct81 (A B : Matrix (Fin 81) (Fin 81) Bool) :
    Matrix (Fin 81) (Fin 81) Bool :=
  fun i j => boolDot81 (A i) (fun k => B k j)

/-- Boolean identity matrix. -/
def boolIdentity81 : Matrix (Fin 81) (Fin 81) Bool :=
  fun i j => if i = j then true else false

/-- One row of the inverse check: 81 entries, each an 81-term XOR dot product. -/
def coreInverseCheckRow (i : Fin 81) : Bool :=
  allFin 81 fun j =>
    boolEq (boolProduct81 coreLeft coreBoolMinor i j) (boolIdentity81 i j)

/-- Complete inverse check, factored into 81 independently checkable rows. -/
def coreInverseCheck : Bool :=
  allFin 81 coreInverseCheckRow

/-- The selected coefficient bits are exactly binary mask `0x7`. -/
def coreBits : Fin 24 → Bool := fun j => (0x7).testBit j.val

/-- Zero check for all selected rows against mask `0x7`. -/
def coreZeroCheck : Bool :=
  allFin 81 fun i => bitMatEq (evalBit4 coreBits (coreBit i)) zeroBit

/-- Kernel verification of all 81 zero evaluations. -/
theorem coreZeroCheck_true : coreZeroCheck = true := by
  rfl

/-- The real-valued coordinate matrix over `ZMod 2`. -/
def coreMinor : Matrix (Fin 81) (Fin 81) F2 :=
  fun i q => codedRow (coreZ i) (triTuple q)

/-- The left inverse cast to `ZMod 2`. -/
def coreLeftF : Matrix (Fin 81) (Fin 81) F2 :=
  fun i j => bitF (F := F2) (coreLeft i j)

/-- Casting the Boolean product agrees with `ZMod 2` matrix multiplication. -/
lemma bitF_boolProduct81 (i j : Fin 81) :
    bitF (F := F2) (boolProduct81 coreLeft coreBoolMinor i j) =
      (coreLeftF * coreMinor) i j := by
  rw [boolProduct81, boolDot81, bitF_xorFin, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  change bitF (F := F2) (coreLeft i k && coreBoolMinor k j) =
    bitF (F := F2) (coreLeft i k) * bitF (F := F2) (coreBoolMinor k j)
  rw [bitF_mul]

/-- Casting the Boolean identity gives the `ZMod 2` matrix identity. -/
lemma bitF_boolIdentity81 (i j : Fin 81) :
    bitF (F := F2) (boolIdentity81 i j) =
      (1 : Matrix (Fin 81) (Fin 81) F2) i j := by
  by_cases h : i = j
  · subst j
    simp only [boolIdentity81, Matrix.one_apply, if_pos, bitF, ite_true]
  · simp only [boolIdentity81, Matrix.one_apply, h, if_neg, bitF,
      Bool.false_eq_true, ↓reduceIte]

/- The inverse identity itself is assembled in `F2UniversalCoreMask7Assembly`
from nine independent nine-row slices, avoiding a monolithic kernel reduction. -/

end Zpd.FzpdM2.F2UniversalCore.Mask7
