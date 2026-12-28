import Research.Zpd.F2V0FastSlice
import Research.Zpd.FzpdM2TraceZeroMasks

/-! Concrete data for binary scalar-blind mask `0xc3`. -/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.F2V0Negative

namespace Zpd.FzpdM2.F2V0Negative.Neg0C3

set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

/-- Natural-number coefficients of mask `0xc3`. -/
def maskCode : Fin 24 → Nat := fun j => if (0xc3 : Nat).testBit j.val then 1 else 0

/-- The natural mask coefficients cast to the canonical binary coefficients. -/
lemma maskCode_cast (j : Fin 24) :
    (maskCode j : ZMod 2) = F2TraceZero.maskCoeff 0xc3 j := by
  cases h : (0xc3 : Nat).testBit j.val <;>
    simp only [maskCode, F2TraceZero.maskCoeff, h, Bool.false_eq_true,
      ite_false, ite_true, Nat.cast_zero, Nat.cast_one]

/-- The eight restricted monomials in the zero-preserving functional. -/
def terms : WTerms :=
  [(Fin.ofNat 81 11, 1), (Fin.ofNat 81 15, 1),
    (Fin.ofNat 81 29, 1), (Fin.ofNat 81 33, 1),
    (Fin.ofNat 81 47, 1), (Fin.ofNat 81 51, 1),
    (Fin.ofNat 81 65, 1), (Fin.ofNat 81 69, 1)]

/-- The two-point evaluation separator. -/
def separator : Fin 81 → ZMod 2 := fun q =>
  if (0x200000200000000 : Nat).testBit q.val then 1 else 0

/-- The mask is scalar-blind, checked by all 24 contraction coefficients. -/
lemma mask_memV0 : MemV0 (ZMod 2) (F2TraceZero.maskCoeff 0xc3) := by
  rw [Zpd.FZPDM2.V0Dim.memV0_iff_contractCoeff_eq_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> rfl


#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.maskCode
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.maskCode_cast
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.terms
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.separator
#print axioms Zpd.FzpdM2.F2V0Negative.Neg0C3.mask_memV0

end Zpd.FzpdM2.F2V0Negative.Neg0C3
