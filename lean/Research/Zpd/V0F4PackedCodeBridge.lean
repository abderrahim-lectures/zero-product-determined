import Research.Zpd.V0F4PackedAction
import Research.Zpd.V0F4RawMin

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Zpd.FZPDM2.V0F4

/-- Two Boolean digits of one field element are exactly one base-four digit. -/
lemma gf4_pair_code (a : GF4c) (tail : Nat) :
    Nat.bit (gf4Bit a false) (Nat.bit (gf4Bit a true) tail) =
      gf4Digit a + 4 * tail := by
  cases a <;> simp [gf4Bit, gf4Digit, Nat.bit] <;> ring_nf

/-- Boolean-pair coding is base-four coding on every finite vector length. -/
lemma bitsToNat_vecBits {n : ℕ} (v : Fin n → GF4c) :
    bitsToNat (vecBits v) =
      Nat.ofDigits 4 (List.ofFn (fun i => gf4Digit (v i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vecBits, List.ofFn_succ, List.flatten_cons, List.cons_append,
      List.nil_append, bitsToNat, Nat.ofDigits_cons]
    rw [gf4_pair_code]
    exact congrArg (fun n => gf4Digit (v 0) + 4 * n) (ih (fun i => v i.succ))

/-- The sixteen-bit code is the original eight-digit base-four code. -/
theorem packedVecCode_eq_vecCode (v : Fin 8 → GF4c) :
    packedVecCode v = vecCode v := by
  exact bitsToNat_vecBits v

/-- The packed 144-image list is therefore the original raw code list. -/
theorem packedDataOrbitCodeList_eq_dataOrbitCodeList (z : Fin 8 → GF4c) :
    packedDataOrbitCodeList z = dataOrbitCodeList z := by
  rw [packedDataOrbitCodeList_eq_map]
  unfold dataOrbitCodeList
  apply congrArg (fun f : Fin 144 → Nat => (List.finRange 144).map f)
  funext i
  exact packedVecCode_eq_vecCode _

/-- The packed and original raw minima agree. -/
theorem packedDataOrbitRawMin_eq_dataOrbitRawMin (z : Fin 8 → GF4c) :
    packedDataOrbitRawMin z = dataOrbitRawMin z := by
  unfold packedDataOrbitRawMin dataOrbitRawMin
  rw [packedDataOrbitCodeList_eq_dataOrbitCodeList]

end Zpd.FZPDM2.V0F4

#print axioms Zpd.FZPDM2.V0F4.gf4_pair_code
#print axioms Zpd.FZPDM2.V0F4.bitsToNat_vecBits
#print axioms Zpd.FZPDM2.V0F4.packedVecCode_eq_vecCode
#print axioms Zpd.FZPDM2.V0F4.packedDataOrbitCodeList_eq_dataOrbitCodeList
#print axioms Zpd.FZPDM2.V0F4.packedDataOrbitRawMin_eq_dataOrbitRawMin
