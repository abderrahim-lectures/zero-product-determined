import Research.Zpd.FzpdM2F2Extend
import Research.Zpd.FzpdM2OrbitInfrastructure
import Research.Zpd.FzpdM2Cert4

/-!
# Exact binary degree-three orbit classification (member m10)

The computable index tables in this module are checked against the accepted
`OrbitDeg3.actG3` action.  A 64-entry kernel-reduced table then assigns every
binary coefficient vector to one of the twelve nonzero corrected `G₃` orbits,
or to zero.  No decision procedure or additional axiom is used.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FZPDM2.F2CensusM10

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperBits
open Zpd.FZPDM2.OrbitDeg3

inductive CensusRep where
  | crZero | cr0 | cr1 | cr2 | cr3 | cr4 | cr5 | cr6 | cr7 | cr8 | cr9 | crA | crB
  deriving DecidableEq

open CensusRep

def coeff0 : Fin 6 → Bool := ![true, false, false, false, false, false]

def coeff1 : Fin 6 → Bool := ![false, true, true, false, false, false]

def coeff2 : Fin 6 → Bool := ![true, true, true, false, false, false]

def coeff3 : Fin 6 → Bool := ![false, true, false, true, false, false]

def coeff4 : Fin 6 → Bool := ![true, true, false, true, false, false]

def coeff5 : Fin 6 → Bool := ![true, true, true, true, false, false]

def coeff6 : Fin 6 → Bool := ![true, false, false, true, true, false]

def coeff7 : Fin 6 → Bool := ![false, true, true, true, true, false]

def coeff8 : Fin 6 → Bool := ![true, true, true, true, true, false]

def coeff9 : Fin 6 → Bool := ![true, true, true, true, true, true]

def coeffZero : Fin 6 → Bool := ![false, false, false, false, false, false]

/-- The representative coefficient bits, with the paper's two exceptional
representatives in the last two nonzero cases. -/
def censusBits : CensusRep → Fin 6 → Bool
  | .crZero => coeffZero
  | .cr0 => coeff0
  | .cr1 => coeff1
  | .cr2 => coeff2
  | .cr3 => coeff3
  | .cr4 => coeff4
  | .cr5 => coeff5
  | .cr6 => coeff6
  | .cr7 => coeff7
  | .cr8 => coeff8
  | .cr9 => coeff9
  | .crA => Zpd.FZPDM2.ExtensionCert.coeffA
  | .crB => Zpd.FZPDM2.ExtensionCert.coeffB

def idxNoRev : Fin 6 → Fin 6 → Fin 6 :=
  ![![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩], ![⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩], ![⟨3, by norm_num⟩, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩], ![⟨5, by norm_num⟩, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩], ![⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩], ![⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩]]
def idxRev : Fin 6 → Fin 6 → Fin 6 :=
  ![![⟨5, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩], ![⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩], ![⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩], ![⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩], ![⟨2, by norm_num⟩, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩], ![⟨4, by norm_num⟩, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩]]

def repOfCode : Nat → CensusRep
  | 0 => crZero
  | 1 => cr0
  | 2 => cr0
  | 3 => crA
  | 4 => cr0
  | 5 => crA
  | 6 => cr1
  | 7 => cr2
  | 8 => cr0
  | 9 => cr1
  | 10 => cr3
  | 11 => cr4
  | 12 => crA
  | 13 => cr2
  | 14 => cr4
  | 15 => cr5
  | 16 => cr0
  | 17 => cr1
  | 18 => crA
  | 19 => cr2
  | 20 => cr3
  | 21 => cr4
  | 22 => cr4
  | 23 => cr5
  | 24 => cr1
  | 25 => cr6
  | 26 => cr4
  | 27 => crB
  | 28 => cr4
  | 29 => crB
  | 30 => cr7
  | 31 => cr8
  | 32 => cr0
  | 33 => cr3
  | 34 => cr1
  | 35 => cr4
  | 36 => cr1
  | 37 => cr4
  | 38 => cr6
  | 39 => crB
  | 40 => crA
  | 41 => cr4
  | 42 => cr4
  | 43 => cr7
  | 44 => cr2
  | 45 => cr5
  | 46 => crB
  | 47 => cr8
  | 48 => crA
  | 49 => cr4
  | 50 => cr2
  | 51 => cr5
  | 52 => cr4
  | 53 => cr7
  | 54 => crB
  | 55 => cr8
  | 56 => cr2
  | 57 => crB
  | 58 => cr5
  | 59 => cr8
  | 60 => cr5
  | 61 => cr8
  | 62 => cr8
  | 63 => cr9
  | _ => crZero


def permOfCode : Nat → Fin 6
  | 0 => ⟨0, by norm_num⟩
  | 1 => ⟨0, by norm_num⟩
  | 2 => ⟨1, by norm_num⟩
  | 3 => ⟨0, by norm_num⟩
  | 4 => ⟨5, by norm_num⟩
  | 5 => ⟨2, by norm_num⟩
  | 6 => ⟨0, by norm_num⟩
  | 7 => ⟨0, by norm_num⟩
  | 8 => ⟨1, by norm_num⟩
  | 9 => ⟨5, by norm_num⟩
  | 10 => ⟨0, by norm_num⟩
  | 11 => ⟨0, by norm_num⟩
  | 12 => ⟨5, by norm_num⟩
  | 13 => ⟨5, by norm_num⟩
  | 14 => ⟨5, by norm_num⟩
  | 15 => ⟨0, by norm_num⟩
  | 16 => ⟨5, by norm_num⟩
  | 17 => ⟨1, by norm_num⟩
  | 18 => ⟨5, by norm_num⟩
  | 19 => ⟨1, by norm_num⟩
  | 20 => ⟨4, by norm_num⟩
  | 21 => ⟨3, by norm_num⟩
  | 22 => ⟨4, by norm_num⟩
  | 23 => ⟨4, by norm_num⟩
  | 24 => ⟨0, by norm_num⟩
  | 25 => ⟨0, by norm_num⟩
  | 26 => ⟨5, by norm_num⟩
  | 27 => ⟨2, by norm_num⟩
  | 28 => ⟨4, by norm_num⟩
  | 29 => ⟨0, by norm_num⟩
  | 30 => ⟨0, by norm_num⟩
  | 31 => ⟨0, by norm_num⟩
  | 32 => ⟨0, by norm_num⟩
  | 33 => ⟨1, by norm_num⟩
  | 34 => ⟨5, by norm_num⟩
  | 35 => ⟨1, by norm_num⟩
  | 36 => ⟨1, by norm_num⟩
  | 37 => ⟨2, by norm_num⟩
  | 38 => ⟨0, by norm_num⟩
  | 39 => ⟨5, by norm_num⟩
  | 40 => ⟨0, by norm_num⟩
  | 41 => ⟨1, by norm_num⟩
  | 42 => ⟨0, by norm_num⟩
  | 43 => ⟨5, by norm_num⟩
  | 44 => ⟨1, by norm_num⟩
  | 45 => ⟨1, by norm_num⟩
  | 46 => ⟨2, by norm_num⟩
  | 47 => ⟨5, by norm_num⟩
  | 48 => ⟨2, by norm_num⟩
  | 49 => ⟨2, by norm_num⟩
  | 50 => ⟨5, by norm_num⟩
  | 51 => ⟨1, by norm_num⟩
  | 52 => ⟨3, by norm_num⟩
  | 53 => ⟨1, by norm_num⟩
  | 54 => ⟨0, by norm_num⟩
  | 55 => ⟨1, by norm_num⟩
  | 56 => ⟨0, by norm_num⟩
  | 57 => ⟨5, by norm_num⟩
  | 58 => ⟨0, by norm_num⟩
  | 59 => ⟨5, by norm_num⟩
  | 60 => ⟨4, by norm_num⟩
  | 61 => ⟨1, by norm_num⟩
  | 62 => ⟨0, by norm_num⟩
  | 63 => ⟨0, by norm_num⟩
  | _ => 0


def revOfCode : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => true
  | 6 => false
  | 7 => false
  | 8 => true
  | 9 => false
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => false
  | 15 => false
  | 16 => true
  | 17 => false
  | 18 => true
  | 19 => false
  | 20 => false
  | 21 => true
  | 22 => true
  | 23 => true
  | 24 => true
  | 25 => false
  | 26 => true
  | 27 => true
  | 28 => false
  | 29 => true
  | 30 => false
  | 31 => false
  | 32 => true
  | 33 => false
  | 34 => true
  | 35 => false
  | 36 => true
  | 37 => true
  | 38 => true
  | 39 => true
  | 40 => true
  | 41 => true
  | 42 => true
  | 43 => false
  | 44 => true
  | 45 => true
  | 46 => false
  | 47 => false
  | 48 => false
  | 49 => false
  | 50 => true
  | 51 => false
  | 52 => false
  | 53 => false
  | 54 => false
  | 55 => false
  | 56 => true
  | 57 => false
  | 58 => true
  | 59 => true
  | 60 => false
  | 61 => true
  | 62 => true
  | 63 => false
  | _ => false

def customIdx (p : Fin 6) (r : Bool) (i : Fin 6) : Fin 6 :=
  if r then idxRev p i else idxNoRev p i

def customAct (p : Fin 6) (r : Bool) (c : Fin 6 → Bool) : Fin 6 → Bool :=
  fun i => c (customIdx p r i)

def revC2 (r : Bool) : C2 := if r then Equiv.swap 0 1 else 1
noncomputable def groupOf (p : Fin 6) (r : Bool) : G3Paper := (Zpd.w p, revC2 r)

/-- The computable table action is exactly the accepted corrected action. -/
lemma customIdx_correct (p : Fin 6) (r : Bool) (i : Fin 6) :
    (g3IdxEquiv (groupOf p r)).symm i = customIdx p r i := by
  rw [Equiv.symm_apply_eq]
  apply paperPermEquiv3.injective
  rw [g3IdxEquiv_apply, Equiv.apply_symm_apply]
  fin_cases p <;> cases r <;> fin_cases i <;>
    ext j <;> fin_cases j <;>
    simp [paperPermEquiv3_apply, paperPerm3, lexInv3, groupOf, revC2, customIdx,
      idxNoRev, idxRev, revPow3_one, revPow3_swap, Equiv.Perm.mul_apply,
      Fin.revPerm]

lemma coeffOfBits_customAct (p : Fin 6) (r : Bool) (c : Fin 6 → Bool) :
    coeffOfBits (F := ZMod 2) (customAct p r c) =
      actG3 (groupOf p r) (coeffOfBits (F := ZMod 2) c) := by
  funext i
  simp only [customAct, coeffOfBits, actG3]
  rw [customIdx_correct]

/-- Binary code of a six-bit coefficient vector, with bit `i` in position `i`. -/
def codeBits (c : Fin 6 → Bool) : Nat :=
  (if c 0 then 1 else 0) + 2 * (if c 1 then 1 else 0) +
    4 * (if c 2 then 1 else 0) + 8 * (if c 3 then 1 else 0) +
    16 * (if c 4 then 1 else 0) + 32 * (if c 5 then 1 else 0)

/-- Kernel check of all 64 representative/group-element table entries. -/
def classificationCheck : Bool :=
  Zpd.FZPDM2.Bits4.allBits 6 fun c =>
    Zpd.FZPDM2.Bits4.allFin 6 fun i =>
      Zpd.FZPDM2.LieBoundary.boolEq
        (customAct (permOfCode (codeBits c)) (revOfCode (codeBits c))
          (censusBits (repOfCode (codeBits c))) i) (c i)

lemma classificationCheck_true : classificationCheck = true := by rfl

lemma customAct_table (c : Fin 6 → Bool) :
    customAct (permOfCode (codeBits c)) (revOfCode (codeBits c))
      (censusBits (repOfCode (codeBits c))) = c := by
  have h := Zpd.FZPDM2.Bits4.allBits_spec classificationCheck_true c
  funext i
  exact Zpd.FZPDM2.LieBoundary.boolEq_true
    (Zpd.FZPDM2.Bits4.allFin_spec h i)

/-- Every binary coefficient vector is in the tabulated corrected orbit. -/
lemma classify_bits (c : Fin 6 → Bool) :
    ∃ k : CensusRep, SameG3OrbitPaper (coeffOfBits (F := ZMod 2) c)
      (coeffOfBits (F := ZMod 2) (censusBits k)) := by
  let p := permOfCode (codeBits c)
  let r := revOfCode (codeBits c)
  let k := repOfCode (codeBits c)
  have hcustom : customAct p r (censusBits k) = c := by
    exact customAct_table c
  have hfield : actG3 (groupOf p r) (coeffOfBits (F := ZMod 2) (censusBits k)) =
      coeffOfBits (F := ZMod 2) c := by
    rw [← coeffOfBits_customAct, hcustom]
  refine ⟨k, ?_⟩
  rw [← hfield]
  exact eqvGen_actG3 (groupOf p r) (coeffOfBits (F := ZMod 2) (censusBits k))

lemma zmod2_eq_zero_or_one_local (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The Boolean bits of a binary field vector. -/
def bitsOfZMod2 (α : P3c (ZMod 2)) : Fin 6 → Bool :=
  fun i => if α i = 0 then false else true

lemma coeffOfBits_bitsOfZMod2 (α : P3c (ZMod 2)) :
    coeffOfBits (F := ZMod 2) (bitsOfZMod2 α) = α := by
  funext i
  rcases zmod2_eq_zero_or_one_local (α i) with hi | hi
  · simp [bitsOfZMod2, coeffOfBits, bitF, hi]
  · simp [bitsOfZMod2, coeffOfBits, bitF, hi]

/-- Classification of an arbitrary binary coefficient vector. -/
lemma classify_zmod (α : P3c (ZMod 2)) :
    ∃ k : CensusRep, SameG3OrbitPaper α
      (coeffOfBits (F := ZMod 2) (censusBits k)) := by
  rw [← coeffOfBits_bitsOfZMod2 α]
  exact classify_bits (bitsOfZMod2 α)

end Zpd.FZPDM2.F2CensusM10
