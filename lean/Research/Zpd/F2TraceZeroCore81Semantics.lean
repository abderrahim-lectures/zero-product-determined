import Research.Zpd.F2TraceZeroCore81Data

/-! Semantic bridge for the compact 81-row certificate data. -/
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

/-- The Boolean coefficient decoder denotes the stated mask. -/
lemma coeffOfBits4_certBits :
    coeffOfBits4 (F := F2) certBits = certAlpha := by
  exact (maskCoeff_eq_coeffOfBits4 certMask).symm

/-- Successful zero-row checks give actual zero quadruples. -/
lemma eval4_certZ_of_checks (hzero : ∀ i, zeroCheckRow i = true) (i : Fin 81) :
    eval4 certAlpha (codedMat (certZ i)) = 0 := by
  have hbit : evalBit4 certBits (certBit i) = zeroBit :=
    bitMatEq_true (hzero i)
  have h := evalP4_coeffOfBits4 (F := F2) certBits (certBit i)
  rw [coeffOfBits4_certBits, hbit, matBits_zeroBit] at h
  exact h

/-- Successful coordinate checks identify the packed matrix with the semantic
coordinate rows required by `CoreCompletion`. -/
lemma certMinor_def_of_checks (hminor : ∀ i, minorSpecCheckRow i = true)
    (i q : Fin 81) :
    certMinorF i q = codedRow (certZ i) (triTuple q) := by
  have h := boolEq_true (allFin_spec (hminor i) q)
  change bitF (F := F2) (certMinorBool i q) =
    bitF (F := F2) (coordVBit (triTuple q) (certZ i))
  rw [h]

/-- Boolean products cast to ordinary products over `ZMod 2`. -/
lemma bitF_boolDot81 (a b : Fin 81 → Bool) :
    bitF (F := F2) (boolDot81 a b) =
      ∑ k : Fin 81, bitF (F := F2) (a k) * bitF (F := F2) (b k) := by
  rw [boolDot81, bitF_xorFin]
  apply Finset.sum_congr rfl
  intro k _hk
  exact (bitF_mul (F := F2) (a k) (b k)).symm

/-- The Boolean identity casts to the matrix identity. -/
lemma bitF_boolIdentity81 (i j : Fin 81) :
    bitF (F := F2) (boolIdentity81 i j) =
      (1 : Matrix (Fin 81) (Fin 81) F2) i j := by
  by_cases h : i = j
  · subst j
    simp only [boolIdentity81, Matrix.one_apply, if_pos, bitF, ite_true]
  · simp only [boolIdentity81, Matrix.one_apply, h, if_neg, bitF,
      Bool.false_eq_true, ↓reduceIte]

/-- One Boolean product entry casts to the ordinary matrix product. -/
lemma bitF_certProduct (i j : Fin 81) :
    bitF (F := F2)
        (boolDot81 (certLeftBool i) (fun k => certMinorBool k j)) =
      (certLeftF * certMinorF) i j := by
  rw [boolDot81, bitF_xorFin, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  change bitF (F := F2) (certLeftBool i k && certMinorBool k j) =
    bitF (F := F2) (certLeftBool i k) * bitF (F := F2) (certMinorBool k j)
  rw [bitF_mul]

/-- Successful inverse-row checks prove the genuine matrix left inverse. -/
lemma certLeft_mul_minor_of_checks (hinv : ∀ i, inverseCheckRow i = true) :
    certLeftF * certMinorF = 1 := by
  ext i j
  rw [← bitF_certProduct, ← bitF_boolIdentity81]
  have hcheck := allFin_spec (hinv i) j
  rw [boolEq_true hcheck]

/-- Package three independently checked row families as a core completion. -/
def completionOfChecks (hzero : ∀ i, zeroCheckRow i = true)
    (hminor : ∀ i, minorSpecCheckRow i = true)
    (hinv : ∀ i, inverseCheckRow i = true) : CoreCompletion certAlpha where
  Z := certZ
  minor := certMinorF
  left := certLeftF
  zero := eval4_certZ_of_checks hzero
  minor_def := certMinor_def_of_checks hminor
  leftInverse := certLeft_mul_minor_of_checks hinv

#print axioms Zpd.FzpdM2.F2TraceZeroCore.coeffOfBits4_certBits
#print axioms Zpd.FzpdM2.F2TraceZeroCore.eval4_certZ_of_checks
#print axioms Zpd.FzpdM2.F2TraceZeroCore.certMinor_def_of_checks
#print axioms Zpd.FzpdM2.F2TraceZeroCore.bitF_boolDot81
#print axioms Zpd.FzpdM2.F2TraceZeroCore.bitF_boolIdentity81
#print axioms Zpd.FzpdM2.F2TraceZeroCore.certLeft_mul_minor_of_checks
#print axioms Zpd.FzpdM2.F2TraceZeroCore.completionOfChecks

end Zpd.FzpdM2.F2TraceZeroCore
