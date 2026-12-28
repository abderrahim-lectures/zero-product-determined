import M11FS6Data
import M11FactorSoundness
import M11FS6Factor0Checks0L0
import M11FS6Factor0Checks0L1
import M11FS6Factor0Checks0L2
import M11FS6Factor0Checks0L3
import M11FS6Factor0Checks0L4
import M11FS6Factor0Checks1L0
import M11FS6Factor0Checks1L1
import M11FS6Factor0Checks1L2
import M11FS6Factor0Checks1L3
import M11FS6Factor0Checks1L4
import M11FS6Factor0Checks2L0
import M11FS6Factor0Checks2L1
import M11FS6Factor0Checks2L2
import M11FS6Factor0Checks2L3
import M11FS6Factor0Checks2L4
import M11FS6Factor0Checks3L0
import M11FS6Factor0Checks3L1
import M11FS6Factor0Checks3L2
import M11FS6Factor0Checks3L3
import M11FS6Factor0Checks3L4
import M11FS6Factor0Checks4L0
import M11FS6Factor0Checks4L1
import M11FS6Factor0Checks4L2
import M11FS6Factor0Checks4L3
import M11FS6Factor0Checks4L4
import M11FS6Factor0Checks5L0
import M11FS6Factor0Checks5L1
import M11FS6Factor0Checks5L2
import M11FS6Factor0Checks5L3
import M11FS6Factor0Checks5L4
import M11FS6Factor0Checks6L0
import M11FS6Factor0Checks6L1
import M11FS6Factor0Checks6L2
import M11FS6Factor0Checks6L3
import M11FS6Factor0Checks6L4
import M11FS6Factor0Checks7L0
import M11FS6Factor0Checks7L1
import M11FS6Factor0Checks7L2
import M11FS6Factor0Checks7L3
import M11FS6Factor0Checks7L4
import M11FS6Factor0Checks8L0
import M11FS6Factor1Checks0L0
import M11FS6Factor1Checks0L1
import M11FS6Factor1Checks0L2
import M11FS6Factor1Checks0L3
import M11FS6Factor1Checks0L4
import M11FS6Factor1Checks1L0
import M11FS6Factor1Checks1L1
import M11FS6Factor1Checks1L2
import M11FS6Factor1Checks1L3
import M11FS6Factor1Checks1L4
import M11FS6Factor1Checks2L0
import M11FS6Factor1Checks2L1
import M11FS6Factor1Checks2L2
import M11FS6Factor1Checks2L3
import M11FS6Factor1Checks2L4
import M11FS6Factor1Checks3L0
import M11FS6Factor1Checks3L1
import M11FS6Factor1Checks3L2
import M11FS6Factor1Checks3L3
import M11FS6Factor1Checks3L4
import M11FS6Factor1Checks4L0
import M11FS6Factor1Checks4L1
import M11FS6Factor1Checks4L2
import M11FS6Factor1Checks4L3
import M11FS6Factor1Checks4L4
import M11FS6Factor1Checks5L0
import M11FS6Factor1Checks5L1
import M11FS6Factor1Checks5L2
import M11FS6Factor1Checks5L3
import M11FS6Factor1Checks5L4
import M11FS6Factor1Checks6L0
import M11FS6Factor1Checks6L1
import M11FS6Factor1Checks6L2
import M11FS6Factor1Checks6L3
import M11FS6Factor1Checks6L4
import M11FS6Factor1Checks7L0
import M11FS6Factor1Checks7L1
import M11FS6Factor1Checks7L2
import M11FS6Factor1Checks7L3
import M11FS6Factor1Checks7L4
import M11FS6Factor1Checks8L0

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Zpd.FzpdM2.ExamplesF3.FS6
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fs6coeff (ZMod 3)

/-- Assemble every fixed-first-matrix check for witness 0. -/
lemma factor0Outer_true (i : NormRep) : factorCheckOuter0 i = true := by
  cases i with
  | zero => exact factor0_check_0
  | slot0 a b c =>
      fin_cases a
      · fin_cases b
        · fin_cases c
          · exact factor0_check_1
          · exact factor0_check_2
          · exact factor0_check_3
        · fin_cases c
          · exact factor0_check_4
          · exact factor0_check_5
          · exact factor0_check_6
        · fin_cases c
          · exact factor0_check_7
          · exact factor0_check_8
          · exact factor0_check_9
      · fin_cases b
        · fin_cases c
          · exact factor0_check_10
          · exact factor0_check_11
          · exact factor0_check_12
        · fin_cases c
          · exact factor0_check_13
          · exact factor0_check_14
          · exact factor0_check_15
        · fin_cases c
          · exact factor0_check_16
          · exact factor0_check_17
          · exact factor0_check_18
      · fin_cases b
        · fin_cases c
          · exact factor0_check_19
          · exact factor0_check_20
          · exact factor0_check_21
        · fin_cases c
          · exact factor0_check_22
          · exact factor0_check_23
          · exact factor0_check_24
        · fin_cases c
          · exact factor0_check_25
          · exact factor0_check_26
          · exact factor0_check_27
  | slot1 a b =>
      fin_cases a
      · fin_cases b
        · exact factor0_check_28
        · exact factor0_check_29
        · exact factor0_check_30
      · fin_cases b
        · exact factor0_check_31
        · exact factor0_check_32
        · exact factor0_check_33
      · fin_cases b
        · exact factor0_check_34
        · exact factor0_check_35
        · exact factor0_check_36
  | slot2 a =>
      fin_cases a
      · exact factor0_check_37
      · exact factor0_check_38
      · exact factor0_check_39
  | slot3 => exact factor0_check_40

/-- All scalar row-factor identities for witness 0. -/
lemma factor0_all (i j k : NormRep) (r : Fin 4) :
    rowComb (factorU0 i j k) (sliceVec αcode (normOfV i) (normOfV j) (normOfV k)) r =
      ellTerms witness0 (normOfV i) (normOfV j) (normOfV k) r := by
  exact factorCheck0_spec
    (allNorm_spec (allNorm_spec (factor0Outer_true i) j) k) r

/-- The stored witness 0 vanishes on every zero of the form. -/
lemma witness0_zero {x : Fin 4 → M2 F3} (hx : eval4 α x = 0) :
    formOfTerms witness0 x = 0 := by
  exact zeroPreserving_of_tableRowFactors αcode αcode_spec witness0 factorU0
    (fun i j k r => factor0_all i j k r) x hx

/-- Assemble every fixed-first-matrix check for witness 1. -/
lemma factor1Outer_true (i : NormRep) : factorCheckOuter1 i = true := by
  cases i with
  | zero => exact factor1_check_0
  | slot0 a b c =>
      fin_cases a
      · fin_cases b
        · fin_cases c
          · exact factor1_check_1
          · exact factor1_check_2
          · exact factor1_check_3
        · fin_cases c
          · exact factor1_check_4
          · exact factor1_check_5
          · exact factor1_check_6
        · fin_cases c
          · exact factor1_check_7
          · exact factor1_check_8
          · exact factor1_check_9
      · fin_cases b
        · fin_cases c
          · exact factor1_check_10
          · exact factor1_check_11
          · exact factor1_check_12
        · fin_cases c
          · exact factor1_check_13
          · exact factor1_check_14
          · exact factor1_check_15
        · fin_cases c
          · exact factor1_check_16
          · exact factor1_check_17
          · exact factor1_check_18
      · fin_cases b
        · fin_cases c
          · exact factor1_check_19
          · exact factor1_check_20
          · exact factor1_check_21
        · fin_cases c
          · exact factor1_check_22
          · exact factor1_check_23
          · exact factor1_check_24
        · fin_cases c
          · exact factor1_check_25
          · exact factor1_check_26
          · exact factor1_check_27
  | slot1 a b =>
      fin_cases a
      · fin_cases b
        · exact factor1_check_28
        · exact factor1_check_29
        · exact factor1_check_30
      · fin_cases b
        · exact factor1_check_31
        · exact factor1_check_32
        · exact factor1_check_33
      · fin_cases b
        · exact factor1_check_34
        · exact factor1_check_35
        · exact factor1_check_36
  | slot2 a =>
      fin_cases a
      · exact factor1_check_37
      · exact factor1_check_38
      · exact factor1_check_39
  | slot3 => exact factor1_check_40

/-- All scalar row-factor identities for witness 1. -/
lemma factor1_all (i j k : NormRep) (r : Fin 4) :
    rowComb (factorU1 i j k) (sliceVec αcode (normOfV i) (normOfV j) (normOfV k)) r =
      ellTerms witness1 (normOfV i) (normOfV j) (normOfV k) r := by
  exact factorCheck1_spec
    (allNorm_spec (allNorm_spec (factor1Outer_true i) j) k) r

/-- The stored witness 1 vanishes on every zero of the form. -/
lemma witness1_zero {x : Fin 4 → M2 F3} (hx : eval4 α x = 0) :
    formOfTerms witness1 x = 0 := by
  exact zeroPreserving_of_tableRowFactors αcode αcode_spec witness1 factorU1
    (fun i j k r => factor1_all i j k r) x hx

end Zpd.FzpdM2.ExamplesF3.FS6
