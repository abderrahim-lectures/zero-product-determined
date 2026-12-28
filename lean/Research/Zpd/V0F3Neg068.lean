import Research.Zpd.V0F3Neg068Separator
import Research.Zpd.V0F3Neg068Slice00_0
import Research.Zpd.V0F3Neg068Slice00_1
import Research.Zpd.V0F3Neg068Slice00_2
import Research.Zpd.V0F3Neg068Slice00_3
import Research.Zpd.V0F3Neg068Slice01_0
import Research.Zpd.V0F3Neg068Slice01_1
import Research.Zpd.V0F3Neg068Slice01_2
import Research.Zpd.V0F3Neg068Slice01_3
import Research.Zpd.V0F3Neg068Slice02_0
import Research.Zpd.V0F3Neg068Slice02_1
import Research.Zpd.V0F3Neg068Slice02_2
import Research.Zpd.V0F3Neg068Slice02_3
import Research.Zpd.V0F3Neg068Slice03_0
import Research.Zpd.V0F3Neg068Slice03_1
import Research.Zpd.V0F3Neg068Slice03_2
import Research.Zpd.V0F3Neg068Slice03_3
import Research.Zpd.V0F3Neg068Slice04_0
import Research.Zpd.V0F3Neg068Slice04_1
import Research.Zpd.V0F3Neg068Slice04_2
import Research.Zpd.V0F3Neg068Slice04_3
import Research.Zpd.V0F3Neg068Slice05_0
import Research.Zpd.V0F3Neg068Slice05_1
import Research.Zpd.V0F3Neg068Slice05_2
import Research.Zpd.V0F3Neg068Slice05_3
import Research.Zpd.V0F3Neg068Slice06_0
import Research.Zpd.V0F3Neg068Slice06_1
import Research.Zpd.V0F3Neg068Slice06_2
import Research.Zpd.V0F3Neg068Slice06_3
import Research.Zpd.V0F3Neg068Slice07_0
import Research.Zpd.V0F3Neg068Slice07_1
import Research.Zpd.V0F3Neg068Slice07_2
import Research.Zpd.V0F3Neg068Slice07_3
import Research.Zpd.V0F3Neg068Slice08_0
import Research.Zpd.V0F3Neg068Slice08_1
import Research.Zpd.V0F3Neg068Slice08_2
import Research.Zpd.V0F3Neg068Slice08_3
import Research.Zpd.V0F3Neg068Slice09_0
import Research.Zpd.V0F3Neg068Slice09_1
import Research.Zpd.V0F3Neg068Slice09_2
import Research.Zpd.V0F3Neg068Slice09_3
import Research.Zpd.V0F3Neg068Slice10_0
import Research.Zpd.V0F3Neg068Slice10_1
import Research.Zpd.V0F3Neg068Slice10_2
import Research.Zpd.V0F3Neg068Slice10_3
import Research.Zpd.V0F3Neg068Slice11_0
import Research.Zpd.V0F3Neg068Slice11_1
import Research.Zpd.V0F3Neg068Slice11_2
import Research.Zpd.V0F3Neg068Slice11_3
import Research.Zpd.V0F3Neg068Slice12_0
import Research.Zpd.V0F3Neg068Slice12_1
import Research.Zpd.V0F3Neg068Slice12_2
import Research.Zpd.V0F3Neg068Slice12_3
import Research.Zpd.V0F3Neg068Slice13_0
import Research.Zpd.V0F3Neg068Slice13_1
import Research.Zpd.V0F3Neg068Slice13_2
import Research.Zpd.V0F3Neg068Slice13_3

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.V0Dim
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068

open Sparse

local notation "F3" => ZMod 3

/-- Declaration `factor_check_0` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_0 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 0 j k)
      (wnorm 0) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_0_0 k
  · exact factor_check_0_1 k
  · exact factor_check_0_2 k
  · exact factor_check_0_3 k
  · exact factor_check_0_4 k
  · exact factor_check_0_5 k
  · exact factor_check_0_6 k
  · exact factor_check_0_7 k
  · exact factor_check_0_8 k
  · exact factor_check_0_9 k
  · exact factor_check_0_10 k
  · exact factor_check_0_11 k
  · exact factor_check_0_12 k
  · exact factor_check_0_13 k

/-- Declaration `factor_check_1` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_1 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 1 j k)
      (wnorm 1) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_1_0 k
  · exact factor_check_1_1 k
  · exact factor_check_1_2 k
  · exact factor_check_1_3 k
  · exact factor_check_1_4 k
  · exact factor_check_1_5 k
  · exact factor_check_1_6 k
  · exact factor_check_1_7 k
  · exact factor_check_1_8 k
  · exact factor_check_1_9 k
  · exact factor_check_1_10 k
  · exact factor_check_1_11 k
  · exact factor_check_1_12 k
  · exact factor_check_1_13 k

/-- Declaration `factor_check_2` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_2 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 2 j k)
      (wnorm 2) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_2_0 k
  · exact factor_check_2_1 k
  · exact factor_check_2_2 k
  · exact factor_check_2_3 k
  · exact factor_check_2_4 k
  · exact factor_check_2_5 k
  · exact factor_check_2_6 k
  · exact factor_check_2_7 k
  · exact factor_check_2_8 k
  · exact factor_check_2_9 k
  · exact factor_check_2_10 k
  · exact factor_check_2_11 k
  · exact factor_check_2_12 k
  · exact factor_check_2_13 k

/-- Declaration `factor_check_3` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_3 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 3 j k)
      (wnorm 3) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_3_0 k
  · exact factor_check_3_1 k
  · exact factor_check_3_2 k
  · exact factor_check_3_3 k
  · exact factor_check_3_4 k
  · exact factor_check_3_5 k
  · exact factor_check_3_6 k
  · exact factor_check_3_7 k
  · exact factor_check_3_8 k
  · exact factor_check_3_9 k
  · exact factor_check_3_10 k
  · exact factor_check_3_11 k
  · exact factor_check_3_12 k
  · exact factor_check_3_13 k

/-- Declaration `factor_check_4` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_4 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 4 j k)
      (wnorm 4) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_4_0 k
  · exact factor_check_4_1 k
  · exact factor_check_4_2 k
  · exact factor_check_4_3 k
  · exact factor_check_4_4 k
  · exact factor_check_4_5 k
  · exact factor_check_4_6 k
  · exact factor_check_4_7 k
  · exact factor_check_4_8 k
  · exact factor_check_4_9 k
  · exact factor_check_4_10 k
  · exact factor_check_4_11 k
  · exact factor_check_4_12 k
  · exact factor_check_4_13 k

/-- Declaration `factor_check_5` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_5 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 5 j k)
      (wnorm 5) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_5_0 k
  · exact factor_check_5_1 k
  · exact factor_check_5_2 k
  · exact factor_check_5_3 k
  · exact factor_check_5_4 k
  · exact factor_check_5_5 k
  · exact factor_check_5_6 k
  · exact factor_check_5_7 k
  · exact factor_check_5_8 k
  · exact factor_check_5_9 k
  · exact factor_check_5_10 k
  · exact factor_check_5_11 k
  · exact factor_check_5_12 k
  · exact factor_check_5_13 k

/-- Declaration `factor_check_6` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_6 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 6 j k)
      (wnorm 6) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_6_0 k
  · exact factor_check_6_1 k
  · exact factor_check_6_2 k
  · exact factor_check_6_3 k
  · exact factor_check_6_4 k
  · exact factor_check_6_5 k
  · exact factor_check_6_6 k
  · exact factor_check_6_7 k
  · exact factor_check_6_8 k
  · exact factor_check_6_9 k
  · exact factor_check_6_10 k
  · exact factor_check_6_11 k
  · exact factor_check_6_12 k
  · exact factor_check_6_13 k

/-- Declaration `factor_check_7` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_7 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 7 j k)
      (wnorm 7) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_7_0 k
  · exact factor_check_7_1 k
  · exact factor_check_7_2 k
  · exact factor_check_7_3 k
  · exact factor_check_7_4 k
  · exact factor_check_7_5 k
  · exact factor_check_7_6 k
  · exact factor_check_7_7 k
  · exact factor_check_7_8 k
  · exact factor_check_7_9 k
  · exact factor_check_7_10 k
  · exact factor_check_7_11 k
  · exact factor_check_7_12 k
  · exact factor_check_7_13 k

/-- Declaration `factor_check_8` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_8 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 8 j k)
      (wnorm 8) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_8_0 k
  · exact factor_check_8_1 k
  · exact factor_check_8_2 k
  · exact factor_check_8_3 k
  · exact factor_check_8_4 k
  · exact factor_check_8_5 k
  · exact factor_check_8_6 k
  · exact factor_check_8_7 k
  · exact factor_check_8_8 k
  · exact factor_check_8_9 k
  · exact factor_check_8_10 k
  · exact factor_check_8_11 k
  · exact factor_check_8_12 k
  · exact factor_check_8_13 k

/-- Declaration `factor_check_9` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_9 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 9 j k)
      (wnorm 9) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_9_0 k
  · exact factor_check_9_1 k
  · exact factor_check_9_2 k
  · exact factor_check_9_3 k
  · exact factor_check_9_4 k
  · exact factor_check_9_5 k
  · exact factor_check_9_6 k
  · exact factor_check_9_7 k
  · exact factor_check_9_8 k
  · exact factor_check_9_9 k
  · exact factor_check_9_10 k
  · exact factor_check_9_11 k
  · exact factor_check_9_12 k
  · exact factor_check_9_13 k

/-- Declaration `factor_check_10` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_10 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 10 j k)
      (wnorm 10) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_10_0 k
  · exact factor_check_10_1 k
  · exact factor_check_10_2 k
  · exact factor_check_10_3 k
  · exact factor_check_10_4 k
  · exact factor_check_10_5 k
  · exact factor_check_10_6 k
  · exact factor_check_10_7 k
  · exact factor_check_10_8 k
  · exact factor_check_10_9 k
  · exact factor_check_10_10 k
  · exact factor_check_10_11 k
  · exact factor_check_10_12 k
  · exact factor_check_10_13 k

/-- Declaration `factor_check_11` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_11 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 11 j k)
      (wnorm 11) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_11_0 k
  · exact factor_check_11_1 k
  · exact factor_check_11_2 k
  · exact factor_check_11_3 k
  · exact factor_check_11_4 k
  · exact factor_check_11_5 k
  · exact factor_check_11_6 k
  · exact factor_check_11_7 k
  · exact factor_check_11_8 k
  · exact factor_check_11_9 k
  · exact factor_check_11_10 k
  · exact factor_check_11_11 k
  · exact factor_check_11_12 k
  · exact factor_check_11_13 k

/-- Declaration `factor_check_12` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_12 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 12 j k)
      (wnorm 12) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_12_0 k
  · exact factor_check_12_1 k
  · exact factor_check_12_2 k
  · exact factor_check_12_3 k
  · exact factor_check_12_4 k
  · exact factor_check_12_5 k
  · exact factor_check_12_6 k
  · exact factor_check_12_7 k
  · exact factor_check_12_8 k
  · exact factor_check_12_9 k
  · exact factor_check_12_10 k
  · exact factor_check_12_11 k
  · exact factor_check_12_12 k
  · exact factor_check_12_13 k

/-- Declaration `factor_check_13` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_13 : ∀ (j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor 13 j k)
      (wnorm 13) (wnorm j) (wnorm k) = true := by
  intro j k
  fin_cases j
  · exact factor_check_13_0 k
  · exact factor_check_13_1 k
  · exact factor_check_13_2 k
  · exact factor_check_13_3 k
  · exact factor_check_13_4 k
  · exact factor_check_13_5 k
  · exact factor_check_13_6 k
  · exact factor_check_13_7 k
  · exact factor_check_13_8 k
  · exact factor_check_13_9 k
  · exact factor_check_13_10 k
  · exact factor_check_13_11 k
  · exact factor_check_13_12 k
  · exact factor_check_13_13 k

/-- Declaration `factor_check_all` for the sparse V0/F3 representative-68 certificate. -/
lemma factor_check_all : ∀ (i j k : Fin 14),
    factorTensor81CoordBool sparseEntries ts (factor i j k)
      (wnorm i) (wnorm j) (wnorm k) = true := by
  intro i j k
  fin_cases i
  · exact factor_check_0 j k
  · exact factor_check_1 j k
  · exact factor_check_2 j k
  · exact factor_check_3 j k
  · exact factor_check_4 j k
  · exact factor_check_5 j k
  · exact factor_check_6 j k
  · exact factor_check_7 j k
  · exact factor_check_8 j k
  · exact factor_check_9 j k
  · exact factor_check_10 j k
  · exact factor_check_11 j k
  · exact factor_check_12 j k
  · exact factor_check_13 j k

/-- Declaration `terms_zero` for the sparse V0/F3 representative-68 certificate. -/
lemma terms_zero (x : Fin 4 → M2 F3) (hx : eval4 α x = 0) : wForm ts x = 0 := by
  apply zeroPreserving_of_wnormRowFactors alpha_memV0 ac_cast ts factor ?_ x hx
  intro i j k r
  apply factorTensor81CoordBool_spec ac_cast sparseEntries tensor sparseEntries_spec tensor_spec _ r
  exact factor_check_all i j k

/-- Canonical representative 68 is negative over `ZMod 3`. -/
theorem rep68_negative : ¬ IsFZPD4 α :=
  not_isFZPD4_of_zeroPreserving_separator terms_zero sepZ sepC separator_output separator_witness

#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.factor_check_all
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.terms_zero
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.rep68_negative

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068
