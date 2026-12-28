import Research.Zpd.V0F3Neg068Data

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

local notation "F3" => ZMod 3

/-- Declaration `ac_cast` for the sparse V0/F3 representative-68 certificate. -/
lemma ac_cast : ∀ j, (ac j : F3) = α j := by
  intro j
  fin_cases j <;> rfl

/-- Declaration `alpha_memV0` for the sparse V0/F3 representative-68 certificate. -/
lemma alpha_memV0 : MemV0 F3 α := by
  rw [Zpd.FZPDM2.V0Dim.memV0_iff_contractCoeff_eq_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The five restricted coordinate codes giving an evaluation separator. -/
def sepR : Fin 5 → Fin 81 := ![4, 5, 14, 17, 23]

/-- The same points as full coordinate codes. -/
def sepQ : Fin 5 → Fin 256 := ![90, 91, 107, 111, 123]

/-- Declaration `sep_fullCode` for the sparse V0/F3 representative-68 certificate. -/
lemma sep_fullCode (i : Fin 5) :
    fullCode (sepQ i) = fullPointCode (restrictedDigit (sepR i)) := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- Values of all five forms at the five points. -/
def sepFiveCode : Fin 5 → Fin 5 → Nat :=
  ![![1,0,0,0,0], ![0,2,0,0,0], ![0,0,1,0,0], ![1,0,0,2,2], ![0,0,0,0,2]]

/-- Declaration `sep_five_code` for the sparse V0/F3 representative-68 certificate. -/
lemma sep_five_code (j i : Fin 5) :
    evalFiveCode ac ts (sepQ i) j = sepFiveCode j i := by
  fin_cases j
  · change evalVec ac (fullCode (sepQ i)) 0 = sepFiveCode 0 i
    rw [sep_fullCode, ← tensor_spec (sepR i)]
    fin_cases i <;> rfl
  · change evalVec ac (fullCode (sepQ i)) 1 = sepFiveCode 1 i
    rw [sep_fullCode, ← tensor_spec (sepR i)]
    fin_cases i <;> rfl
  · change evalVec ac (fullCode (sepQ i)) 2 = sepFiveCode 2 i
    rw [sep_fullCode, ← tensor_spec (sepR i)]
    fin_cases i <;> rfl
  · change evalVec ac (fullCode (sepQ i)) 3 = sepFiveCode 3 i
    rw [sep_fullCode, ← tensor_spec (sepR i)]
    fin_cases i <;> rfl
  · fin_cases i <;> rfl

/-- Declaration `sepOutputCode` for the sparse V0/F3 representative-68 certificate. -/
abbrev sepOutputCode := sepFiveCode

/-- Declaration `sep_output_code` for the sparse V0/F3 representative-68 certificate. -/
lemma sep_output_code (j i : Fin 5) :
    evalFiveCode ac ts (sepQ i) j = sepOutputCode j i := sep_five_code j i

/-- Declaration `sepWitnessCode` for the sparse V0/F3 representative-68 certificate. -/
def sepWitnessCode : Fin 5 → Nat := sepFiveCode 4

/-- Declaration `sep_witness_code` for the sparse V0/F3 representative-68 certificate. -/
lemma sep_witness_code (i : Fin 5) :
    evalFiveCode ac ts (sepQ i) 4 = sepWitnessCode i := sep_five_code 4 i

/-- Separator coefficients `(0,0,0,1,2)`. -/
def sepC : Fin 5 → F3 := ![0, 0, 0, 1, 2]

/-- The semantic points attached to `sepQ`. -/
def sepZ (i : Fin 5) : Fin 4 → M2 F3 := fullPoint (digit4 (sepQ i))

/-- Declaration `sep_eval` for the sparse V0/F3 representative-68 certificate. -/
lemma sep_eval (i j : Fin 5) :
    (evalFiveCode ac ts (sepQ i) j : F3) = fiveForms α ts j (sepZ i) := by
  exact cast_evalFiveCode ac_cast ts (sepQ i) j

/-- Declaration `separator_output` for the sparse V0/F3 representative-68 certificate. -/
lemma separator_output (r : Fin 4) : ∑ i, sepC i * ufBasis α r (sepZ i) = 0 := by
  fin_cases r
  · change ∑ i, sepC i * fiveForms α ts 0 (sepZ i) = 0
    calc
      _ = ∑ i, sepC i * (sepOutputCode 0 i : F3) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sep_output_code, sep_eval]
      _ = 0 := of_decide_eq_true rfl
  · change ∑ i, sepC i * fiveForms α ts 1 (sepZ i) = 0
    calc
      _ = ∑ i, sepC i * (sepOutputCode 1 i : F3) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sep_output_code, sep_eval]
      _ = 0 := of_decide_eq_true rfl
  · change ∑ i, sepC i * fiveForms α ts 2 (sepZ i) = 0
    calc
      _ = ∑ i, sepC i * (sepOutputCode 2 i : F3) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sep_output_code, sep_eval]
      _ = 0 := of_decide_eq_true rfl
  · change ∑ i, sepC i * fiveForms α ts 3 (sepZ i) = 0
    calc
      _ = ∑ i, sepC i * (sepOutputCode 3 i : F3) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sep_output_code, sep_eval]
      _ = 0 := of_decide_eq_true rfl

/-- Declaration `separator_witness` for the sparse V0/F3 representative-68 certificate. -/
lemma separator_witness : ∑ i, sepC i * wForm ts (sepZ i) ≠ 0 := by
  change ∑ i, sepC i * fiveForms α ts 4 (sepZ i) ≠ 0
  have heq : (∑ i, sepC i * fiveForms α ts 4 (sepZ i)) =
      ∑ i, sepC i * (sepWitnessCode i : F3) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← sep_witness_code, sep_eval]
  rw [heq]
  exact of_decide_eq_true rfl

#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.separator_output
#print axioms Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068.separator_witness

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068
