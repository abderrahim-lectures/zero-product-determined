import Research.Zpd.V0F3Neg073Data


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
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

local notation "F3" => ZMod 3

/-- The canonical representative is scalar blind. -/
lemma ac_cast : ∀ j, (ac j : F3) = α j := by
  intro j
  fin_cases j <;> rfl

/-- All four single contractions of representative 73 vanish. -/
lemma alpha_memV0 : MemV0 F3 α := by
  rw [Zpd.FZPDM2.V0Dim.memV0_iff_contractCoeff_eq_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Five restricted coordinate points used for the evaluation separator. -/
def sepR : Fin 5 → Fin 81 := ![4,5,15,16,17]

/-- The same five points in the full 256-coordinate indexing. -/
def sepQ : Fin 5 → Fin 256 := ![90,91,109,110,111]

/-- The full and restricted codes decode to the same coordinate points. -/
lemma sep_fullCode (i : Fin 5) :
    fullCode (sepQ i) = fullPointCode (restrictedDigit (sepR i)) := by
  fin_cases i <;> exact of_decide_eq_true rfl

/-- Values of the four output forms and the witness at the five points. -/
def sepFiveCode : Fin 5 → Fin 5 → Nat := ![![1,0,0,0,0],![0,2,1,0,0],![0,0,0,2,0],![1,0,0,0,2],![0,2,2,0,0]]

/-- The coded evaluation matrix is exactly `sepFiveCode`. -/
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

/-- The output-coordinate submatrix of the separator data. -/
abbrev sepOutputCode := sepFiveCode

/-- Output-coordinate values agree with the coded matrix. -/
lemma sep_output_code (j i : Fin 5) :
    evalFiveCode ac ts (sepQ i) j = sepOutputCode j i := sep_five_code j i

/-- The witness row of the separator data. -/
def sepWitnessCode : Fin 5 → Nat := sepFiveCode 4

/-- Witness values agree with the last coded row. -/
lemma sep_witness_code (i : Fin 5) :
    evalFiveCode ac ts (sepQ i) 4 = sepWitnessCode i := sep_five_code 4 i

/-- Left separator coefficients killing all four output coordinates. -/
def sepC : Fin 5 → F3 := ![0,1,1,0,0]

/-- Semantic matrix points attached to the five full codes. -/
def sepZ (i : Fin 5) : Fin 4 → M2 F3 := fullPoint (digit4 (sepQ i))

/-- Coded evaluations cast to the five semantic forms at `sepZ`. -/
lemma sep_eval (i j : Fin 5) :
    (evalFiveCode ac ts (sepQ i) j : F3) = fiveForms α ts j (sepZ i) := by
  exact cast_evalFiveCode ac_cast ts (sepQ i) j

/-- The separator combination kills every output-coordinate form. -/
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

/-- The same separator combination has nonzero value on the witness. -/
lemma separator_witness : ∑ i, sepC i * wForm ts (sepZ i) ≠ 0 := by
  change ∑ i, sepC i * fiveForms α ts 4 (sepZ i) ≠ 0
  have heq : (∑ i, sepC i * fiveForms α ts 4 (sepZ i)) =
      ∑ i, sepC i * (sepWitnessCode i : F3) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← sep_witness_code, sep_eval]
  rw [heq]
  exact of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
