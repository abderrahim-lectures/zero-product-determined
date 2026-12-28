import M11FS3Data
import M11FS3FastData
import M11AllFinFast
import M11EvalFast

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace Zpd.FzpdM2.ExamplesF3.FS3.Lower
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.ExamplesF3.FS3
local notation "F3" => ZMod 3
local notation "α" => fs3coeff (ZMod 3)

/-! Kernel certificate block rows 24 through 31. -/

def zeroCheck_03 : Bool :=
  allFinFast 251 fun i =>
    if 24 ≤ i.val ∧ i.val < 32 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_03 : Bool :=
  allFinFast 251 fun i =>
    if 24 ≤ i.val ∧ i.val < 32 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_03_true : zeroCheck_03 = true := by
  rfl

lemma triCheck_03_true : triCheck_03 = true := by
  rfl

lemma zeroRow_24 : evalVec αcode (Zcodes ⟨24, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨24, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_24 (j : Fin 251) (hji : j < ⟨24, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨24, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨24, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_24 : evalDTerms (fastPsiTerms ⟨24, by norm_num⟩) (Zcodes ⟨24, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨24, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨24, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_25 : evalVec αcode (Zcodes ⟨25, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨25, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_25 (j : Fin 251) (hji : j < ⟨25, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨25, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨25, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_25 : evalDTerms (fastPsiTerms ⟨25, by norm_num⟩) (Zcodes ⟨25, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨25, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨25, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_26 : evalVec αcode (Zcodes ⟨26, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨26, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_26 (j : Fin 251) (hji : j < ⟨26, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨26, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨26, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_26 : evalDTerms (fastPsiTerms ⟨26, by norm_num⟩) (Zcodes ⟨26, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨26, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨26, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_27 : evalVec αcode (Zcodes ⟨27, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨27, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_27 (j : Fin 251) (hji : j < ⟨27, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨27, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨27, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_27 : evalDTerms (fastPsiTerms ⟨27, by norm_num⟩) (Zcodes ⟨27, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨27, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨27, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_28 : evalVec αcode (Zcodes ⟨28, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨28, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_28 (j : Fin 251) (hji : j < ⟨28, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨28, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨28, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_28 : evalDTerms (fastPsiTerms ⟨28, by norm_num⟩) (Zcodes ⟨28, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨28, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨28, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_29 : evalVec αcode (Zcodes ⟨29, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨29, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_29 (j : Fin 251) (hji : j < ⟨29, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨29, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨29, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_29 : evalDTerms (fastPsiTerms ⟨29, by norm_num⟩) (Zcodes ⟨29, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨29, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨29, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_30 : evalVec αcode (Zcodes ⟨30, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨30, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_30 (j : Fin 251) (hji : j < ⟨30, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨30, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨30, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_30 : evalDTerms (fastPsiTerms ⟨30, by norm_num⟩) (Zcodes ⟨30, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨30, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨30, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_31 : evalVec αcode (Zcodes ⟨31, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_03_true ⟨31, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_31 (j : Fin 251) (hji : j < ⟨31, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨31, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_03_true ⟨31, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_31 : evalDTerms (fastPsiTerms ⟨31, by norm_num⟩) (Zcodes ⟨31, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_03_true ⟨31, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨31, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
