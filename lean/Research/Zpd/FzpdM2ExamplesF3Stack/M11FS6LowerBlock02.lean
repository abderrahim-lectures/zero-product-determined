import M11FS6Data
import M11FS6FastData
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
namespace Zpd.FzpdM2.ExamplesF3.FS6.Lower
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.ExamplesF3.FS6
local notation "F3" => ZMod 3
local notation "α" => fs6coeff (ZMod 3)

/-! Kernel certificate block rows 16 through 23. -/

def zeroCheck_02 : Bool :=
  allFinFast 250 fun i =>
    if 16 ≤ i.val ∧ i.val < 24 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_02 : Bool :=
  allFinFast 250 fun i =>
    if 16 ≤ i.val ∧ i.val < 24 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_02_true : zeroCheck_02 = true := by
  rfl

lemma triCheck_02_true : triCheck_02 = true := by
  rfl

lemma zeroRow_16 : evalVec αcode (Zcodes ⟨16, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨16, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_16 (j : Fin 250) (hji : j < ⟨16, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨16, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨16, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_16 : evalDTerms (fastPsiTerms ⟨16, by norm_num⟩) (Zcodes ⟨16, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨16, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨16, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_17 : evalVec αcode (Zcodes ⟨17, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨17, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_17 (j : Fin 250) (hji : j < ⟨17, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨17, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨17, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_17 : evalDTerms (fastPsiTerms ⟨17, by norm_num⟩) (Zcodes ⟨17, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨17, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨17, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_18 : evalVec αcode (Zcodes ⟨18, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨18, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_18 (j : Fin 250) (hji : j < ⟨18, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨18, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨18, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_18 : evalDTerms (fastPsiTerms ⟨18, by norm_num⟩) (Zcodes ⟨18, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨18, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨18, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_19 : evalVec αcode (Zcodes ⟨19, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨19, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_19 (j : Fin 250) (hji : j < ⟨19, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨19, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨19, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_19 : evalDTerms (fastPsiTerms ⟨19, by norm_num⟩) (Zcodes ⟨19, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨19, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨19, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_20 : evalVec αcode (Zcodes ⟨20, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨20, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_20 (j : Fin 250) (hji : j < ⟨20, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨20, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨20, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_20 : evalDTerms (fastPsiTerms ⟨20, by norm_num⟩) (Zcodes ⟨20, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨20, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨20, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_21 : evalVec αcode (Zcodes ⟨21, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨21, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_21 (j : Fin 250) (hji : j < ⟨21, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨21, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨21, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_21 : evalDTerms (fastPsiTerms ⟨21, by norm_num⟩) (Zcodes ⟨21, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨21, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨21, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_22 : evalVec αcode (Zcodes ⟨22, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨22, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_22 (j : Fin 250) (hji : j < ⟨22, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨22, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨22, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_22 : evalDTerms (fastPsiTerms ⟨22, by norm_num⟩) (Zcodes ⟨22, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨22, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨22, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_23 : evalVec αcode (Zcodes ⟨23, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_02_true ⟨23, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_23 (j : Fin 250) (hji : j < ⟨23, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨23, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_02_true ⟨23, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_23 : evalDTerms (fastPsiTerms ⟨23, by norm_num⟩) (Zcodes ⟨23, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_02_true ⟨23, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨23, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
