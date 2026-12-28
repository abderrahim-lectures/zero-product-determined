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

/-! Kernel certificate block rows 224 through 231. -/

def zeroCheck_28 : Bool :=
  allFinFast 251 fun i =>
    if 224 ≤ i.val ∧ i.val < 232 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_28 : Bool :=
  allFinFast 251 fun i =>
    if 224 ≤ i.val ∧ i.val < 232 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_28_true : zeroCheck_28 = true := by
  rfl

lemma triCheck_28_true : triCheck_28 = true := by
  rfl

lemma zeroRow_224 : evalVec αcode (Zcodes ⟨224, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨224, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_224 (j : Fin 251) (hji : j < ⟨224, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨224, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨224, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_224 : evalDTerms (fastPsiTerms ⟨224, by norm_num⟩) (Zcodes ⟨224, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨224, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨224, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_225 : evalVec αcode (Zcodes ⟨225, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨225, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_225 (j : Fin 251) (hji : j < ⟨225, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨225, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨225, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_225 : evalDTerms (fastPsiTerms ⟨225, by norm_num⟩) (Zcodes ⟨225, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨225, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨225, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_226 : evalVec αcode (Zcodes ⟨226, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨226, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_226 (j : Fin 251) (hji : j < ⟨226, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨226, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨226, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_226 : evalDTerms (fastPsiTerms ⟨226, by norm_num⟩) (Zcodes ⟨226, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨226, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨226, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_227 : evalVec αcode (Zcodes ⟨227, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨227, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_227 (j : Fin 251) (hji : j < ⟨227, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨227, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨227, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_227 : evalDTerms (fastPsiTerms ⟨227, by norm_num⟩) (Zcodes ⟨227, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨227, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨227, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_228 : evalVec αcode (Zcodes ⟨228, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨228, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_228 (j : Fin 251) (hji : j < ⟨228, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨228, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨228, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_228 : evalDTerms (fastPsiTerms ⟨228, by norm_num⟩) (Zcodes ⟨228, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨228, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨228, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_229 : evalVec αcode (Zcodes ⟨229, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨229, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_229 (j : Fin 251) (hji : j < ⟨229, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨229, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨229, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_229 : evalDTerms (fastPsiTerms ⟨229, by norm_num⟩) (Zcodes ⟨229, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨229, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨229, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_230 : evalVec αcode (Zcodes ⟨230, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨230, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_230 (j : Fin 251) (hji : j < ⟨230, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨230, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨230, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_230 : evalDTerms (fastPsiTerms ⟨230, by norm_num⟩) (Zcodes ⟨230, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨230, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨230, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_231 : evalVec αcode (Zcodes ⟨231, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_28_true ⟨231, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_231 (j : Fin 251) (hji : j < ⟨231, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨231, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_28_true ⟨231, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_231 : evalDTerms (fastPsiTerms ⟨231, by norm_num⟩) (Zcodes ⟨231, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_28_true ⟨231, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨231, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
