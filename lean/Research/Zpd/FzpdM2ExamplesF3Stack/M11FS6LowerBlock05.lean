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

/-! Kernel certificate block rows 40 through 47. -/

def zeroCheck_05 : Bool :=
  allFinFast 250 fun i =>
    if 40 ≤ i.val ∧ i.val < 48 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_05 : Bool :=
  allFinFast 250 fun i =>
    if 40 ≤ i.val ∧ i.val < 48 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_05_true : zeroCheck_05 = true := by
  rfl

lemma triCheck_05_true : triCheck_05 = true := by
  rfl

lemma zeroRow_40 : evalVec αcode (Zcodes ⟨40, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨40, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_40 (j : Fin 250) (hji : j < ⟨40, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨40, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨40, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_40 : evalDTerms (fastPsiTerms ⟨40, by norm_num⟩) (Zcodes ⟨40, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨40, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨40, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_41 : evalVec αcode (Zcodes ⟨41, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨41, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_41 (j : Fin 250) (hji : j < ⟨41, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨41, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨41, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_41 : evalDTerms (fastPsiTerms ⟨41, by norm_num⟩) (Zcodes ⟨41, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨41, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨41, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_42 : evalVec αcode (Zcodes ⟨42, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨42, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_42 (j : Fin 250) (hji : j < ⟨42, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨42, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨42, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_42 : evalDTerms (fastPsiTerms ⟨42, by norm_num⟩) (Zcodes ⟨42, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨42, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨42, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_43 : evalVec αcode (Zcodes ⟨43, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨43, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_43 (j : Fin 250) (hji : j < ⟨43, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨43, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨43, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_43 : evalDTerms (fastPsiTerms ⟨43, by norm_num⟩) (Zcodes ⟨43, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨43, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨43, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_44 : evalVec αcode (Zcodes ⟨44, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨44, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_44 (j : Fin 250) (hji : j < ⟨44, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨44, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨44, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_44 : evalDTerms (fastPsiTerms ⟨44, by norm_num⟩) (Zcodes ⟨44, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨44, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨44, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_45 : evalVec αcode (Zcodes ⟨45, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨45, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_45 (j : Fin 250) (hji : j < ⟨45, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨45, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨45, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_45 : evalDTerms (fastPsiTerms ⟨45, by norm_num⟩) (Zcodes ⟨45, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨45, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨45, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_46 : evalVec αcode (Zcodes ⟨46, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨46, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_46 (j : Fin 250) (hji : j < ⟨46, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨46, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨46, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_46 : evalDTerms (fastPsiTerms ⟨46, by norm_num⟩) (Zcodes ⟨46, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨46, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨46, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_47 : evalVec αcode (Zcodes ⟨47, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_05_true ⟨47, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_47 (j : Fin 250) (hji : j < ⟨47, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨47, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_05_true ⟨47, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_47 : evalDTerms (fastPsiTerms ⟨47, by norm_num⟩) (Zcodes ⟨47, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_05_true ⟨47, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨47, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
