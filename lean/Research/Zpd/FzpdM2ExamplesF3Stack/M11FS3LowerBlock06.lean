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

/-! Kernel certificate block rows 48 through 55. -/

def zeroCheck_06 : Bool :=
  allFinFast 251 fun i =>
    if 48 ≤ i.val ∧ i.val < 56 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_06 : Bool :=
  allFinFast 251 fun i =>
    if 48 ≤ i.val ∧ i.val < 56 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_06_true : zeroCheck_06 = true := by
  rfl

lemma triCheck_06_true : triCheck_06 = true := by
  rfl

lemma zeroRow_48 : evalVec αcode (Zcodes ⟨48, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨48, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_48 (j : Fin 251) (hji : j < ⟨48, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨48, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨48, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_48 : evalDTerms (fastPsiTerms ⟨48, by norm_num⟩) (Zcodes ⟨48, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨48, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨48, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_49 : evalVec αcode (Zcodes ⟨49, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨49, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_49 (j : Fin 251) (hji : j < ⟨49, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨49, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨49, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_49 : evalDTerms (fastPsiTerms ⟨49, by norm_num⟩) (Zcodes ⟨49, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨49, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨49, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_50 : evalVec αcode (Zcodes ⟨50, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨50, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_50 (j : Fin 251) (hji : j < ⟨50, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨50, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨50, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_50 : evalDTerms (fastPsiTerms ⟨50, by norm_num⟩) (Zcodes ⟨50, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨50, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨50, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_51 : evalVec αcode (Zcodes ⟨51, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨51, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_51 (j : Fin 251) (hji : j < ⟨51, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨51, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨51, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_51 : evalDTerms (fastPsiTerms ⟨51, by norm_num⟩) (Zcodes ⟨51, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨51, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨51, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_52 : evalVec αcode (Zcodes ⟨52, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨52, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_52 (j : Fin 251) (hji : j < ⟨52, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨52, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨52, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_52 : evalDTerms (fastPsiTerms ⟨52, by norm_num⟩) (Zcodes ⟨52, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨52, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨52, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_53 : evalVec αcode (Zcodes ⟨53, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨53, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_53 (j : Fin 251) (hji : j < ⟨53, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨53, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨53, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_53 : evalDTerms (fastPsiTerms ⟨53, by norm_num⟩) (Zcodes ⟨53, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨53, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨53, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_54 : evalVec αcode (Zcodes ⟨54, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨54, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_54 (j : Fin 251) (hji : j < ⟨54, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨54, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨54, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_54 : evalDTerms (fastPsiTerms ⟨54, by norm_num⟩) (Zcodes ⟨54, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨54, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨54, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_55 : evalVec αcode (Zcodes ⟨55, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_06_true ⟨55, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_55 (j : Fin 251) (hji : j < ⟨55, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨55, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_06_true ⟨55, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_55 : evalDTerms (fastPsiTerms ⟨55, by norm_num⟩) (Zcodes ⟨55, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_06_true ⟨55, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨55, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
