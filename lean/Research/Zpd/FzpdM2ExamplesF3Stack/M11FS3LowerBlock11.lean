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

/-! Kernel certificate block rows 88 through 95. -/

def zeroCheck_11 : Bool :=
  allFinFast 251 fun i =>
    if 88 ≤ i.val ∧ i.val < 96 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_11 : Bool :=
  allFinFast 251 fun i =>
    if 88 ≤ i.val ∧ i.val < 96 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_11_true : zeroCheck_11 = true := by
  rfl

lemma triCheck_11_true : triCheck_11 = true := by
  rfl

lemma zeroRow_88 : evalVec αcode (Zcodes ⟨88, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨88, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_88 (j : Fin 251) (hji : j < ⟨88, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨88, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨88, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_88 : evalDTerms (fastPsiTerms ⟨88, by norm_num⟩) (Zcodes ⟨88, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨88, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨88, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_89 : evalVec αcode (Zcodes ⟨89, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨89, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_89 (j : Fin 251) (hji : j < ⟨89, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨89, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨89, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_89 : evalDTerms (fastPsiTerms ⟨89, by norm_num⟩) (Zcodes ⟨89, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨89, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨89, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_90 : evalVec αcode (Zcodes ⟨90, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨90, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_90 (j : Fin 251) (hji : j < ⟨90, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨90, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨90, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_90 : evalDTerms (fastPsiTerms ⟨90, by norm_num⟩) (Zcodes ⟨90, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨90, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨90, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_91 : evalVec αcode (Zcodes ⟨91, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨91, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_91 (j : Fin 251) (hji : j < ⟨91, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨91, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨91, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_91 : evalDTerms (fastPsiTerms ⟨91, by norm_num⟩) (Zcodes ⟨91, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨91, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨91, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_92 : evalVec αcode (Zcodes ⟨92, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨92, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_92 (j : Fin 251) (hji : j < ⟨92, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨92, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨92, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_92 : evalDTerms (fastPsiTerms ⟨92, by norm_num⟩) (Zcodes ⟨92, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨92, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨92, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_93 : evalVec αcode (Zcodes ⟨93, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨93, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_93 (j : Fin 251) (hji : j < ⟨93, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨93, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨93, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_93 : evalDTerms (fastPsiTerms ⟨93, by norm_num⟩) (Zcodes ⟨93, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨93, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨93, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_94 : evalVec αcode (Zcodes ⟨94, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨94, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_94 (j : Fin 251) (hji : j < ⟨94, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨94, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨94, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_94 : evalDTerms (fastPsiTerms ⟨94, by norm_num⟩) (Zcodes ⟨94, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨94, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨94, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_95 : evalVec αcode (Zcodes ⟨95, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_11_true ⟨95, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_95 (j : Fin 251) (hji : j < ⟨95, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨95, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_11_true ⟨95, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_95 : evalDTerms (fastPsiTerms ⟨95, by norm_num⟩) (Zcodes ⟨95, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_11_true ⟨95, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨95, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
