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

/-! Kernel certificate block rows 248 through 250. -/

def zeroCheck_31 : Bool :=
  allFinFast 251 fun i =>
    if 248 ≤ i.val ∧ i.val < 251 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_31 : Bool :=
  allFinFast 251 fun i =>
    if 248 ≤ i.val ∧ i.val < 251 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_31_true : zeroCheck_31 = true := by
  rfl

lemma triCheck_31_true : triCheck_31 = true := by
  rfl

lemma zeroRow_248 : evalVec αcode (Zcodes ⟨248, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_31_true ⟨248, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_248 (j : Fin 251) (hji : j < ⟨248, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨248, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_31_true ⟨248, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_248 : evalDTerms (fastPsiTerms ⟨248, by norm_num⟩) (Zcodes ⟨248, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_31_true ⟨248, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨248, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_249 : evalVec αcode (Zcodes ⟨249, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_31_true ⟨249, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_249 (j : Fin 251) (hji : j < ⟨249, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨249, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_31_true ⟨249, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_249 : evalDTerms (fastPsiTerms ⟨249, by norm_num⟩) (Zcodes ⟨249, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_31_true ⟨249, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨249, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_250 : evalVec αcode (Zcodes ⟨250, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_31_true ⟨250, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_250 (j : Fin 251) (hji : j < ⟨250, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨250, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_31_true ⟨250, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_250 : evalDTerms (fastPsiTerms ⟨250, by norm_num⟩) (Zcodes ⟨250, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_31_true ⟨250, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨250, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
