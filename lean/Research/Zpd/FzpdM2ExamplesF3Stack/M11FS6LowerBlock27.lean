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

/-! Kernel certificate block rows 216 through 223. -/

def zeroCheck_27 : Bool :=
  allFinFast 250 fun i =>
    if 216 ≤ i.val ∧ i.val < 224 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_27 : Bool :=
  allFinFast 250 fun i =>
    if 216 ≤ i.val ∧ i.val < 224 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_27_true : zeroCheck_27 = true := by
  rfl

lemma triCheck_27_true : triCheck_27 = true := by
  rfl

lemma zeroRow_216 : evalVec αcode (Zcodes ⟨216, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨216, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_216 (j : Fin 250) (hji : j < ⟨216, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨216, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨216, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_216 : evalDTerms (fastPsiTerms ⟨216, by norm_num⟩) (Zcodes ⟨216, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨216, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨216, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_217 : evalVec αcode (Zcodes ⟨217, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨217, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_217 (j : Fin 250) (hji : j < ⟨217, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨217, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨217, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_217 : evalDTerms (fastPsiTerms ⟨217, by norm_num⟩) (Zcodes ⟨217, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨217, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨217, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_218 : evalVec αcode (Zcodes ⟨218, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨218, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_218 (j : Fin 250) (hji : j < ⟨218, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨218, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨218, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_218 : evalDTerms (fastPsiTerms ⟨218, by norm_num⟩) (Zcodes ⟨218, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨218, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨218, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_219 : evalVec αcode (Zcodes ⟨219, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨219, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_219 (j : Fin 250) (hji : j < ⟨219, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨219, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨219, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_219 : evalDTerms (fastPsiTerms ⟨219, by norm_num⟩) (Zcodes ⟨219, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨219, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨219, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_220 : evalVec αcode (Zcodes ⟨220, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨220, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_220 (j : Fin 250) (hji : j < ⟨220, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨220, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨220, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_220 : evalDTerms (fastPsiTerms ⟨220, by norm_num⟩) (Zcodes ⟨220, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨220, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨220, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_221 : evalVec αcode (Zcodes ⟨221, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨221, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_221 (j : Fin 250) (hji : j < ⟨221, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨221, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨221, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_221 : evalDTerms (fastPsiTerms ⟨221, by norm_num⟩) (Zcodes ⟨221, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨221, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨221, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_222 : evalVec αcode (Zcodes ⟨222, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨222, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_222 (j : Fin 250) (hji : j < ⟨222, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨222, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨222, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_222 : evalDTerms (fastPsiTerms ⟨222, by norm_num⟩) (Zcodes ⟨222, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨222, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨222, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_223 : evalVec αcode (Zcodes ⟨223, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_27_true ⟨223, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_223 (j : Fin 250) (hji : j < ⟨223, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨223, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_27_true ⟨223, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_223 : evalDTerms (fastPsiTerms ⟨223, by norm_num⟩) (Zcodes ⟨223, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_27_true ⟨223, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨223, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
