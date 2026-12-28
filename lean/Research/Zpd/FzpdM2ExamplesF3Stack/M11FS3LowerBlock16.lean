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

/-! Kernel certificate block rows 128 through 135. -/

def zeroCheck_16 : Bool :=
  allFinFast 251 fun i =>
    if 128 ≤ i.val ∧ i.val < 136 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_16 : Bool :=
  allFinFast 251 fun i =>
    if 128 ≤ i.val ∧ i.val < 136 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_16_true : zeroCheck_16 = true := by
  rfl

lemma triCheck_16_true : triCheck_16 = true := by
  rfl

lemma zeroRow_128 : evalVec αcode (Zcodes ⟨128, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨128, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_128 (j : Fin 251) (hji : j < ⟨128, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨128, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨128, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_128 : evalDTerms (fastPsiTerms ⟨128, by norm_num⟩) (Zcodes ⟨128, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨128, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨128, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_129 : evalVec αcode (Zcodes ⟨129, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨129, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_129 (j : Fin 251) (hji : j < ⟨129, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨129, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨129, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_129 : evalDTerms (fastPsiTerms ⟨129, by norm_num⟩) (Zcodes ⟨129, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨129, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨129, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_130 : evalVec αcode (Zcodes ⟨130, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨130, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_130 (j : Fin 251) (hji : j < ⟨130, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨130, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨130, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_130 : evalDTerms (fastPsiTerms ⟨130, by norm_num⟩) (Zcodes ⟨130, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨130, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨130, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_131 : evalVec αcode (Zcodes ⟨131, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨131, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_131 (j : Fin 251) (hji : j < ⟨131, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨131, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨131, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_131 : evalDTerms (fastPsiTerms ⟨131, by norm_num⟩) (Zcodes ⟨131, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨131, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨131, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_132 : evalVec αcode (Zcodes ⟨132, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨132, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_132 (j : Fin 251) (hji : j < ⟨132, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨132, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨132, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_132 : evalDTerms (fastPsiTerms ⟨132, by norm_num⟩) (Zcodes ⟨132, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨132, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨132, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_133 : evalVec αcode (Zcodes ⟨133, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨133, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_133 (j : Fin 251) (hji : j < ⟨133, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨133, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨133, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_133 : evalDTerms (fastPsiTerms ⟨133, by norm_num⟩) (Zcodes ⟨133, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨133, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨133, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_134 : evalVec αcode (Zcodes ⟨134, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨134, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_134 (j : Fin 251) (hji : j < ⟨134, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨134, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨134, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_134 : evalDTerms (fastPsiTerms ⟨134, by norm_num⟩) (Zcodes ⟨134, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨134, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨134, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_135 : evalVec αcode (Zcodes ⟨135, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_16_true ⟨135, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_135 (j : Fin 251) (hji : j < ⟨135, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨135, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_16_true ⟨135, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_135 : evalDTerms (fastPsiTerms ⟨135, by norm_num⟩) (Zcodes ⟨135, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_16_true ⟨135, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨135, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
