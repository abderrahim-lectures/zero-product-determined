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

/-! Kernel certificate block rows 240 through 247. -/

def zeroCheck_30 : Bool :=
  allFinFast 250 fun i =>
    if 240 ≤ i.val ∧ i.val < 248 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_30 : Bool :=
  allFinFast 250 fun i =>
    if 240 ≤ i.val ∧ i.val < 248 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_30_true : zeroCheck_30 = true := by
  rfl

lemma triCheck_30_true : triCheck_30 = true := by
  rfl

lemma zeroRow_240 : evalVec αcode (Zcodes ⟨240, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨240, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_240 (j : Fin 250) (hji : j < ⟨240, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨240, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨240, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_240 : evalDTerms (fastPsiTerms ⟨240, by norm_num⟩) (Zcodes ⟨240, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨240, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨240, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_241 : evalVec αcode (Zcodes ⟨241, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨241, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_241 (j : Fin 250) (hji : j < ⟨241, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨241, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨241, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_241 : evalDTerms (fastPsiTerms ⟨241, by norm_num⟩) (Zcodes ⟨241, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨241, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨241, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_242 : evalVec αcode (Zcodes ⟨242, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨242, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_242 (j : Fin 250) (hji : j < ⟨242, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨242, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨242, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_242 : evalDTerms (fastPsiTerms ⟨242, by norm_num⟩) (Zcodes ⟨242, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨242, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨242, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_243 : evalVec αcode (Zcodes ⟨243, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨243, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_243 (j : Fin 250) (hji : j < ⟨243, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨243, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨243, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_243 : evalDTerms (fastPsiTerms ⟨243, by norm_num⟩) (Zcodes ⟨243, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨243, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨243, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_244 : evalVec αcode (Zcodes ⟨244, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨244, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_244 (j : Fin 250) (hji : j < ⟨244, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨244, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨244, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_244 : evalDTerms (fastPsiTerms ⟨244, by norm_num⟩) (Zcodes ⟨244, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨244, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨244, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_245 : evalVec αcode (Zcodes ⟨245, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨245, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_245 (j : Fin 250) (hji : j < ⟨245, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨245, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨245, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_245 : evalDTerms (fastPsiTerms ⟨245, by norm_num⟩) (Zcodes ⟨245, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨245, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨245, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_246 : evalVec αcode (Zcodes ⟨246, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨246, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_246 (j : Fin 250) (hji : j < ⟨246, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨246, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨246, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_246 : evalDTerms (fastPsiTerms ⟨246, by norm_num⟩) (Zcodes ⟨246, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨246, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨246, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_247 : evalVec αcode (Zcodes ⟨247, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_30_true ⟨247, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_247 (j : Fin 250) (hji : j < ⟨247, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨247, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_30_true ⟨247, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_247 : evalDTerms (fastPsiTerms ⟨247, by norm_num⟩) (Zcodes ⟨247, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_30_true ⟨247, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨247, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
