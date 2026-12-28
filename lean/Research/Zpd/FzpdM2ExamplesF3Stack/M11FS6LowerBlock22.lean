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

/-! Kernel certificate block rows 176 through 183. -/

def zeroCheck_22 : Bool :=
  allFinFast 250 fun i =>
    if 176 ≤ i.val ∧ i.val < 184 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_22 : Bool :=
  allFinFast 250 fun i =>
    if 176 ≤ i.val ∧ i.val < 184 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_22_true : zeroCheck_22 = true := by
  rfl

lemma triCheck_22_true : triCheck_22 = true := by
  rfl

lemma zeroRow_176 : evalVec αcode (Zcodes ⟨176, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨176, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_176 (j : Fin 250) (hji : j < ⟨176, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨176, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨176, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_176 : evalDTerms (fastPsiTerms ⟨176, by norm_num⟩) (Zcodes ⟨176, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨176, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨176, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_177 : evalVec αcode (Zcodes ⟨177, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨177, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_177 (j : Fin 250) (hji : j < ⟨177, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨177, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨177, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_177 : evalDTerms (fastPsiTerms ⟨177, by norm_num⟩) (Zcodes ⟨177, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨177, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨177, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_178 : evalVec αcode (Zcodes ⟨178, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨178, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_178 (j : Fin 250) (hji : j < ⟨178, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨178, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨178, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_178 : evalDTerms (fastPsiTerms ⟨178, by norm_num⟩) (Zcodes ⟨178, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨178, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨178, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_179 : evalVec αcode (Zcodes ⟨179, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨179, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_179 (j : Fin 250) (hji : j < ⟨179, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨179, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨179, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_179 : evalDTerms (fastPsiTerms ⟨179, by norm_num⟩) (Zcodes ⟨179, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨179, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨179, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_180 : evalVec αcode (Zcodes ⟨180, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨180, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_180 (j : Fin 250) (hji : j < ⟨180, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨180, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨180, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_180 : evalDTerms (fastPsiTerms ⟨180, by norm_num⟩) (Zcodes ⟨180, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨180, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨180, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_181 : evalVec αcode (Zcodes ⟨181, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨181, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_181 (j : Fin 250) (hji : j < ⟨181, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨181, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨181, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_181 : evalDTerms (fastPsiTerms ⟨181, by norm_num⟩) (Zcodes ⟨181, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨181, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨181, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_182 : evalVec αcode (Zcodes ⟨182, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨182, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_182 (j : Fin 250) (hji : j < ⟨182, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨182, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨182, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_182 : evalDTerms (fastPsiTerms ⟨182, by norm_num⟩) (Zcodes ⟨182, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨182, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨182, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_183 : evalVec αcode (Zcodes ⟨183, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_22_true ⟨183, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_183 (j : Fin 250) (hji : j < ⟨183, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨183, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_22_true ⟨183, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_183 : evalDTerms (fastPsiTerms ⟨183, by norm_num⟩) (Zcodes ⟨183, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_22_true ⟨183, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨183, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
