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

/-! Kernel certificate block rows 56 through 63. -/

def zeroCheck_07 : Bool :=
  allFinFast 250 fun i =>
    if 56 ≤ i.val ∧ i.val < 64 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_07 : Bool :=
  allFinFast 250 fun i =>
    if 56 ≤ i.val ∧ i.val < 64 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_07_true : zeroCheck_07 = true := by
  rfl

lemma triCheck_07_true : triCheck_07 = true := by
  rfl

lemma zeroRow_56 : evalVec αcode (Zcodes ⟨56, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨56, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_56 (j : Fin 250) (hji : j < ⟨56, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨56, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨56, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_56 : evalDTerms (fastPsiTerms ⟨56, by norm_num⟩) (Zcodes ⟨56, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨56, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨56, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_57 : evalVec αcode (Zcodes ⟨57, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨57, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_57 (j : Fin 250) (hji : j < ⟨57, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨57, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨57, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_57 : evalDTerms (fastPsiTerms ⟨57, by norm_num⟩) (Zcodes ⟨57, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨57, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨57, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_58 : evalVec αcode (Zcodes ⟨58, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨58, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_58 (j : Fin 250) (hji : j < ⟨58, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨58, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨58, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_58 : evalDTerms (fastPsiTerms ⟨58, by norm_num⟩) (Zcodes ⟨58, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨58, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨58, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_59 : evalVec αcode (Zcodes ⟨59, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨59, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_59 (j : Fin 250) (hji : j < ⟨59, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨59, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨59, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_59 : evalDTerms (fastPsiTerms ⟨59, by norm_num⟩) (Zcodes ⟨59, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨59, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨59, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_60 : evalVec αcode (Zcodes ⟨60, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨60, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_60 (j : Fin 250) (hji : j < ⟨60, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨60, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨60, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_60 : evalDTerms (fastPsiTerms ⟨60, by norm_num⟩) (Zcodes ⟨60, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨60, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨60, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_61 : evalVec αcode (Zcodes ⟨61, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨61, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_61 (j : Fin 250) (hji : j < ⟨61, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨61, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨61, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_61 : evalDTerms (fastPsiTerms ⟨61, by norm_num⟩) (Zcodes ⟨61, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨61, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨61, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_62 : evalVec αcode (Zcodes ⟨62, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨62, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_62 (j : Fin 250) (hji : j < ⟨62, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨62, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨62, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_62 : evalDTerms (fastPsiTerms ⟨62, by norm_num⟩) (Zcodes ⟨62, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨62, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨62, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_63 : evalVec αcode (Zcodes ⟨63, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_07_true ⟨63, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_63 (j : Fin 250) (hji : j < ⟨63, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨63, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_07_true ⟨63, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_63 : evalDTerms (fastPsiTerms ⟨63, by norm_num⟩) (Zcodes ⟨63, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_07_true ⟨63, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨63, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
