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

/-! Kernel certificate block rows 72 through 79. -/

def zeroCheck_09 : Bool :=
  allFinFast 250 fun i =>
    if 72 ≤ i.val ∧ i.val < 80 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_09 : Bool :=
  allFinFast 250 fun i =>
    if 72 ≤ i.val ∧ i.val < 80 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_09_true : zeroCheck_09 = true := by
  rfl

lemma triCheck_09_true : triCheck_09 = true := by
  rfl

lemma zeroRow_72 : evalVec αcode (Zcodes ⟨72, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨72, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_72 (j : Fin 250) (hji : j < ⟨72, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨72, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨72, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_72 : evalDTerms (fastPsiTerms ⟨72, by norm_num⟩) (Zcodes ⟨72, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨72, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨72, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_73 : evalVec αcode (Zcodes ⟨73, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨73, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_73 (j : Fin 250) (hji : j < ⟨73, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨73, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨73, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_73 : evalDTerms (fastPsiTerms ⟨73, by norm_num⟩) (Zcodes ⟨73, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨73, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨73, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_74 : evalVec αcode (Zcodes ⟨74, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨74, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_74 (j : Fin 250) (hji : j < ⟨74, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨74, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨74, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_74 : evalDTerms (fastPsiTerms ⟨74, by norm_num⟩) (Zcodes ⟨74, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨74, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨74, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_75 : evalVec αcode (Zcodes ⟨75, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨75, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_75 (j : Fin 250) (hji : j < ⟨75, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨75, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨75, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_75 : evalDTerms (fastPsiTerms ⟨75, by norm_num⟩) (Zcodes ⟨75, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨75, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨75, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_76 : evalVec αcode (Zcodes ⟨76, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨76, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_76 (j : Fin 250) (hji : j < ⟨76, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨76, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨76, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_76 : evalDTerms (fastPsiTerms ⟨76, by norm_num⟩) (Zcodes ⟨76, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨76, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨76, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_77 : evalVec αcode (Zcodes ⟨77, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨77, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_77 (j : Fin 250) (hji : j < ⟨77, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨77, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨77, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_77 : evalDTerms (fastPsiTerms ⟨77, by norm_num⟩) (Zcodes ⟨77, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨77, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨77, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_78 : evalVec αcode (Zcodes ⟨78, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨78, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_78 (j : Fin 250) (hji : j < ⟨78, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨78, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨78, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_78 : evalDTerms (fastPsiTerms ⟨78, by norm_num⟩) (Zcodes ⟨78, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨78, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨78, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_79 : evalVec αcode (Zcodes ⟨79, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_09_true ⟨79, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_79 (j : Fin 250) (hji : j < ⟨79, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨79, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_09_true ⟨79, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_79 : evalDTerms (fastPsiTerms ⟨79, by norm_num⟩) (Zcodes ⟨79, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_09_true ⟨79, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨79, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
