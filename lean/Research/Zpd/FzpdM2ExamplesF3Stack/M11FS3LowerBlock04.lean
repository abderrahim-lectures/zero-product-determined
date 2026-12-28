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

/-! Kernel certificate block rows 32 through 39. -/

def zeroCheck_04 : Bool :=
  allFinFast 251 fun i =>
    if 32 ≤ i.val ∧ i.val < 40 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_04 : Bool :=
  allFinFast 251 fun i =>
    if 32 ≤ i.val ∧ i.val < 40 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_04_true : zeroCheck_04 = true := by
  rfl

lemma triCheck_04_true : triCheck_04 = true := by
  rfl

lemma zeroRow_32 : evalVec αcode (Zcodes ⟨32, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨32, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_32 (j : Fin 251) (hji : j < ⟨32, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨32, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨32, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_32 : evalDTerms (fastPsiTerms ⟨32, by norm_num⟩) (Zcodes ⟨32, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨32, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨32, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_33 : evalVec αcode (Zcodes ⟨33, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨33, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_33 (j : Fin 251) (hji : j < ⟨33, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨33, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨33, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_33 : evalDTerms (fastPsiTerms ⟨33, by norm_num⟩) (Zcodes ⟨33, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨33, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨33, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_34 : evalVec αcode (Zcodes ⟨34, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨34, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_34 (j : Fin 251) (hji : j < ⟨34, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨34, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨34, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_34 : evalDTerms (fastPsiTerms ⟨34, by norm_num⟩) (Zcodes ⟨34, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨34, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨34, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_35 : evalVec αcode (Zcodes ⟨35, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨35, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_35 (j : Fin 251) (hji : j < ⟨35, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨35, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨35, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_35 : evalDTerms (fastPsiTerms ⟨35, by norm_num⟩) (Zcodes ⟨35, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨35, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨35, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_36 : evalVec αcode (Zcodes ⟨36, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨36, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_36 (j : Fin 251) (hji : j < ⟨36, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨36, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨36, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_36 : evalDTerms (fastPsiTerms ⟨36, by norm_num⟩) (Zcodes ⟨36, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨36, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨36, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_37 : evalVec αcode (Zcodes ⟨37, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨37, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_37 (j : Fin 251) (hji : j < ⟨37, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨37, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨37, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_37 : evalDTerms (fastPsiTerms ⟨37, by norm_num⟩) (Zcodes ⟨37, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨37, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨37, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_38 : evalVec αcode (Zcodes ⟨38, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨38, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_38 (j : Fin 251) (hji : j < ⟨38, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨38, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨38, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_38 : evalDTerms (fastPsiTerms ⟨38, by norm_num⟩) (Zcodes ⟨38, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨38, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨38, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_39 : evalVec αcode (Zcodes ⟨39, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_04_true ⟨39, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_39 (j : Fin 251) (hji : j < ⟨39, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨39, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_04_true ⟨39, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_39 : evalDTerms (fastPsiTerms ⟨39, by norm_num⟩) (Zcodes ⟨39, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_04_true ⟨39, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨39, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
