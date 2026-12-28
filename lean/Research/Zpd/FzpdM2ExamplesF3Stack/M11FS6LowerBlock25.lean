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

/-! Kernel certificate block rows 200 through 207. -/

def zeroCheck_25 : Bool :=
  allFinFast 250 fun i =>
    if 200 ≤ i.val ∧ i.val < 208 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_25 : Bool :=
  allFinFast 250 fun i =>
    if 200 ≤ i.val ∧ i.val < 208 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_25_true : zeroCheck_25 = true := by
  rfl

lemma triCheck_25_true : triCheck_25 = true := by
  rfl

lemma zeroRow_200 : evalVec αcode (Zcodes ⟨200, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨200, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_200 (j : Fin 250) (hji : j < ⟨200, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨200, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨200, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_200 : evalDTerms (fastPsiTerms ⟨200, by norm_num⟩) (Zcodes ⟨200, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨200, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨200, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_201 : evalVec αcode (Zcodes ⟨201, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨201, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_201 (j : Fin 250) (hji : j < ⟨201, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨201, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨201, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_201 : evalDTerms (fastPsiTerms ⟨201, by norm_num⟩) (Zcodes ⟨201, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨201, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨201, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_202 : evalVec αcode (Zcodes ⟨202, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨202, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_202 (j : Fin 250) (hji : j < ⟨202, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨202, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨202, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_202 : evalDTerms (fastPsiTerms ⟨202, by norm_num⟩) (Zcodes ⟨202, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨202, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨202, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_203 : evalVec αcode (Zcodes ⟨203, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨203, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_203 (j : Fin 250) (hji : j < ⟨203, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨203, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨203, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_203 : evalDTerms (fastPsiTerms ⟨203, by norm_num⟩) (Zcodes ⟨203, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨203, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨203, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_204 : evalVec αcode (Zcodes ⟨204, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨204, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_204 (j : Fin 250) (hji : j < ⟨204, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨204, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨204, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_204 : evalDTerms (fastPsiTerms ⟨204, by norm_num⟩) (Zcodes ⟨204, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨204, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨204, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_205 : evalVec αcode (Zcodes ⟨205, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨205, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_205 (j : Fin 250) (hji : j < ⟨205, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨205, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨205, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_205 : evalDTerms (fastPsiTerms ⟨205, by norm_num⟩) (Zcodes ⟨205, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨205, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨205, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_206 : evalVec αcode (Zcodes ⟨206, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨206, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_206 (j : Fin 250) (hji : j < ⟨206, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨206, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨206, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_206 : evalDTerms (fastPsiTerms ⟨206, by norm_num⟩) (Zcodes ⟨206, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨206, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨206, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_207 : evalVec αcode (Zcodes ⟨207, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_25_true ⟨207, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_207 (j : Fin 250) (hji : j < ⟨207, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨207, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_25_true ⟨207, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_207 : evalDTerms (fastPsiTerms ⟨207, by norm_num⟩) (Zcodes ⟨207, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_25_true ⟨207, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨207, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
