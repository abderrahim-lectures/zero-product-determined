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

/-! Kernel certificate block rows 112 through 119. -/

def zeroCheck_14 : Bool :=
  allFinFast 251 fun i =>
    if 112 ≤ i.val ∧ i.val < 120 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_14 : Bool :=
  allFinFast 251 fun i =>
    if 112 ≤ i.val ∧ i.val < 120 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_14_true : zeroCheck_14 = true := by
  rfl

lemma triCheck_14_true : triCheck_14 = true := by
  rfl

lemma zeroRow_112 : evalVec αcode (Zcodes ⟨112, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨112, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_112 (j : Fin 251) (hji : j < ⟨112, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨112, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨112, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_112 : evalDTerms (fastPsiTerms ⟨112, by norm_num⟩) (Zcodes ⟨112, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨112, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨112, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_113 : evalVec αcode (Zcodes ⟨113, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨113, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_113 (j : Fin 251) (hji : j < ⟨113, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨113, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨113, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_113 : evalDTerms (fastPsiTerms ⟨113, by norm_num⟩) (Zcodes ⟨113, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨113, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨113, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_114 : evalVec αcode (Zcodes ⟨114, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨114, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_114 (j : Fin 251) (hji : j < ⟨114, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨114, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨114, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_114 : evalDTerms (fastPsiTerms ⟨114, by norm_num⟩) (Zcodes ⟨114, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨114, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨114, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_115 : evalVec αcode (Zcodes ⟨115, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨115, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_115 (j : Fin 251) (hji : j < ⟨115, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨115, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨115, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_115 : evalDTerms (fastPsiTerms ⟨115, by norm_num⟩) (Zcodes ⟨115, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨115, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨115, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_116 : evalVec αcode (Zcodes ⟨116, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨116, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_116 (j : Fin 251) (hji : j < ⟨116, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨116, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨116, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_116 : evalDTerms (fastPsiTerms ⟨116, by norm_num⟩) (Zcodes ⟨116, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨116, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨116, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_117 : evalVec αcode (Zcodes ⟨117, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨117, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_117 (j : Fin 251) (hji : j < ⟨117, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨117, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨117, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_117 : evalDTerms (fastPsiTerms ⟨117, by norm_num⟩) (Zcodes ⟨117, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨117, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨117, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_118 : evalVec αcode (Zcodes ⟨118, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨118, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_118 (j : Fin 251) (hji : j < ⟨118, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨118, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨118, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_118 : evalDTerms (fastPsiTerms ⟨118, by norm_num⟩) (Zcodes ⟨118, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨118, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨118, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_119 : evalVec αcode (Zcodes ⟨119, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_14_true ⟨119, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_119 (j : Fin 251) (hji : j < ⟨119, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨119, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_14_true ⟨119, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_119 : evalDTerms (fastPsiTerms ⟨119, by norm_num⟩) (Zcodes ⟨119, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_14_true ⟨119, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨119, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
