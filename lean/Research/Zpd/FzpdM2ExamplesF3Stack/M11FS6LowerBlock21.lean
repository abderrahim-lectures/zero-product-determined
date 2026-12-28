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

/-! Kernel certificate block rows 168 through 175. -/

def zeroCheck_21 : Bool :=
  allFinFast 250 fun i =>
    if 168 ≤ i.val ∧ i.val < 176 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_21 : Bool :=
  allFinFast 250 fun i =>
    if 168 ≤ i.val ∧ i.val < 176 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_21_true : zeroCheck_21 = true := by
  rfl

lemma triCheck_21_true : triCheck_21 = true := by
  rfl

lemma zeroRow_168 : evalVec αcode (Zcodes ⟨168, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨168, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_168 (j : Fin 250) (hji : j < ⟨168, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨168, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨168, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_168 : evalDTerms (fastPsiTerms ⟨168, by norm_num⟩) (Zcodes ⟨168, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨168, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨168, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_169 : evalVec αcode (Zcodes ⟨169, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨169, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_169 (j : Fin 250) (hji : j < ⟨169, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨169, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨169, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_169 : evalDTerms (fastPsiTerms ⟨169, by norm_num⟩) (Zcodes ⟨169, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨169, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨169, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_170 : evalVec αcode (Zcodes ⟨170, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨170, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_170 (j : Fin 250) (hji : j < ⟨170, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨170, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨170, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_170 : evalDTerms (fastPsiTerms ⟨170, by norm_num⟩) (Zcodes ⟨170, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨170, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨170, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_171 : evalVec αcode (Zcodes ⟨171, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨171, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_171 (j : Fin 250) (hji : j < ⟨171, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨171, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨171, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_171 : evalDTerms (fastPsiTerms ⟨171, by norm_num⟩) (Zcodes ⟨171, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨171, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨171, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_172 : evalVec αcode (Zcodes ⟨172, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨172, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_172 (j : Fin 250) (hji : j < ⟨172, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨172, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨172, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_172 : evalDTerms (fastPsiTerms ⟨172, by norm_num⟩) (Zcodes ⟨172, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨172, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨172, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_173 : evalVec αcode (Zcodes ⟨173, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨173, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_173 (j : Fin 250) (hji : j < ⟨173, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨173, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨173, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_173 : evalDTerms (fastPsiTerms ⟨173, by norm_num⟩) (Zcodes ⟨173, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨173, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨173, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_174 : evalVec αcode (Zcodes ⟨174, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨174, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_174 (j : Fin 250) (hji : j < ⟨174, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨174, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨174, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_174 : evalDTerms (fastPsiTerms ⟨174, by norm_num⟩) (Zcodes ⟨174, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨174, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨174, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_175 : evalVec αcode (Zcodes ⟨175, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_21_true ⟨175, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_175 (j : Fin 250) (hji : j < ⟨175, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨175, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_21_true ⟨175, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_175 : evalDTerms (fastPsiTerms ⟨175, by norm_num⟩) (Zcodes ⟨175, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_21_true ⟨175, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨175, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
