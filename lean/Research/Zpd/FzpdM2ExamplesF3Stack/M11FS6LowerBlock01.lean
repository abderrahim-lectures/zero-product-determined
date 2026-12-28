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

/-! Kernel certificate block rows 8 through 15. -/

def zeroCheck_01 : Bool :=
  allFinFast 250 fun i =>
    if 8 ≤ i.val ∧ i.val < 16 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_01 : Bool :=
  allFinFast 250 fun i =>
    if 8 ≤ i.val ∧ i.val < 16 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_01_true : zeroCheck_01 = true := by
  rfl

lemma triCheck_01_true : triCheck_01 = true := by
  rfl

lemma zeroRow_8 : evalVec αcode (Zcodes ⟨8, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨8, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_8 (j : Fin 250) (hji : j < ⟨8, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨8, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨8, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_8 : evalDTerms (fastPsiTerms ⟨8, by norm_num⟩) (Zcodes ⟨8, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨8, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨8, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_9 : evalVec αcode (Zcodes ⟨9, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨9, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_9 (j : Fin 250) (hji : j < ⟨9, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨9, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨9, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_9 : evalDTerms (fastPsiTerms ⟨9, by norm_num⟩) (Zcodes ⟨9, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨9, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨9, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_10 : evalVec αcode (Zcodes ⟨10, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨10, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_10 (j : Fin 250) (hji : j < ⟨10, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨10, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨10, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_10 : evalDTerms (fastPsiTerms ⟨10, by norm_num⟩) (Zcodes ⟨10, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨10, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨10, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_11 : evalVec αcode (Zcodes ⟨11, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨11, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_11 (j : Fin 250) (hji : j < ⟨11, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨11, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨11, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_11 : evalDTerms (fastPsiTerms ⟨11, by norm_num⟩) (Zcodes ⟨11, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨11, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨11, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_12 : evalVec αcode (Zcodes ⟨12, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨12, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_12 (j : Fin 250) (hji : j < ⟨12, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨12, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨12, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_12 : evalDTerms (fastPsiTerms ⟨12, by norm_num⟩) (Zcodes ⟨12, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨12, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨12, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_13 : evalVec αcode (Zcodes ⟨13, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨13, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_13 (j : Fin 250) (hji : j < ⟨13, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨13, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨13, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_13 : evalDTerms (fastPsiTerms ⟨13, by norm_num⟩) (Zcodes ⟨13, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨13, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨13, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_14 : evalVec αcode (Zcodes ⟨14, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨14, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_14 (j : Fin 250) (hji : j < ⟨14, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨14, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨14, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_14 : evalDTerms (fastPsiTerms ⟨14, by norm_num⟩) (Zcodes ⟨14, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨14, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨14, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_15 : evalVec αcode (Zcodes ⟨15, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_01_true ⟨15, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_15 (j : Fin 250) (hji : j < ⟨15, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨15, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_01_true ⟨15, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_15 : evalDTerms (fastPsiTerms ⟨15, by norm_num⟩) (Zcodes ⟨15, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_01_true ⟨15, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨15, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
