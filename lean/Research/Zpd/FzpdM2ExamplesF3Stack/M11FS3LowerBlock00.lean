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

/-! Kernel certificate block rows 0 through 7. -/

def zeroCheck_00 : Bool :=
  allFinFast 251 fun i =>
    if 0 ≤ i.val ∧ i.val < 8 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_00 : Bool :=
  allFinFast 251 fun i =>
    if 0 ≤ i.val ∧ i.val < 8 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_00_true : zeroCheck_00 = true := by
  rfl

lemma triCheck_00_true : triCheck_00 = true := by
  rfl

lemma zeroRow_0 : evalVec αcode (Zcodes ⟨0, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨0, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_0 (j : Fin 251) (hji : j < ⟨0, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨0, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨0, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_0 : evalDTerms (fastPsiTerms ⟨0, by norm_num⟩) (Zcodes ⟨0, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨0, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨0, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_1 : evalVec αcode (Zcodes ⟨1, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨1, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_1 (j : Fin 251) (hji : j < ⟨1, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨1, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨1, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_1 : evalDTerms (fastPsiTerms ⟨1, by norm_num⟩) (Zcodes ⟨1, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨1, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨1, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_2 : evalVec αcode (Zcodes ⟨2, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨2, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_2 (j : Fin 251) (hji : j < ⟨2, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨2, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨2, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_2 : evalDTerms (fastPsiTerms ⟨2, by norm_num⟩) (Zcodes ⟨2, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨2, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨2, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_3 : evalVec αcode (Zcodes ⟨3, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨3, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_3 (j : Fin 251) (hji : j < ⟨3, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨3, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨3, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_3 : evalDTerms (fastPsiTerms ⟨3, by norm_num⟩) (Zcodes ⟨3, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨3, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨3, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_4 : evalVec αcode (Zcodes ⟨4, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨4, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_4 (j : Fin 251) (hji : j < ⟨4, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨4, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨4, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_4 : evalDTerms (fastPsiTerms ⟨4, by norm_num⟩) (Zcodes ⟨4, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨4, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨4, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_5 : evalVec αcode (Zcodes ⟨5, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨5, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_5 (j : Fin 251) (hji : j < ⟨5, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨5, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨5, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_5 : evalDTerms (fastPsiTerms ⟨5, by norm_num⟩) (Zcodes ⟨5, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨5, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨5, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_6 : evalVec αcode (Zcodes ⟨6, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨6, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_6 (j : Fin 251) (hji : j < ⟨6, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨6, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨6, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_6 : evalDTerms (fastPsiTerms ⟨6, by norm_num⟩) (Zcodes ⟨6, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨6, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨6, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_7 : evalVec αcode (Zcodes ⟨7, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_00_true ⟨7, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_7 (j : Fin 251) (hji : j < ⟨7, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨7, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_00_true ⟨7, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_7 : evalDTerms (fastPsiTerms ⟨7, by norm_num⟩) (Zcodes ⟨7, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_00_true ⟨7, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨7, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
