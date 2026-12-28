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

/-! Kernel certificate block rows 120 through 127. -/

def zeroCheck_15 : Bool :=
  allFinFast 251 fun i =>
    if 120 ≤ i.val ∧ i.val < 128 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_15 : Bool :=
  allFinFast 251 fun i =>
    if 120 ≤ i.val ∧ i.val < 128 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_15_true : zeroCheck_15 = true := by
  rfl

lemma triCheck_15_true : triCheck_15 = true := by
  rfl

lemma zeroRow_120 : evalVec αcode (Zcodes ⟨120, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨120, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_120 (j : Fin 251) (hji : j < ⟨120, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨120, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨120, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_120 : evalDTerms (fastPsiTerms ⟨120, by norm_num⟩) (Zcodes ⟨120, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨120, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨120, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_121 : evalVec αcode (Zcodes ⟨121, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨121, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_121 (j : Fin 251) (hji : j < ⟨121, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨121, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨121, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_121 : evalDTerms (fastPsiTerms ⟨121, by norm_num⟩) (Zcodes ⟨121, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨121, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨121, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_122 : evalVec αcode (Zcodes ⟨122, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨122, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_122 (j : Fin 251) (hji : j < ⟨122, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨122, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨122, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_122 : evalDTerms (fastPsiTerms ⟨122, by norm_num⟩) (Zcodes ⟨122, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨122, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨122, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_123 : evalVec αcode (Zcodes ⟨123, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨123, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_123 (j : Fin 251) (hji : j < ⟨123, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨123, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨123, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_123 : evalDTerms (fastPsiTerms ⟨123, by norm_num⟩) (Zcodes ⟨123, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨123, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨123, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_124 : evalVec αcode (Zcodes ⟨124, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨124, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_124 (j : Fin 251) (hji : j < ⟨124, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨124, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨124, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_124 : evalDTerms (fastPsiTerms ⟨124, by norm_num⟩) (Zcodes ⟨124, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨124, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨124, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_125 : evalVec αcode (Zcodes ⟨125, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨125, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_125 (j : Fin 251) (hji : j < ⟨125, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨125, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨125, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_125 : evalDTerms (fastPsiTerms ⟨125, by norm_num⟩) (Zcodes ⟨125, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨125, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨125, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_126 : evalVec αcode (Zcodes ⟨126, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨126, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_126 (j : Fin 251) (hji : j < ⟨126, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨126, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨126, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_126 : evalDTerms (fastPsiTerms ⟨126, by norm_num⟩) (Zcodes ⟨126, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨126, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨126, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_127 : evalVec αcode (Zcodes ⟨127, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_15_true ⟨127, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_127 (j : Fin 251) (hji : j < ⟨127, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨127, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_15_true ⟨127, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_127 : evalDTerms (fastPsiTerms ⟨127, by norm_num⟩) (Zcodes ⟨127, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_15_true ⟨127, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨127, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
