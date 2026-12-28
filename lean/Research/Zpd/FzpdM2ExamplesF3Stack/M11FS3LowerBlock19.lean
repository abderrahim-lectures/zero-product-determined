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

/-! Kernel certificate block rows 152 through 159. -/

def zeroCheck_19 : Bool :=
  allFinFast 251 fun i =>
    if 152 ≤ i.val ∧ i.val < 160 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_19 : Bool :=
  allFinFast 251 fun i =>
    if 152 ≤ i.val ∧ i.val < 160 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_19_true : zeroCheck_19 = true := by
  rfl

lemma triCheck_19_true : triCheck_19 = true := by
  rfl

lemma zeroRow_152 : evalVec αcode (Zcodes ⟨152, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨152, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_152 (j : Fin 251) (hji : j < ⟨152, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨152, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨152, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_152 : evalDTerms (fastPsiTerms ⟨152, by norm_num⟩) (Zcodes ⟨152, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨152, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨152, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_153 : evalVec αcode (Zcodes ⟨153, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨153, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_153 (j : Fin 251) (hji : j < ⟨153, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨153, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨153, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_153 : evalDTerms (fastPsiTerms ⟨153, by norm_num⟩) (Zcodes ⟨153, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨153, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨153, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_154 : evalVec αcode (Zcodes ⟨154, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨154, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_154 (j : Fin 251) (hji : j < ⟨154, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨154, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨154, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_154 : evalDTerms (fastPsiTerms ⟨154, by norm_num⟩) (Zcodes ⟨154, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨154, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨154, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_155 : evalVec αcode (Zcodes ⟨155, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨155, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_155 (j : Fin 251) (hji : j < ⟨155, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨155, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨155, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_155 : evalDTerms (fastPsiTerms ⟨155, by norm_num⟩) (Zcodes ⟨155, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨155, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨155, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_156 : evalVec αcode (Zcodes ⟨156, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨156, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_156 (j : Fin 251) (hji : j < ⟨156, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨156, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨156, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_156 : evalDTerms (fastPsiTerms ⟨156, by norm_num⟩) (Zcodes ⟨156, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨156, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨156, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_157 : evalVec αcode (Zcodes ⟨157, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨157, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_157 (j : Fin 251) (hji : j < ⟨157, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨157, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨157, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_157 : evalDTerms (fastPsiTerms ⟨157, by norm_num⟩) (Zcodes ⟨157, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨157, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨157, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_158 : evalVec αcode (Zcodes ⟨158, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨158, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_158 (j : Fin 251) (hji : j < ⟨158, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨158, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨158, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_158 : evalDTerms (fastPsiTerms ⟨158, by norm_num⟩) (Zcodes ⟨158, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨158, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨158, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_159 : evalVec αcode (Zcodes ⟨159, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_19_true ⟨159, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_159 (j : Fin 251) (hji : j < ⟨159, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨159, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_19_true ⟨159, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_159 : evalDTerms (fastPsiTerms ⟨159, by norm_num⟩) (Zcodes ⟨159, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_19_true ⟨159, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨159, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
