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

/-! Kernel certificate block rows 184 through 191. -/

def zeroCheck_23 : Bool :=
  allFinFast 250 fun i =>
    if 184 ≤ i.val ∧ i.val < 192 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_23 : Bool :=
  allFinFast 250 fun i =>
    if 184 ≤ i.val ∧ i.val < 192 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_23_true : zeroCheck_23 = true := by
  rfl

lemma triCheck_23_true : triCheck_23 = true := by
  rfl

lemma zeroRow_184 : evalVec αcode (Zcodes ⟨184, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨184, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_184 (j : Fin 250) (hji : j < ⟨184, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨184, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨184, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_184 : evalDTerms (fastPsiTerms ⟨184, by norm_num⟩) (Zcodes ⟨184, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨184, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨184, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_185 : evalVec αcode (Zcodes ⟨185, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨185, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_185 (j : Fin 250) (hji : j < ⟨185, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨185, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨185, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_185 : evalDTerms (fastPsiTerms ⟨185, by norm_num⟩) (Zcodes ⟨185, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨185, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨185, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_186 : evalVec αcode (Zcodes ⟨186, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨186, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_186 (j : Fin 250) (hji : j < ⟨186, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨186, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨186, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_186 : evalDTerms (fastPsiTerms ⟨186, by norm_num⟩) (Zcodes ⟨186, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨186, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨186, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_187 : evalVec αcode (Zcodes ⟨187, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨187, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_187 (j : Fin 250) (hji : j < ⟨187, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨187, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨187, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_187 : evalDTerms (fastPsiTerms ⟨187, by norm_num⟩) (Zcodes ⟨187, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨187, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨187, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_188 : evalVec αcode (Zcodes ⟨188, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨188, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_188 (j : Fin 250) (hji : j < ⟨188, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨188, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨188, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_188 : evalDTerms (fastPsiTerms ⟨188, by norm_num⟩) (Zcodes ⟨188, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨188, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨188, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_189 : evalVec αcode (Zcodes ⟨189, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨189, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_189 (j : Fin 250) (hji : j < ⟨189, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨189, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨189, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_189 : evalDTerms (fastPsiTerms ⟨189, by norm_num⟩) (Zcodes ⟨189, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨189, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨189, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_190 : evalVec αcode (Zcodes ⟨190, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨190, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_190 (j : Fin 250) (hji : j < ⟨190, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨190, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨190, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_190 : evalDTerms (fastPsiTerms ⟨190, by norm_num⟩) (Zcodes ⟨190, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨190, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨190, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_191 : evalVec αcode (Zcodes ⟨191, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_23_true ⟨191, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_191 (j : Fin 250) (hji : j < ⟨191, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨191, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_23_true ⟨191, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_191 : evalDTerms (fastPsiTerms ⟨191, by norm_num⟩) (Zcodes ⟨191, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_23_true ⟨191, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨191, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
