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

/-! Kernel certificate block rows 160 through 167. -/

def zeroCheck_20 : Bool :=
  allFinFast 251 fun i =>
    if 160 ≤ i.val ∧ i.val < 168 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_20 : Bool :=
  allFinFast 251 fun i =>
    if 160 ≤ i.val ∧ i.val < 168 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_20_true : zeroCheck_20 = true := by
  rfl

lemma triCheck_20_true : triCheck_20 = true := by
  rfl

lemma zeroRow_160 : evalVec αcode (Zcodes ⟨160, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨160, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_160 (j : Fin 251) (hji : j < ⟨160, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨160, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨160, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_160 : evalDTerms (fastPsiTerms ⟨160, by norm_num⟩) (Zcodes ⟨160, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨160, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨160, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_161 : evalVec αcode (Zcodes ⟨161, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨161, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_161 (j : Fin 251) (hji : j < ⟨161, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨161, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨161, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_161 : evalDTerms (fastPsiTerms ⟨161, by norm_num⟩) (Zcodes ⟨161, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨161, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨161, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_162 : evalVec αcode (Zcodes ⟨162, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨162, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_162 (j : Fin 251) (hji : j < ⟨162, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨162, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨162, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_162 : evalDTerms (fastPsiTerms ⟨162, by norm_num⟩) (Zcodes ⟨162, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨162, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨162, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_163 : evalVec αcode (Zcodes ⟨163, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨163, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_163 (j : Fin 251) (hji : j < ⟨163, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨163, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨163, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_163 : evalDTerms (fastPsiTerms ⟨163, by norm_num⟩) (Zcodes ⟨163, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨163, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨163, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_164 : evalVec αcode (Zcodes ⟨164, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨164, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_164 (j : Fin 251) (hji : j < ⟨164, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨164, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨164, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_164 : evalDTerms (fastPsiTerms ⟨164, by norm_num⟩) (Zcodes ⟨164, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨164, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨164, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_165 : evalVec αcode (Zcodes ⟨165, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨165, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_165 (j : Fin 251) (hji : j < ⟨165, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨165, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨165, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_165 : evalDTerms (fastPsiTerms ⟨165, by norm_num⟩) (Zcodes ⟨165, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨165, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨165, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_166 : evalVec αcode (Zcodes ⟨166, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨166, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_166 (j : Fin 251) (hji : j < ⟨166, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨166, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨166, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_166 : evalDTerms (fastPsiTerms ⟨166, by norm_num⟩) (Zcodes ⟨166, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨166, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨166, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_167 : evalVec αcode (Zcodes ⟨167, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_20_true ⟨167, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_167 (j : Fin 251) (hji : j < ⟨167, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨167, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_20_true ⟨167, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_167 : evalDTerms (fastPsiTerms ⟨167, by norm_num⟩) (Zcodes ⟨167, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_20_true ⟨167, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨167, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
