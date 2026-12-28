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

/-! Kernel certificate block rows 80 through 87. -/

def zeroCheck_10 : Bool :=
  allFinFast 251 fun i =>
    if 80 ≤ i.val ∧ i.val < 88 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_10 : Bool :=
  allFinFast 251 fun i =>
    if 80 ≤ i.val ∧ i.val < 88 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_10_true : zeroCheck_10 = true := by
  rfl

lemma triCheck_10_true : triCheck_10 = true := by
  rfl

lemma zeroRow_80 : evalVec αcode (Zcodes ⟨80, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨80, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_80 (j : Fin 251) (hji : j < ⟨80, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨80, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨80, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_80 : evalDTerms (fastPsiTerms ⟨80, by norm_num⟩) (Zcodes ⟨80, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨80, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨80, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_81 : evalVec αcode (Zcodes ⟨81, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨81, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_81 (j : Fin 251) (hji : j < ⟨81, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨81, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨81, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_81 : evalDTerms (fastPsiTerms ⟨81, by norm_num⟩) (Zcodes ⟨81, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨81, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨81, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_82 : evalVec αcode (Zcodes ⟨82, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨82, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_82 (j : Fin 251) (hji : j < ⟨82, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨82, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨82, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_82 : evalDTerms (fastPsiTerms ⟨82, by norm_num⟩) (Zcodes ⟨82, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨82, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨82, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_83 : evalVec αcode (Zcodes ⟨83, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨83, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_83 (j : Fin 251) (hji : j < ⟨83, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨83, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨83, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_83 : evalDTerms (fastPsiTerms ⟨83, by norm_num⟩) (Zcodes ⟨83, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨83, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨83, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_84 : evalVec αcode (Zcodes ⟨84, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨84, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_84 (j : Fin 251) (hji : j < ⟨84, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨84, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨84, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_84 : evalDTerms (fastPsiTerms ⟨84, by norm_num⟩) (Zcodes ⟨84, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨84, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨84, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_85 : evalVec αcode (Zcodes ⟨85, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨85, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_85 (j : Fin 251) (hji : j < ⟨85, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨85, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨85, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_85 : evalDTerms (fastPsiTerms ⟨85, by norm_num⟩) (Zcodes ⟨85, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨85, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨85, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_86 : evalVec αcode (Zcodes ⟨86, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨86, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_86 (j : Fin 251) (hji : j < ⟨86, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨86, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨86, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_86 : evalDTerms (fastPsiTerms ⟨86, by norm_num⟩) (Zcodes ⟨86, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨86, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨86, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_87 : evalVec αcode (Zcodes ⟨87, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_10_true ⟨87, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_87 (j : Fin 251) (hji : j < ⟨87, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨87, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_10_true ⟨87, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_87 : evalDTerms (fastPsiTerms ⟨87, by norm_num⟩) (Zcodes ⟨87, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_10_true ⟨87, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨87, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
