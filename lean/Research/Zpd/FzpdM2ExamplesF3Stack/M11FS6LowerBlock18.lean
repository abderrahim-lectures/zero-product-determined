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

/-! Kernel certificate block rows 144 through 151. -/

def zeroCheck_18 : Bool :=
  allFinFast 250 fun i =>
    if 144 ≤ i.val ∧ i.val < 152 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_18 : Bool :=
  allFinFast 250 fun i =>
    if 144 ≤ i.val ∧ i.val < 152 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_18_true : zeroCheck_18 = true := by
  rfl

lemma triCheck_18_true : triCheck_18 = true := by
  rfl

lemma zeroRow_144 : evalVec αcode (Zcodes ⟨144, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨144, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_144 (j : Fin 250) (hji : j < ⟨144, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨144, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨144, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_144 : evalDTerms (fastPsiTerms ⟨144, by norm_num⟩) (Zcodes ⟨144, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨144, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨144, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_145 : evalVec αcode (Zcodes ⟨145, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨145, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_145 (j : Fin 250) (hji : j < ⟨145, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨145, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨145, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_145 : evalDTerms (fastPsiTerms ⟨145, by norm_num⟩) (Zcodes ⟨145, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨145, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨145, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_146 : evalVec αcode (Zcodes ⟨146, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨146, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_146 (j : Fin 250) (hji : j < ⟨146, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨146, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨146, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_146 : evalDTerms (fastPsiTerms ⟨146, by norm_num⟩) (Zcodes ⟨146, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨146, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨146, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_147 : evalVec αcode (Zcodes ⟨147, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨147, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_147 (j : Fin 250) (hji : j < ⟨147, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨147, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨147, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_147 : evalDTerms (fastPsiTerms ⟨147, by norm_num⟩) (Zcodes ⟨147, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨147, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨147, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_148 : evalVec αcode (Zcodes ⟨148, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨148, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_148 (j : Fin 250) (hji : j < ⟨148, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨148, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨148, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_148 : evalDTerms (fastPsiTerms ⟨148, by norm_num⟩) (Zcodes ⟨148, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨148, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨148, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_149 : evalVec αcode (Zcodes ⟨149, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨149, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_149 (j : Fin 250) (hji : j < ⟨149, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨149, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨149, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_149 : evalDTerms (fastPsiTerms ⟨149, by norm_num⟩) (Zcodes ⟨149, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨149, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨149, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_150 : evalVec αcode (Zcodes ⟨150, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨150, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_150 (j : Fin 250) (hji : j < ⟨150, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨150, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨150, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_150 : evalDTerms (fastPsiTerms ⟨150, by norm_num⟩) (Zcodes ⟨150, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨150, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨150, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_151 : evalVec αcode (Zcodes ⟨151, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_18_true ⟨151, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_151 (j : Fin 250) (hji : j < ⟨151, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨151, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_18_true ⟨151, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_151 : evalDTerms (fastPsiTerms ⟨151, by norm_num⟩) (Zcodes ⟨151, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_18_true ⟨151, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨151, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
