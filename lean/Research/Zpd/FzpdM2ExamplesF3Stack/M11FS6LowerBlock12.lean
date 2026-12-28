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

/-! Kernel certificate block rows 96 through 103. -/

def zeroCheck_12 : Bool :=
  allFinFast 250 fun i =>
    if 96 ≤ i.val ∧ i.val < 104 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_12 : Bool :=
  allFinFast 250 fun i =>
    if 96 ≤ i.val ∧ i.val < 104 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_12_true : zeroCheck_12 = true := by
  rfl

lemma triCheck_12_true : triCheck_12 = true := by
  rfl

lemma zeroRow_96 : evalVec αcode (Zcodes ⟨96, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨96, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_96 (j : Fin 250) (hji : j < ⟨96, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨96, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨96, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_96 : evalDTerms (fastPsiTerms ⟨96, by norm_num⟩) (Zcodes ⟨96, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨96, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨96, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_97 : evalVec αcode (Zcodes ⟨97, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨97, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_97 (j : Fin 250) (hji : j < ⟨97, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨97, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨97, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_97 : evalDTerms (fastPsiTerms ⟨97, by norm_num⟩) (Zcodes ⟨97, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨97, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨97, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_98 : evalVec αcode (Zcodes ⟨98, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨98, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_98 (j : Fin 250) (hji : j < ⟨98, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨98, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨98, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_98 : evalDTerms (fastPsiTerms ⟨98, by norm_num⟩) (Zcodes ⟨98, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨98, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨98, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_99 : evalVec αcode (Zcodes ⟨99, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨99, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_99 (j : Fin 250) (hji : j < ⟨99, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨99, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨99, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_99 : evalDTerms (fastPsiTerms ⟨99, by norm_num⟩) (Zcodes ⟨99, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨99, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨99, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_100 : evalVec αcode (Zcodes ⟨100, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨100, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_100 (j : Fin 250) (hji : j < ⟨100, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨100, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨100, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_100 : evalDTerms (fastPsiTerms ⟨100, by norm_num⟩) (Zcodes ⟨100, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨100, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨100, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_101 : evalVec αcode (Zcodes ⟨101, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨101, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_101 (j : Fin 250) (hji : j < ⟨101, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨101, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨101, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_101 : evalDTerms (fastPsiTerms ⟨101, by norm_num⟩) (Zcodes ⟨101, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨101, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨101, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_102 : evalVec αcode (Zcodes ⟨102, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨102, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_102 (j : Fin 250) (hji : j < ⟨102, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨102, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨102, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_102 : evalDTerms (fastPsiTerms ⟨102, by norm_num⟩) (Zcodes ⟨102, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨102, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨102, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_103 : evalVec αcode (Zcodes ⟨103, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_12_true ⟨103, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_103 (j : Fin 250) (hji : j < ⟨103, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨103, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_12_true ⟨103, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_103 : evalDTerms (fastPsiTerms ⟨103, by norm_num⟩) (Zcodes ⟨103, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_12_true ⟨103, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨103, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
