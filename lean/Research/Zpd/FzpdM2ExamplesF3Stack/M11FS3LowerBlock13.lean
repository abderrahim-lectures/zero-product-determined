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

/-! Kernel certificate block rows 104 through 111. -/

def zeroCheck_13 : Bool :=
  allFinFast 251 fun i =>
    if 104 ≤ i.val ∧ i.val < 112 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_13 : Bool :=
  allFinFast 251 fun i =>
    if 104 ≤ i.val ∧ i.val < 112 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_13_true : zeroCheck_13 = true := by
  rfl

lemma triCheck_13_true : triCheck_13 = true := by
  rfl

lemma zeroRow_104 : evalVec αcode (Zcodes ⟨104, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨104, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_104 (j : Fin 251) (hji : j < ⟨104, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨104, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨104, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_104 : evalDTerms (fastPsiTerms ⟨104, by norm_num⟩) (Zcodes ⟨104, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨104, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨104, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_105 : evalVec αcode (Zcodes ⟨105, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨105, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_105 (j : Fin 251) (hji : j < ⟨105, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨105, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨105, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_105 : evalDTerms (fastPsiTerms ⟨105, by norm_num⟩) (Zcodes ⟨105, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨105, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨105, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_106 : evalVec αcode (Zcodes ⟨106, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨106, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_106 (j : Fin 251) (hji : j < ⟨106, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨106, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨106, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_106 : evalDTerms (fastPsiTerms ⟨106, by norm_num⟩) (Zcodes ⟨106, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨106, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨106, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_107 : evalVec αcode (Zcodes ⟨107, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨107, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_107 (j : Fin 251) (hji : j < ⟨107, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨107, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨107, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_107 : evalDTerms (fastPsiTerms ⟨107, by norm_num⟩) (Zcodes ⟨107, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨107, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨107, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_108 : evalVec αcode (Zcodes ⟨108, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨108, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_108 (j : Fin 251) (hji : j < ⟨108, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨108, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨108, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_108 : evalDTerms (fastPsiTerms ⟨108, by norm_num⟩) (Zcodes ⟨108, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨108, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨108, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_109 : evalVec αcode (Zcodes ⟨109, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨109, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_109 (j : Fin 251) (hji : j < ⟨109, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨109, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨109, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_109 : evalDTerms (fastPsiTerms ⟨109, by norm_num⟩) (Zcodes ⟨109, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨109, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨109, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_110 : evalVec αcode (Zcodes ⟨110, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨110, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_110 (j : Fin 251) (hji : j < ⟨110, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨110, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨110, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_110 : evalDTerms (fastPsiTerms ⟨110, by norm_num⟩) (Zcodes ⟨110, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨110, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨110, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_111 : evalVec αcode (Zcodes ⟨111, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_13_true ⟨111, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_111 (j : Fin 251) (hji : j < ⟨111, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨111, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_13_true ⟨111, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_111 : evalDTerms (fastPsiTerms ⟨111, by norm_num⟩) (Zcodes ⟨111, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_13_true ⟨111, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨111, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
