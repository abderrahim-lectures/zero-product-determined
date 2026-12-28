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

/-! Kernel certificate block rows 208 through 215. -/

def zeroCheck_26 : Bool :=
  allFinFast 251 fun i =>
    if 208 ≤ i.val ∧ i.val < 216 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_26 : Bool :=
  allFinFast 251 fun i =>
    if 208 ≤ i.val ∧ i.val < 216 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_26_true : zeroCheck_26 = true := by
  rfl

lemma triCheck_26_true : triCheck_26 = true := by
  rfl

lemma zeroRow_208 : evalVec αcode (Zcodes ⟨208, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨208, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_208 (j : Fin 251) (hji : j < ⟨208, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨208, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨208, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_208 : evalDTerms (fastPsiTerms ⟨208, by norm_num⟩) (Zcodes ⟨208, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨208, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨208, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_209 : evalVec αcode (Zcodes ⟨209, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨209, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_209 (j : Fin 251) (hji : j < ⟨209, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨209, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨209, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_209 : evalDTerms (fastPsiTerms ⟨209, by norm_num⟩) (Zcodes ⟨209, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨209, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨209, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_210 : evalVec αcode (Zcodes ⟨210, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨210, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_210 (j : Fin 251) (hji : j < ⟨210, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨210, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨210, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_210 : evalDTerms (fastPsiTerms ⟨210, by norm_num⟩) (Zcodes ⟨210, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨210, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨210, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_211 : evalVec αcode (Zcodes ⟨211, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨211, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_211 (j : Fin 251) (hji : j < ⟨211, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨211, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨211, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_211 : evalDTerms (fastPsiTerms ⟨211, by norm_num⟩) (Zcodes ⟨211, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨211, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨211, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_212 : evalVec αcode (Zcodes ⟨212, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨212, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_212 (j : Fin 251) (hji : j < ⟨212, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨212, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨212, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_212 : evalDTerms (fastPsiTerms ⟨212, by norm_num⟩) (Zcodes ⟨212, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨212, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨212, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_213 : evalVec αcode (Zcodes ⟨213, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨213, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_213 (j : Fin 251) (hji : j < ⟨213, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨213, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨213, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_213 : evalDTerms (fastPsiTerms ⟨213, by norm_num⟩) (Zcodes ⟨213, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨213, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨213, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_214 : evalVec αcode (Zcodes ⟨214, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨214, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_214 (j : Fin 251) (hji : j < ⟨214, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨214, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨214, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_214 : evalDTerms (fastPsiTerms ⟨214, by norm_num⟩) (Zcodes ⟨214, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨214, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨214, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_215 : evalVec αcode (Zcodes ⟨215, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_26_true ⟨215, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_215 (j : Fin 251) (hji : j < ⟨215, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨215, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_26_true ⟨215, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_215 : evalDTerms (fastPsiTerms ⟨215, by norm_num⟩) (Zcodes ⟨215, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_26_true ⟨215, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨215, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
