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

/-! Kernel certificate block rows 232 through 239. -/

def zeroCheck_29 : Bool :=
  allFinFast 250 fun i =>
    if 232 ≤ i.val ∧ i.val < 240 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_29 : Bool :=
  allFinFast 250 fun i =>
    if 232 ≤ i.val ∧ i.val < 240 then
      allFinFast 250 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_29_true : zeroCheck_29 = true := by
  rfl

lemma triCheck_29_true : triCheck_29 = true := by
  rfl

lemma zeroRow_232 : evalVec αcode (Zcodes ⟨232, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨232, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_232 (j : Fin 250) (hji : j < ⟨232, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨232, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨232, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_232 : evalDTerms (fastPsiTerms ⟨232, by norm_num⟩) (Zcodes ⟨232, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨232, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨232, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_233 : evalVec αcode (Zcodes ⟨233, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨233, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_233 (j : Fin 250) (hji : j < ⟨233, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨233, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨233, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_233 : evalDTerms (fastPsiTerms ⟨233, by norm_num⟩) (Zcodes ⟨233, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨233, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨233, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_234 : evalVec αcode (Zcodes ⟨234, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨234, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_234 (j : Fin 250) (hji : j < ⟨234, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨234, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨234, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_234 : evalDTerms (fastPsiTerms ⟨234, by norm_num⟩) (Zcodes ⟨234, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨234, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨234, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_235 : evalVec αcode (Zcodes ⟨235, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨235, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_235 (j : Fin 250) (hji : j < ⟨235, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨235, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨235, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_235 : evalDTerms (fastPsiTerms ⟨235, by norm_num⟩) (Zcodes ⟨235, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨235, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨235, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_236 : evalVec αcode (Zcodes ⟨236, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨236, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_236 (j : Fin 250) (hji : j < ⟨236, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨236, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨236, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_236 : evalDTerms (fastPsiTerms ⟨236, by norm_num⟩) (Zcodes ⟨236, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨236, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨236, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_237 : evalVec αcode (Zcodes ⟨237, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨237, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_237 (j : Fin 250) (hji : j < ⟨237, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨237, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨237, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_237 : evalDTerms (fastPsiTerms ⟨237, by norm_num⟩) (Zcodes ⟨237, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨237, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨237, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_238 : evalVec αcode (Zcodes ⟨238, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨238, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_238 (j : Fin 250) (hji : j < ⟨238, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨238, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨238, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_238 : evalDTerms (fastPsiTerms ⟨238, by norm_num⟩) (Zcodes ⟨238, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨238, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨238, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_239 : evalVec αcode (Zcodes ⟨239, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_29_true ⟨239, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_239 (j : Fin 250) (hji : j < ⟨239, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨239, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_29_true ⟨239, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_239 : evalDTerms (fastPsiTerms ⟨239, by norm_num⟩) (Zcodes ⟨239, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_29_true ⟨239, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨239, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS6.Lower
