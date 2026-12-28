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

/-! Kernel certificate block rows 192 through 199. -/

def zeroCheck_24 : Bool :=
  allFinFast 251 fun i =>
    if 192 ≤ i.val ∧ i.val < 200 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_24 : Bool :=
  allFinFast 251 fun i =>
    if 192 ≤ i.val ∧ i.val < 200 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_24_true : zeroCheck_24 = true := by
  rfl

lemma triCheck_24_true : triCheck_24 = true := by
  rfl

lemma zeroRow_192 : evalVec αcode (Zcodes ⟨192, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨192, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_192 (j : Fin 251) (hji : j < ⟨192, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨192, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨192, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_192 : evalDTerms (fastPsiTerms ⟨192, by norm_num⟩) (Zcodes ⟨192, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨192, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨192, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_193 : evalVec αcode (Zcodes ⟨193, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨193, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_193 (j : Fin 251) (hji : j < ⟨193, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨193, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨193, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_193 : evalDTerms (fastPsiTerms ⟨193, by norm_num⟩) (Zcodes ⟨193, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨193, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨193, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_194 : evalVec αcode (Zcodes ⟨194, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨194, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_194 (j : Fin 251) (hji : j < ⟨194, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨194, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨194, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_194 : evalDTerms (fastPsiTerms ⟨194, by norm_num⟩) (Zcodes ⟨194, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨194, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨194, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_195 : evalVec αcode (Zcodes ⟨195, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨195, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_195 (j : Fin 251) (hji : j < ⟨195, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨195, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨195, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_195 : evalDTerms (fastPsiTerms ⟨195, by norm_num⟩) (Zcodes ⟨195, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨195, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨195, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_196 : evalVec αcode (Zcodes ⟨196, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨196, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_196 (j : Fin 251) (hji : j < ⟨196, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨196, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨196, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_196 : evalDTerms (fastPsiTerms ⟨196, by norm_num⟩) (Zcodes ⟨196, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨196, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨196, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_197 : evalVec αcode (Zcodes ⟨197, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨197, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_197 (j : Fin 251) (hji : j < ⟨197, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨197, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨197, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_197 : evalDTerms (fastPsiTerms ⟨197, by norm_num⟩) (Zcodes ⟨197, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨197, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨197, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_198 : evalVec αcode (Zcodes ⟨198, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨198, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_198 (j : Fin 251) (hji : j < ⟨198, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨198, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨198, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_198 : evalDTerms (fastPsiTerms ⟨198, by norm_num⟩) (Zcodes ⟨198, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨198, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨198, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_199 : evalVec αcode (Zcodes ⟨199, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_24_true ⟨199, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_199 (j : Fin 251) (hji : j < ⟨199, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨199, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_24_true ⟨199, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_199 : evalDTerms (fastPsiTerms ⟨199, by norm_num⟩) (Zcodes ⟨199, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_24_true ⟨199, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨199, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
