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

/-! Kernel certificate block rows 64 through 71. -/

def zeroCheck_08 : Bool :=
  allFinFast 251 fun i =>
    if 64 ≤ i.val ∧ i.val < 72 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_08 : Bool :=
  allFinFast 251 fun i =>
    if 64 ≤ i.val ∧ i.val < 72 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_08_true : zeroCheck_08 = true := by
  rfl

lemma triCheck_08_true : triCheck_08 = true := by
  rfl

lemma zeroRow_64 : evalVec αcode (Zcodes ⟨64, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨64, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_64 (j : Fin 251) (hji : j < ⟨64, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨64, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨64, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_64 : evalDTerms (fastPsiTerms ⟨64, by norm_num⟩) (Zcodes ⟨64, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨64, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨64, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_65 : evalVec αcode (Zcodes ⟨65, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨65, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_65 (j : Fin 251) (hji : j < ⟨65, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨65, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨65, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_65 : evalDTerms (fastPsiTerms ⟨65, by norm_num⟩) (Zcodes ⟨65, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨65, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨65, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_66 : evalVec αcode (Zcodes ⟨66, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨66, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_66 (j : Fin 251) (hji : j < ⟨66, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨66, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨66, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_66 : evalDTerms (fastPsiTerms ⟨66, by norm_num⟩) (Zcodes ⟨66, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨66, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨66, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_67 : evalVec αcode (Zcodes ⟨67, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨67, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_67 (j : Fin 251) (hji : j < ⟨67, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨67, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨67, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_67 : evalDTerms (fastPsiTerms ⟨67, by norm_num⟩) (Zcodes ⟨67, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨67, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨67, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_68 : evalVec αcode (Zcodes ⟨68, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨68, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_68 (j : Fin 251) (hji : j < ⟨68, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨68, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨68, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_68 : evalDTerms (fastPsiTerms ⟨68, by norm_num⟩) (Zcodes ⟨68, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨68, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨68, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_69 : evalVec αcode (Zcodes ⟨69, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨69, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_69 (j : Fin 251) (hji : j < ⟨69, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨69, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨69, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_69 : evalDTerms (fastPsiTerms ⟨69, by norm_num⟩) (Zcodes ⟨69, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨69, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨69, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_70 : evalVec αcode (Zcodes ⟨70, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨70, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_70 (j : Fin 251) (hji : j < ⟨70, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨70, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨70, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_70 : evalDTerms (fastPsiTerms ⟨70, by norm_num⟩) (Zcodes ⟨70, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨70, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨70, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_71 : evalVec αcode (Zcodes ⟨71, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_08_true ⟨71, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_71 (j : Fin 251) (hji : j < ⟨71, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨71, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_08_true ⟨71, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_71 : evalDTerms (fastPsiTerms ⟨71, by norm_num⟩) (Zcodes ⟨71, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_08_true ⟨71, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨71, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
