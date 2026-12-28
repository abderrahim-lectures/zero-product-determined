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

/-! Kernel certificate block rows 136 through 143. -/

def zeroCheck_17 : Bool :=
  allFinFast 251 fun i =>
    if 136 ≤ i.val ∧ i.val < 144 then
      allFinFast 4 fun r => decide (evalVec αcode (Zcodes i) r = 0)
    else true

def triCheck_17 : Bool :=
  allFinFast 251 fun i =>
    if 136 ≤ i.val ∧ i.val < 144 then
      allFinFast 251 fun j =>
        if j.val < i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 0)
        else if j.val = i.val then decide (evalDTermsFast (fastPsiTerms j) (Zcodes i) = 1)
        else true
    else true

lemma zeroCheck_17_true : zeroCheck_17 = true := by
  rfl

lemma triCheck_17_true : triCheck_17 = true := by
  rfl

lemma zeroRow_136 : evalVec αcode (Zcodes ⟨136, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨136, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_136 (j : Fin 251) (hji : j < ⟨136, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨136, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨136, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_136 : evalDTerms (fastPsiTerms ⟨136, by norm_num⟩) (Zcodes ⟨136, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨136, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨136, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_137 : evalVec αcode (Zcodes ⟨137, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨137, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_137 (j : Fin 251) (hji : j < ⟨137, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨137, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨137, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_137 : evalDTerms (fastPsiTerms ⟨137, by norm_num⟩) (Zcodes ⟨137, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨137, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨137, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_138 : evalVec αcode (Zcodes ⟨138, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨138, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_138 (j : Fin 251) (hji : j < ⟨138, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨138, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨138, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_138 : evalDTerms (fastPsiTerms ⟨138, by norm_num⟩) (Zcodes ⟨138, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨138, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨138, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_139 : evalVec αcode (Zcodes ⟨139, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨139, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_139 (j : Fin 251) (hji : j < ⟨139, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨139, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨139, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_139 : evalDTerms (fastPsiTerms ⟨139, by norm_num⟩) (Zcodes ⟨139, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨139, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨139, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_140 : evalVec αcode (Zcodes ⟨140, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨140, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_140 (j : Fin 251) (hji : j < ⟨140, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨140, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨140, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_140 : evalDTerms (fastPsiTerms ⟨140, by norm_num⟩) (Zcodes ⟨140, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨140, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨140, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_141 : evalVec αcode (Zcodes ⟨141, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨141, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_141 (j : Fin 251) (hji : j < ⟨141, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨141, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨141, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_141 : evalDTerms (fastPsiTerms ⟨141, by norm_num⟩) (Zcodes ⟨141, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨141, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨141, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_142 : evalVec αcode (Zcodes ⟨142, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨142, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_142 (j : Fin 251) (hji : j < ⟨142, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨142, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨142, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_142 : evalDTerms (fastPsiTerms ⟨142, by norm_num⟩) (Zcodes ⟨142, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨142, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨142, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma zeroRow_143 : evalVec αcode (Zcodes ⟨143, by norm_num⟩) = zeroVec := by
  funext r
  have h := allFinFast_spec zeroCheck_17_true ⟨143, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have hz : zeroVec r = 0 := by fin_cases r <;> rfl
  rw [hz]
  exact of_decide_eq_true (allFinFast_spec h r)

lemma triOff_143 (j : Fin 251) (hji : j < ⟨143, by norm_num⟩) :
    evalDTerms (fastPsiTerms j) (Zcodes ⟨143, by norm_num⟩) = 0 := by
  have h := allFinFast_spec triCheck_17_true ⟨143, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h j
  rw [if_pos (show j.val < _ from hji)] at h'
  have hfast := of_decide_eq_true h'
  rw [evalDTermsFast_eq] at hfast
  exact hfast

lemma triDiag_143 : evalDTerms (fastPsiTerms ⟨143, by norm_num⟩) (Zcodes ⟨143, by norm_num⟩) = 1 := by
  have h := allFinFast_spec triCheck_17_true ⟨143, by norm_num⟩
  rw [if_pos (by norm_num)] at h
  have h' := allFinFast_spec h ⟨143, by norm_num⟩
  have hfast := of_decide_eq_true (by simpa only [lt_irrefl, if_false, if_true] using h')
  rw [evalDTermsFast_eq] at hfast
  exact hfast

end Zpd.FzpdM2.ExamplesF3.FS3.Lower
