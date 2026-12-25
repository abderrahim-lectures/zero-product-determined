import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdBaseChange
import Research.Zpd.FzpdM2Char2
import Research.Zpd.FzpdM2Deg3

/-!
# Bridge lemmas and first degree-three paper results
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.M7

variable {F : Type*} [Field F]

@[simp] lemma list_prod_ofFn_fin3 {M : Type*} [Monoid M] (x : Fin 3 → M) :
    (List.ofFn fun i : Fin 3 => x i).prod = x 0 * x 1 * x 2 := by
  simp [List.ofFn_succ, List.prod_cons, mul_assoc]

lemma evalMap_eq_toML3 (f : Equiv.Perm (Fin 3) → F) :
    Zpd.FzpdM2.evalMap f = Zpd.FZPDM2.toML3 f := by
  apply MultilinearMap.ext
  intro x
  rw [Zpd.FzpdM2.evalMap_apply, Zpd.FZPDM2.toML3_apply, Zpd.evalP3]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Zpd.wordEval, list_prod_ofFn_fin3]

lemma toML3_eq_evalMap (f : Equiv.Perm (Fin 3) → F) :
    Zpd.FZPDM2.toML3 f = Zpd.FzpdM2.evalMap f :=
  (evalMap_eq_toML3 f).symm

lemma isFZPD3_iff_toML3 (α : Zpd.FzpdM2.P3c F) :
    Zpd.FzpdM2.IsFZPD3 α ↔
      Zpd.IsFZPD (K := F) (A := Zpd.FzpdM2.M2 F) 3
        (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 α)) := by
  change Zpd.IsFZPD (K := F) (A := Zpd.FzpdM2.M2 F) 3
      (Zpd.FzpdM2.evalMap (Zpd.FzpdM2.coeffP3 α)) ↔ _
  rw [evalMap_eq_toML3]

lemma w_symm_pv1 : Zpd.w.symm Zpd.pv1 = 0 := by
  rw [← Zpd.w_zero]; exact Zpd.w.symm_apply_apply 0
lemma w_symm_pv2 : Zpd.w.symm Zpd.pv2 = 1 := by
  rw [← Zpd.w_one]; exact Zpd.w.symm_apply_apply 1
lemma w_symm_pv3 : Zpd.w.symm Zpd.pv3 = 2 := by
  rw [← Zpd.w_two]; exact Zpd.w.symm_apply_apply 2
lemma w_symm_pv4 : Zpd.w.symm Zpd.pv4 = 3 := by
  rw [← Zpd.w_three]; exact Zpd.w.symm_apply_apply 3
lemma w_symm_pv5 : Zpd.w.symm Zpd.pv5 = 4 := by
  rw [← Zpd.w_four]; exact Zpd.w.symm_apply_apply 4
lemma w_symm_pv6 : Zpd.w.symm Zpd.pv6 = 5 := by
  rw [← Zpd.w_five]; exact Zpd.w.symm_apply_apply 5

lemma perm3Equiv_symm_pv1 : Zpd.FZPDM2.perm3Equiv.symm Zpd.pv1 = 0 := by
  apply Zpd.FZPDM2.perm3Equiv.injective
  change Zpd.FZPDM2.perm3Equiv (Zpd.FZPDM2.perm3Equiv.symm Zpd.pv1) = Zpd.pv1
  rw [Equiv.apply_symm_apply]
lemma perm3Equiv_symm_pv2 : Zpd.FZPDM2.perm3Equiv.symm Zpd.pv2 = 2 := by
  apply Zpd.FZPDM2.perm3Equiv.injective
  change Zpd.FZPDM2.perm3Equiv (Zpd.FZPDM2.perm3Equiv.symm Zpd.pv2) = Zpd.pv2
  rw [Equiv.apply_symm_apply]
lemma perm3Equiv_symm_pv3 : Zpd.FZPDM2.perm3Equiv.symm Zpd.pv3 = 3 := by
  apply Zpd.FZPDM2.perm3Equiv.injective
  change Zpd.FZPDM2.perm3Equiv (Zpd.FZPDM2.perm3Equiv.symm Zpd.pv3) = Zpd.pv3
  rw [Equiv.apply_symm_apply]
lemma perm3Equiv_symm_pv4 : Zpd.FZPDM2.perm3Equiv.symm Zpd.pv4 = 5 := by
  apply Zpd.FZPDM2.perm3Equiv.injective
  change Zpd.FZPDM2.perm3Equiv (Zpd.FZPDM2.perm3Equiv.symm Zpd.pv4) = Zpd.pv4
  rw [Equiv.apply_symm_apply]
lemma perm3Equiv_symm_pv5 : Zpd.FZPDM2.perm3Equiv.symm Zpd.pv5 = 4 := by
  apply Zpd.FZPDM2.perm3Equiv.injective
  change Zpd.FZPDM2.perm3Equiv (Zpd.FZPDM2.perm3Equiv.symm Zpd.pv5) = Zpd.pv5
  rw [Equiv.apply_symm_apply]
lemma perm3Equiv_symm_pv6 : Zpd.FZPDM2.perm3Equiv.symm Zpd.pv6 = 1 := by
  apply Zpd.FZPDM2.perm3Equiv.injective
  change Zpd.FZPDM2.perm3Equiv (Zpd.FZPDM2.perm3Equiv.symm Zpd.pv6) = Zpd.pv6
  rw [Equiv.apply_symm_apply]

lemma coeffP3_char2Alpha_succ [CharP F 2] (t : F) :
    Zpd.FzpdM2.coeffP3 (Zpd.FzpdM2.char2Alpha (1 + t)) =
      Zpd.FZPDM2.alphaT t := by
  have h11 : (1 : F) + 1 = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have htwo : (1 : F) + 1 = (2 : F) := by norm_num
    rw [htwo, h2]
  have hsum : (1 : F) + (1 + t) = t := by
    rw [← add_assoc, h11, zero_add]
  funext σ
  obtain ⟨i, rfl⟩ := Zpd.w.surjective σ
  fin_cases i <;>
    simp [Zpd.FzpdM2.coeffP3, Zpd.FZPDM2.alphaT, Zpd.FZPDM2.mkP3,
      Zpd.FzpdM2.char2Alpha, Zpd.FzpdM2.lexPos3,
      w_symm_pv1, w_symm_pv2, w_symm_pv3, w_symm_pv4, w_symm_pv5, w_symm_pv6,
      perm3Equiv_symm_pv1, perm3Equiv_symm_pv2, perm3Equiv_symm_pv3,
      perm3Equiv_symm_pv4, perm3Equiv_symm_pv5, perm3Equiv_symm_pv6, hsum]

/-- Theorem `thm:char2-family` in the paper's lexicographic coefficient
convention. -/
theorem paper_thm_char2_family :
    Zpd.FzpdM2.Statement_char2_family := by
  intro F _ _ t ht0 ht1
  have h11 : (1 : F) + 1 = 0 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have htwo : (1 : F) + 1 = (2 : F) := by norm_num
    rw [htwo, h2]
  let s : F := 1 + t
  have hs0 : s ≠ 0 := by
    intro h
    dsimp only [s] at h
    apply ht1
    calc t = (1 + 1) + t := by rw [h11, zero_add]
      _ = 1 + (1 + t) := by rw [add_assoc]
      _ = 1 + 0 := by rw [h]
      _ = 1 := add_zero 1
  have hs1 : s ≠ 1 := by
    intro h
    dsimp only [s] at h
    apply ht0
    calc t = (1 + 1) + t := by rw [h11, zero_add]
      _ = 1 + (1 + t) := by rw [add_assoc]
      _ = 1 + 1 := by rw [h]
      _ = 0 := h11
  have hrew : (1 : F) + s = t := by
    dsimp [s]
    rw [← add_assoc, h11, zero_add]
  have heq : Zpd.FzpdM2.coeffP3 (Zpd.FzpdM2.char2Alpha t) =
      Zpd.FZPDM2.alphaT s := by
    rw [← hrew]
    exact coeffP3_char2Alpha_succ s
  intro hz
  have hz' : Zpd.IsFZPD (K := F) (A := Zpd.FzpdM2.M2 F) 3
      (Zpd.FZPDM2.toML3 (Zpd.FZPDM2.alphaT s)) := by
    have h := (isFZPD3_iff_toML3 (Zpd.FzpdM2.char2Alpha t)).mp hz
    rwa [heq] at h
  exact Zpd.FZPDM2.char2_family_not_fzpd s hs0 hs1 hz'

end Zpd.FZPDM2.M7
