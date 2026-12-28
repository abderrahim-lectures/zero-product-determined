import Research.Zpd.Support3FastCert

/-!
# Support-one quartics over `F₃`

A single checked representative at word index `23` covers every support-one
vector after an explicit corrected relabelling and a nonzero scaling.  The
main theorem keeps that representative's positivity as an explicit argument;
the certificate module discharges it without any further assumption.
-/

open scoped BigOperators
open Matrix
open Module
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FzpdM2.SupportF3

/-- Coefficients of the single reversed lexicographic word at index `23`. -/
def singleWordCoeff : Fin 24 → Nat :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The semantic single-word representative used by the checked certificate. -/
def singleWord : P4c (ZMod 3) := fun j => (singleWordCoeff j : ZMod 3)

/-- Pointwise formula for the single-word representative. -/
lemma singleWord_apply (j : Fin 24) :
    singleWord j = if j = 23 then 1 else 0 := by
  fin_cases j <;> rfl

/-- The representative's finite support is exactly word `23`. -/
lemma support4_singleWord : support4 singleWord = {23} := by
  classical
  ext j
  simp only [mem_support4, singleWord_apply, Finset.mem_singleton]
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Two vectors with the same singleton support and the same value there are equal. -/
lemma eq_of_support4_eq_singleton {α β : P4c (ZMod 3)} {j : Fin 24}
    (hα : support4 α = {j}) (hβ : support4 β = {j})
    (h : α j = β j) : α = β := by
  funext k
  by_cases hk : k = j
  · subst k
    exact h
  · have ha0 : α k = 0 := by
      by_contra hne
      have hm := (mem_support4 α k).mpr hne
      rw [hα, Finset.mem_singleton] at hm
      exact hk hm
    have hb0 : β k = 0 := by
      by_contra hne
      have hm := (mem_support4 β k).mpr hne
      rw [hβ, Finset.mem_singleton] at hm
      exact hk hm
    rw [ha0, hb0]

/-- The permutation moving the support of word `23` to word `j`. -/
noncomputable def singleWordRelabel (j : Fin 24) : Equiv.Perm (Fin 4) :=
  Zpd.FZPDM2.w4perm j * (Zpd.FZPDM2.w4perm 23)⁻¹

/-- The defining permutation identity, with the inverse acting on word `j`. -/
lemma singleWordRelabel_inv_mul (j : Fin 24) :
    (singleWordRelabel j)⁻¹ * Zpd.FZPDM2.w4perm j =
      Zpd.FZPDM2.w4perm 23 := by
  unfold singleWordRelabel
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- The coefficient index reached by the explicit relabelling is `23` exactly at `j`. -/
lemma singleWordRelabel_index (j k : Fin 24) :
    w4idx (fun i => (singleWordRelabel j)⁻¹ (Zpd.M2Deg4.w4 k i)) = 23 ↔ k = j := by
  change w4idx (((singleWordRelabel j)⁻¹ * Zpd.FZPDM2.w4perm k :
    Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) = 23 ↔ k = j
  constructor
  · intro hidx
    have hperm : (singleWordRelabel j)⁻¹ * Zpd.FZPDM2.w4perm k =
        Zpd.FZPDM2.w4perm 23 := by
      calc
        (singleWordRelabel j)⁻¹ * Zpd.FZPDM2.w4perm k =
            Zpd.FZPDM2.w4perm (w4idx (((singleWordRelabel j)⁻¹ *
              Zpd.FZPDM2.w4perm k : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4)) :=
          (Zpd.FZPDM2.OrbitDeg4M9.w4perm_w4idx _).symm
        _ = Zpd.FZPDM2.w4perm 23 := by rw [hidx]
    have hp : Zpd.FZPDM2.w4perm k = Zpd.FZPDM2.w4perm j := by
      apply mul_left_cancel (a := (singleWordRelabel j)⁻¹)
      rw [hperm, singleWordRelabel_inv_mul]
    exact w4perm_bijective.1 hp
  · intro hkj
    subst k
    have hperm := singleWordRelabel_inv_mul j
    rw [hperm]
    exact w4idx_w4perm 23

/-- Evaluation of the relabelled representative is the indicator of word `j`. -/
lemma singleWordRelabel_apply (j k : Fin 24) :
    paperRelabel4 (singleWordRelabel j) singleWord k = if k = j then 1 else 0 := by
  change singleWord (w4idx (fun i =>
    (singleWordRelabel j)⁻¹ (Zpd.M2Deg4.w4 k i))) = if k = j then 1 else 0
  rw [singleWord_apply]
  by_cases hk : k = j
  · have hi := (singleWordRelabel_index j k).mpr hk
    rw [hi, if_pos (show (23 : Fin 24) = 23 from rfl), if_pos hk]
  · have hi : w4idx (fun i => (singleWordRelabel j)⁻¹
        (Zpd.M2Deg4.w4 k i)) ≠ 23 := by
      intro hidx
      exact hk ((singleWordRelabel_index j k).mp hidx)
    rw [if_neg hi, if_neg hk]

/-- Relabelling moves the singleton support to the prescribed word. -/
lemma support4_singleWordRelabel (j : Fin 24) :
    support4 (paperRelabel4 (singleWordRelabel j) singleWord) = {j} := by
  classical
  ext k
  rw [mem_support4, singleWordRelabel_apply, Finset.mem_singleton]
  by_cases hk : k = j
  · subst k
    rw [if_pos rfl]
    exact iff_of_true one_ne_zero rfl
  · rw [if_neg hk]
    exact iff_of_false (not_ne_iff.mpr rfl) hk

/-- Positivity of the checked representative implies positivity of every support-one vector. -/
theorem isFZPD4_of_supportSize4_eq_one_of_singleWord
    (hpos : IsFZPD4 singleWord) :
    ∀ α : P4c (ZMod 3), supportSize4 α = 1 → IsFZPD4 α := by
  intro α hs
  classical
  have hcard : (support4 α).card = 1 := by
    rw [← supportSize4_eq_card_support4]
    exact hs
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  let c : ZMod 3 := α j
  have hc : c ≠ 0 := by
    have hm : j ∈ support4 α := by
      rw [hj]
      exact Finset.mem_singleton_self j
    exact (mem_support4 α j).mp hm
  let β : P4c (ZMod 3) := c • paperRelabel4 (singleWordRelabel j) singleWord
  have hβsupp : support4 β = {j} := by
    dsimp [β]
    rw [support4_smul hc, support4_singleWordRelabel]
  have hβj : β j = α j := by
    dsimp [β, c]
    change α j * paperRelabel4 (singleWordRelabel j) singleWord j = α j
    rw [singleWordRelabel_apply, if_pos rfl, mul_one]
  have hαβ : α = β :=
    eq_of_support4_eq_singleton hj hβsupp hβj.symm
  rw [hαβ]
  exact (ExactCountCertificate.isFZPD4_smul_iff hc _).mpr
    ((ExactCountCertificate.isFZPD4_paperRelabel4_iff _ _).mpr hpos)

end Zpd.FzpdM2.SupportF3

#print axioms Zpd.FzpdM2.SupportF3.singleWordCoeff
#print axioms Zpd.FzpdM2.SupportF3.singleWord
#print axioms Zpd.FzpdM2.SupportF3.singleWord_apply
#print axioms Zpd.FzpdM2.SupportF3.support4_singleWord
#print axioms Zpd.FzpdM2.SupportF3.eq_of_support4_eq_singleton
#print axioms Zpd.FzpdM2.SupportF3.singleWordRelabel
#print axioms Zpd.FzpdM2.SupportF3.singleWordRelabel_inv_mul
#print axioms Zpd.FzpdM2.SupportF3.singleWordRelabel_index
#print axioms Zpd.FzpdM2.SupportF3.singleWordRelabel_apply
#print axioms Zpd.FzpdM2.SupportF3.support4_singleWordRelabel
#print axioms Zpd.FzpdM2.SupportF3.isFZPD4_of_supportSize4_eq_one_of_singleWord
