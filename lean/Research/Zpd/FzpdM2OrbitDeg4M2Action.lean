import Research.Zpd.FzpdM2Support
import Mathlib.Tactic.Group

/-!
# Group actions for degree-four orbit counting

This module defines the corrected `S_4 × C_2` action and its basic lemmas.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.OrbitDeg4

open Zpd Zpd.FzpdM2

abbrev C2 := Equiv.Perm (Fin 2)
abbrev G4Paper := Equiv.Perm (Fin 4) × C2

def revPow4 (ε : C2) : Equiv.Perm (Fin 4) :=
  if ε = 1 then 1 else Fin.revPerm

lemma C2_eq_one_or_swap (ε : C2) : ε = 1 ∨ ε = Equiv.swap 0 1 := by
  fin_cases ε
  · left; ext i; fin_cases i <;> rfl
  · right; ext i; fin_cases i <;> rfl

lemma revPow4_one : revPow4 (1 : C2) = 1 := by
  show (if (1 : C2) = 1 then (1 : Equiv.Perm (Fin 4)) else Fin.revPerm) = 1
  rw [if_pos rfl]

lemma revPow4_swap : revPow4 (Equiv.swap (0 : Fin 2) 1) = Fin.revPerm := by
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg (fun e : Equiv.Perm (Fin 2) => (e : Fin 2 → Fin 2)) h) 0
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
    exact absurd h0 (by decide)
  show (if (Equiv.swap (0 : Fin 2) 1) = 1 then (1 : Equiv.Perm (Fin 4)) else Fin.revPerm) = Fin.revPerm
  rw [if_neg hne]

lemma revPow4_mul (ε₁ ε₂ : C2) :
    revPow4 (ε₁ * ε₂) = revPow4 ε₁ * revPow4 ε₂ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · simp only [one_mul, revPow4_one]
  · simp only [one_mul, revPow4_one, revPow4_swap]
  · simp only [mul_one, revPow4_one, revPow4_swap]
  · have hsq : (Equiv.swap (0 : Fin 2) 1) * (Equiv.swap (0 : Fin 2) 1) = 1 := by
      ext i; fin_cases i <;> rfl
    have hrev : (Fin.revPerm : Equiv.Perm (Fin 4)) * Fin.revPerm = 1 := by
      ext i; fin_cases i <;> rfl
    rw [hsq, revPow4_one, revPow4_swap, hrev]

lemma revPow4_inv (ε : C2) : (revPow4 ε)⁻¹ = revPow4 ε := by
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · rw [revPow4_one]
    rfl
  · rw [revPow4_swap]
    ext i; fin_cases i <;> rfl

/-- Decoder for permutations of `Fin 4` into the `Fin 24` lexicographic index. -/
def permIdx4 (σ : Equiv.Perm (Fin 4)) : Fin 24 :=
  w4decode (σ : Fin 4 → Fin 4)

lemma w4perm_permIdx4 (σ : Equiv.Perm (Fin 4)) :
    Zpd.FZPDM2.w4perm (permIdx4 σ) = σ := by
  let j := w4Equiv.symm σ
  have hj : w4Equiv j = σ := w4Equiv.apply_symm_apply σ
  have hfun : Zpd.M2Deg4.w4 j = (σ : Fin 4 → Fin 4) := by
    have h1 : (w4Equiv j : Equiv.Perm (Fin 4)) = σ := hj
    have h2 := congrArg (fun e : Equiv.Perm (Fin 4) => (e : Fin 4 → Fin 4)) h1
    change (Zpd.M2Deg4.w4 j) = (σ : Fin 4 → Fin 4) at h2
    exact h2
  apply Equiv.ext
  intro i
  have h2 : Zpd.M2Deg4.w4 (permIdx4 σ) i = (σ : Equiv.Perm (Fin 4)) i := by
    unfold permIdx4
    rw [← hfun]
    exact congrFun (congrArg Zpd.M2Deg4.w4 (w4decode_w4 j)) i
  rw [Zpd.FZPDM2.w4perm_apply]
  exact h2

lemma permIdx4_w4perm (j : Fin 24) :
    permIdx4 (Zpd.FZPDM2.w4perm j) = j := by
  unfold permIdx4
  exact w4decode_w4 j

lemma w4idx_eq_w4decode {f : Fin 4 → Fin 4}
    (h : ∃ j : Fin 24, Zpd.M2Deg4.w4 j = f) :
    w4idx f = w4decode f := by
  obtain ⟨j, rfl⟩ := h
  rw [w4idx_w4, w4decode_w4]

lemma permIdx4_eq_w4idx (σ : Equiv.Perm (Fin 4)) :
    permIdx4 σ = w4idx (σ : Fin 4 → Fin 4) := by
  symm
  apply w4idx_eq_w4decode
  refine ⟨permIdx4 σ, ?_⟩
  have h := congrArg (fun e : Equiv.Perm (Fin 4) => (e : Fin 4 → Fin 4))
    (w4perm_permIdx4 σ)
  change (Zpd.M2Deg4.w4 (permIdx4 σ)) = (σ : Fin 4 → Fin 4) at h
  exact h

/-- The permutation of the 24 words induced by `g = (π, ε)`:
the word `w_j` maps to `π⁻¹ * w_j * rev^ε`. -/
noncomputable def g4IdxEquiv (g : G4Paper) : Equiv.Perm (Fin 24) where
  toFun k := permIdx4 (g.1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 g.2)
  invFun k := permIdx4 (g.1 * Zpd.FZPDM2.w4perm k * (revPow4 g.2)⁻¹)
  left_inv k := by
    change permIdx4 (g.1 * Zpd.FZPDM2.w4perm
      (permIdx4 (g.1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 g.2)) *
      (revPow4 g.2)⁻¹) = k
    rw [w4perm_permIdx4]
    have hg : g.1 * (g.1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 g.2) *
        (revPow4 g.2)⁻¹ = Zpd.FZPDM2.w4perm k := by group
    rw [hg, permIdx4_w4perm]
  right_inv k := by
    change permIdx4 (g.1⁻¹ * Zpd.FZPDM2.w4perm
      (permIdx4 (g.1 * Zpd.FZPDM2.w4perm k * (revPow4 g.2)⁻¹)) *
      revPow4 g.2) = k
    rw [w4perm_permIdx4]
    have hg : g.1⁻¹ * (g.1 * Zpd.FZPDM2.w4perm k * (revPow4 g.2)⁻¹) *
        revPow4 g.2 = Zpd.FZPDM2.w4perm k := by group
    rw [hg, permIdx4_w4perm]

lemma g4IdxEquiv_apply (g : G4Paper) (k : Fin 24) :
    g4IdxEquiv g k =
      permIdx4 (g.1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 g.2) := rfl

lemma w4perm_g4IdxEquiv (g : G4Paper) (k : Fin 24) :
    Zpd.FZPDM2.w4perm (g4IdxEquiv g k) =
      g.1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 g.2 := by
  rw [g4IdxEquiv_apply, w4perm_permIdx4]

lemma g4IdxEquiv_one : g4IdxEquiv (1 : G4Paper) = 1 := by
  apply Equiv.ext
  intro k
  rw [g4IdxEquiv_apply]
  change permIdx4 (1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 (1 : C2)) = k
  rw [inv_one, one_mul, revPow4_one, mul_one, permIdx4_w4perm]

lemma g4IdxEquiv_mul (g h : G4Paper) :
    g4IdxEquiv (g * h) = g4IdxEquiv h * g4IdxEquiv g := by
  apply Equiv.ext
  intro k
  apply Zpd.FzpdM2.w4Equiv.injective
  rw [Zpd.FzpdM2.w4Equiv_apply, Zpd.FzpdM2.w4Equiv_apply, Equiv.Perm.mul_apply,
    w4perm_g4IdxEquiv, w4perm_g4IdxEquiv, w4perm_g4IdxEquiv]
  change (g.1 * h.1)⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 (g.2 * h.2) =
    h.1⁻¹ * (g.1⁻¹ * Zpd.FZPDM2.w4perm k * revPow4 g.2) * revPow4 h.2
  rw [revPow4_mul, _root_.mul_inv_rev]
  group

variable {F : Type*} [Field F]

/-- The action of `G_4` on coefficient vectors by pullback along the word
permutation. -/
noncomputable def actG4 (g : G4Paper) (v : P4c F) : P4c F :=
  fun j => v (g4IdxEquiv g j)

noncomputable instance mulActionG4 : MulAction G4Paper (P4c F) where
  smul := actG4
  one_smul v := by
    ext j
    change v (g4IdxEquiv 1 j) = v j
    rw [g4IdxEquiv_one]
    rfl
  mul_smul g h v := by
    ext j
    change v (g4IdxEquiv (g * h) j) = v (g4IdxEquiv h (g4IdxEquiv g j))
    rw [g4IdxEquiv_mul]
    rfl

lemma actG4_smul (g : G4Paper) (c : F) (v : P4c F) :
    actG4 g (c • v) = c • actG4 g v := by
  ext j; rfl

lemma actG4_zero (g : G4Paper) : actG4 g (0 : P4c F) = 0 := by
  ext j; rfl

lemma paperRelabel4_eq_actG4 (π : Equiv.Perm (Fin 4)) (v : P4c F) :
    paperRelabel4 π v = actG4 (π, 1) v := by
  ext j
  change v (w4idx (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i))) =
    v (g4IdxEquiv (π, (1 : C2)) j)
  congr 1
  rw [g4IdxEquiv_apply]
  change w4idx (fun i => π⁻¹ (Zpd.M2Deg4.w4 j i)) =
    permIdx4 (π⁻¹ * Zpd.FZPDM2.w4perm j * revPow4 (1 : C2))
  rw [permIdx4_eq_w4idx, revPow4_one, mul_one]
  rfl

lemma rev4_eq_actG4 (v : P4c F) :
    rev4 v = actG4 (1, Equiv.swap (0 : Fin 2) 1) v := by
  ext j
  change v (w4idx (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i))) =
    v (g4IdxEquiv (1, Equiv.swap (0 : Fin 2) 1) j)
  congr 1
  rw [g4IdxEquiv_apply]
  change w4idx (fun i => Zpd.M2Deg4.w4 j (Fin.revPerm i)) =
    permIdx4 (1⁻¹ * Zpd.FZPDM2.w4perm j * revPow4 (Equiv.swap (0 : Fin 2) 1))
  rw [permIdx4_eq_w4idx, revPow4_swap, inv_one, one_mul]
  rfl

/-- The sign of a permutation of `Fin 4`, as an integer `±1`, computed by
the inversion-product formula of `Equiv.Perm.sign_eq_prod_prod_Iio`. -/
def sgn4u (σ : Equiv.Perm (Fin 4)) : ℤˣ :=
  ∏ j : Fin 4, ∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1)

lemma sgn4u_eq_sign (σ : Equiv.Perm (Fin 4)) : sgn4u σ = Equiv.Perm.sign σ := by
  unfold sgn4u
  exact (Equiv.Perm.sign_eq_prod_prod_Iio σ).symm

def sgn4 (π : Equiv.Perm (Fin 4)) : ℤ := (sgn4u π : ℤ)

lemma sgn4_eq_sign (σ : Equiv.Perm (Fin 4)) :
    sgn4 σ = (Equiv.Perm.sign σ : ℤ) := by
  unfold sgn4
  rw [sgn4u_eq_sign]

lemma sgn4_mul (σ τ : Equiv.Perm (Fin 4)) :
    sgn4 (σ * τ) = sgn4 σ * sgn4 τ := by
  unfold sgn4
  rw [sgn4u_eq_sign, sgn4u_eq_sign, sgn4u_eq_sign, Equiv.Perm.sign_mul]
  rw [Units.val_mul]

lemma sgn4_one : sgn4 (1 : Equiv.Perm (Fin 4)) = 1 := by
  rw [sgn4_eq_sign]
  simp only [Equiv.Perm.sign_one, Units.val_one]

lemma sgn4_revPerm : sgn4 (Fin.revPerm : Equiv.Perm (Fin 4)) = 1 := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 4)) =
      Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 := by
    ext i; fin_cases i <;> rfl
  rw [sgn4_eq_sign, hrev, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  rfl

lemma sgn4_eq_one_or_neg (σ : Equiv.Perm (Fin 4)) :
    sgn4 σ = 1 ∨ sgn4 σ = -1 := by
  rw [sgn4_eq_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

lemma sgn4_revPow4 (ε : C2) : sgn4 (revPow4 ε) = 1 := by
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · rw [revPow4_one]; exact sgn4_one
  · rw [revPow4_swap]; exact sgn4_revPerm

lemma sgn4_inv (σ : Equiv.Perm (Fin 4)) : sgn4 σ⁻¹ = sgn4 σ := by
  rw [sgn4_eq_sign, sgn4_eq_sign]
  rw [Equiv.Perm.sign_inv]

lemma sgn4_w4perm (j : Fin 24) :
    sgn4 (Zpd.FZPDM2.w4perm j) = Zpd.M2Deg4.s4Sign j := by
  unfold sgn4 sgn4u
  fin_cases j <;> exact of_decide_eq_true rfl

/-- Field-valued sign `±1`. -/
def sgnF (F : Type*) [Field F] (π : Equiv.Perm (Fin 4)) : F :=
  if sgn4 π = 1 then 1 else -1

lemma sgnF_mul (π ρ : Equiv.Perm (Fin 4)) :
    sgnF F (π * ρ) = sgnF F π * sgnF F ρ := by
  unfold sgnF
  rw [sgn4_mul]
  have hσ := sgn4_eq_one_or_neg π
  have hτ := sgn4_eq_one_or_neg ρ
  rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ <;>
    simp [hσ, hτ]

lemma sgnF_one : sgnF F (1 : Equiv.Perm (Fin 4)) = 1 := by
  unfold sgnF
  rw [sgn4_one]
  simp only [if_pos rfl]

lemma sgnF_revPow4 (ε : C2) : sgnF F (revPow4 ε) = 1 := by
  unfold sgnF
  rw [sgn4_revPow4]
  simp only [if_pos rfl]

lemma sgnF_inv (π : Equiv.Perm (Fin 4)) : sgnF F π⁻¹ = sgnF F π := by
  unfold sgnF
  rw [sgn4_inv]

lemma s4Sign_g4IdxEquiv (g : G4Paper) (j : Fin 24) :
    Zpd.M2Deg4.s4Sign (g4IdxEquiv g j) =
      sgn4 g.1 * Zpd.M2Deg4.s4Sign j := by
  rw [← sgn4_w4perm (g4IdxEquiv g j), w4perm_g4IdxEquiv]
  rw [sgn4_mul, sgn4_mul, sgn4_inv, sgn4_revPow4, mul_one, sgn4_w4perm]

lemma s4Coeff_actG4 (g : G4Paper) :
    actG4 g (s4Coeff F) = sgnF F g.1 • s4Coeff F := by
  ext j
  change (Zpd.M2Deg4.s4Sign (g4IdxEquiv g j) : F) =
    sgnF F g.1 * (Zpd.M2Deg4.s4Sign j : F)
  have h := congrArg (fun n : ℤ => (n : F)) (s4Sign_g4IdxEquiv g j)
  simp only [Int.cast_mul] at h
  rw [h]
  congr 1
  unfold sgnF
  rcases sgn4_eq_one_or_neg g.1 with hg | hg <;> simp [hg]

end Zpd.FzpdM2.OrbitDeg4
