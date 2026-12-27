import Research.Zpd.FzpdM2Support
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

/-!
# Degree-four projective orbit infrastructure

The corrected paper relation is affine on `P₄`: besides scaling and the word
symmetries it allows translation by `s₄`.  We use the normalized representative
`α - α₀ s₄`, whose zeroth coordinate vanishes.  The resulting 23-dimensional
space has a linear computable `S₄ × C₂` action and its nonzero vectors are the
projective points used in `prop:orbit-deg4`.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg4M9

noncomputable section

/-- The `C₂` factor, represented by permutations of `Fin 2`. -/
abbrev C2 := Equiv.Perm (Fin 2)

/-- The corrected degree-four symmetry group. -/
abbrev G4Paper := Equiv.Perm (Fin 4) × C2

/-- Identity or word reversal according to the `C₂` component. -/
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
    have h0 := congrFun (congrArg (fun e : Equiv.Perm (Fin 2) =>
      (e : Fin 2 → Fin 2)) h) 0
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
    exact absurd h0 (of_decide_eq_true rfl)
  show (if (Equiv.swap (0 : Fin 2) 1) = 1 then
    (1 : Equiv.Perm (Fin 4)) else Fin.revPerm) = Fin.revPerm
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
    have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 4)) := by
      ext i; fin_cases i <;> rfl
    rw [hsq, revPow4_one, revPow4_swap, hrev]

lemma revPow4_comm (ε₁ ε₂ : C2) :
    revPow4 ε₁ * revPow4 ε₂ = revPow4 ε₂ * revPow4 ε₁ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · rfl
  · rw [revPow4_one, one_mul, mul_one]
  · rw [revPow4_one, one_mul, mul_one]
  · rfl

/-- Left multiplication and right reversal on the word group. -/
def wordActionEquiv4 (π r : Equiv.Perm (Fin 4)) :
    Equiv.Perm (Equiv.Perm (Fin 4)) where
  toFun σ := π * σ * r
  invFun τ := π⁻¹ * τ * r⁻¹
  left_inv σ := by group
  right_inv τ := by group

/-- The lexicographic word enumeration as an equivalence. -/
noncomputable def paperPermEquiv4 : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Zpd.FzpdM2.w4Equiv

lemma paperPermEquiv4_apply (j : Fin 24) :
    paperPermEquiv4 j = Zpd.FZPDM2.w4perm j := rfl

lemma w4perm_w4idx (σ : Equiv.Perm (Fin 4)) :
    Zpd.FZPDM2.w4perm (w4idx (σ : Fin 4 → Fin 4)) = σ := by
  obtain ⟨j, hj⟩ := Zpd.FzpdM2.w4perm_bijective.surjective σ
  rw [← hj, Zpd.FzpdM2.w4idx_w4perm]

lemma paperPermEquiv4_symm_apply (σ : Equiv.Perm (Fin 4)) :
    paperPermEquiv4.symm σ = w4idx (σ : Fin 4 → Fin 4) := by
  apply paperPermEquiv4.injective
  rw [Equiv.apply_symm_apply, paperPermEquiv4_apply, w4perm_w4idx]

/-- Permutation of the 24 paper coordinates induced by a group element. -/
def g4IdxEquiv (g : G4Paper) : Equiv.Perm (Fin 24) :=
  (paperPermEquiv4.trans (wordActionEquiv4 g.1 (revPow4 g.2))).trans
    paperPermEquiv4.symm

lemma g4IdxEquiv_apply (g : G4Paper) (j : Fin 24) :
    g4IdxEquiv g j =
      paperPermEquiv4.symm (g.1 * paperPermEquiv4 j * revPow4 g.2) := rfl

lemma g4IdxEquiv_mul (g h : G4Paper) :
    g4IdxEquiv (g * h) = g4IdxEquiv g * g4IdxEquiv h := by
  apply Equiv.ext
  intro j
  rw [Equiv.Perm.mul_apply]
  rw [g4IdxEquiv_apply (g * h) j, g4IdxEquiv_apply g (g4IdxEquiv h j),
    g4IdxEquiv_apply h j]
  simp only [Prod.fst_mul, Prod.snd_mul, revPow4_mul]
  rw [Equiv.apply_symm_apply]
  apply congrArg (fun x => paperPermEquiv4.symm x)
  calc
    (g.1 * h.1) * paperPermEquiv4 j * (revPow4 g.2 * revPow4 h.2) =
        (g.1 * h.1 * paperPermEquiv4 j) * (revPow4 g.2 * revPow4 h.2) := by group
    _ = (g.1 * h.1 * paperPermEquiv4 j) * (revPow4 h.2 * revPow4 g.2) := by
      rw [revPow4_comm g.2 h.2]
    _ = g.1 * (h.1 * paperPermEquiv4 j * revPow4 h.2) * revPow4 g.2 := by group

variable {F : Type*} [Field F]

/-- Pullback action on coefficient vectors. -/
def actG4 (g : G4Paper) (v : P4c F) : P4c F :=
  fun i => v ((g4IdxEquiv g).symm i)

instance mulActionG4 : MulAction G4Paper (P4c F) where
  smul := actG4
  one_smul v := by
    ext i
    show v ((g4IdxEquiv 1).symm i) = v i
    have h1 : g4IdxEquiv (1 : G4Paper) = 1 := by
      ext j
      simp only [g4IdxEquiv_apply, Prod.fst_one, Prod.snd_one, one_mul,
        revPow4_one, mul_one, Equiv.Perm.one_apply, Equiv.symm_apply_apply]
    rw [h1]
    rfl
  mul_smul g h v := by
    ext i
    show v ((g4IdxEquiv (g * h))⁻¹ i) = v ((g4IdxEquiv h)⁻¹ ((g4IdxEquiv g)⁻¹ i))
    rw [g4IdxEquiv_mul, mul_inv_rev]
    rfl

lemma actG4_smul (g : G4Paper) (c : F) (v : P4c F) :
    actG4 g (c • v) = c • actG4 g v := by
  ext i
  rfl

lemma actG4_add (g : G4Paper) (v w : P4c F) :
    actG4 g (v + w) = actG4 g v + actG4 g w := by
  ext i
  rfl

lemma actG4_mul_apply (g h : G4Paper) (v : P4c F) :
    actG4 (g * h) v = actG4 g (actG4 h v) := by
  change (g * h) • v = g • (h • v)
  exact mul_smul g h v

lemma actG4_one_apply (v : P4c F) : actG4 (1 : G4Paper) v = v := by
  change (1 : G4Paper) • v = v
  exact one_smul G4Paper v

lemma g4IdxEquiv_relabel_symm_apply (π : Equiv.Perm (Fin 4)) (i : Fin 24) :
    (g4IdxEquiv (π, (1 : C2))).symm i =
      paperPermEquiv4.symm (π⁻¹ * paperPermEquiv4 i) := by
  rw [Equiv.symm_apply_eq, g4IdxEquiv_apply, Equiv.apply_symm_apply]
  simp only [Prod.snd_one, revPow4_one, mul_one, ← mul_assoc,
    mul_inv_cancel, one_mul, Equiv.symm_apply_apply]

lemma paperRelabel4_eq_actG4 (π : Equiv.Perm (Fin 4)) (v : P4c F) :
    paperRelabel4 π v = actG4 (π, 1) v := by
  ext i
  simp only [paperRelabel4, actG4, g4IdxEquiv_relabel_symm_apply,
    paperPermEquiv4_symm_apply, paperPermEquiv4_apply]
  rfl

lemma g4IdxEquiv_rev_symm_apply (i : Fin 24) :
    (g4IdxEquiv ((1 : Equiv.Perm (Fin 4)), Equiv.swap (0 : Fin 2) 1)).symm i =
      paperPermEquiv4.symm (paperPermEquiv4 i * Fin.revPerm) := by
  rw [Equiv.symm_apply_eq, g4IdxEquiv_apply, revPow4_swap]
  simp only [Prod.fst_one, one_mul]
  rw [Equiv.apply_symm_apply]
  have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 4)) := by
    ext t; fin_cases t <;> rfl
  rw [mul_assoc, hrev, mul_one, Equiv.symm_apply_apply]

lemma paperRev4_eq_actG4 (v : P4c F) :
    rev4 v = actG4 (1, Equiv.swap (0 : Fin 2) 1) v := by
  ext i
  simp only [rev4, actG4, g4IdxEquiv_rev_symm_apply,
    paperPermEquiv4_symm_apply, paperPermEquiv4_apply]
  rfl

/-! ### A computable version of the same action -/

/-- Inverse of a function on four elements by explicit search. -/
def inv4 (f : Fin 4 → Fin 4) (x : Fin 4) : Fin 4 :=
  if f 0 = x then 0 else if f 1 = x then 1 else if f 2 = x then 2 else 3

/-- The lexicographic permutations with computational inverse functions. -/
def w4permC (j : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := Zpd.M2Deg4.w4 j
  invFun := inv4 (Zpd.M2Deg4.w4 j)
  left_inv i := by fin_cases j <;> fin_cases i <;> rfl
  right_inv i := by fin_cases j <;> fin_cases i <;> rfl

lemma w4permC_w4perm (j : Fin 24) : w4permC j = Zpd.FZPDM2.w4perm j := by
  ext i
  rfl

/-- Explicit decoder for a permutation of `Fin 4`. -/
def permIndex4 (σ : Equiv.Perm (Fin 4)) : Fin 24 :=
  Zpd.FzpdM2.w4decode (σ : Fin 4 → Fin 4)

lemma permIndex4_w4permC (j : Fin 24) :
    permIndex4 (w4permC j) = j := by
  exact Zpd.FzpdM2.w4decode_w4 j

lemma w4permC_permIndex4 (σ : Equiv.Perm (Fin 4)) :
    w4permC (permIndex4 σ) = σ := by
  obtain ⟨j, hj⟩ := Zpd.FzpdM2.w4perm_bijective.surjective σ
  change w4perm j = σ at hj
  subst σ
  rw [← w4permC_w4perm j, permIndex4_w4permC]

lemma paperPermEquiv4_symm_eq_permIndex4 (σ : Equiv.Perm (Fin 4)) :
    paperPermEquiv4.symm σ = permIndex4 σ := by
  apply paperPermEquiv4.injective
  rw [Equiv.apply_symm_apply, paperPermEquiv4_apply, ← w4permC_w4perm,
    w4permC_permIndex4]

/-- Computable word permutation with explicit forward and inverse maps. -/
def g4IdxComp (g : G4Paper) : Equiv.Perm (Fin 24) where
  toFun j := permIndex4 (g.1 * w4permC j * revPow4 g.2)
  invFun j := permIndex4
    (g.1⁻¹ * w4permC j * (revPow4 g.2)⁻¹)
  left_inv j := by
    change permIndex4 (g.1⁻¹ * w4permC
      (permIndex4 (g.1 * w4permC j * revPow4 g.2)) *
      (revPow4 g.2)⁻¹) = j
    rw [w4permC_permIndex4]
    have hg : g.1⁻¹ * (g.1 * w4permC j * revPow4 g.2) *
        (revPow4 g.2)⁻¹ = w4permC j := by group
    rw [hg, permIndex4_w4permC]
  right_inv j := by
    change permIndex4 (g.1 * w4permC
      (permIndex4 (g.1⁻¹ * w4permC j * (revPow4 g.2)⁻¹)) *
      revPow4 g.2) = j
    rw [w4permC_permIndex4]
    have hg : g.1 * (g.1⁻¹ * w4permC j * (revPow4 g.2)⁻¹) *
        revPow4 g.2 = w4permC j := by group
    rw [hg, permIndex4_w4permC]

lemma g4IdxComp_symm_apply (g : G4Paper) (i : Fin 24) :
    (g4IdxComp g).symm i = permIndex4
      (g.1⁻¹ * w4permC i * (revPow4 g.2)⁻¹) := rfl

lemma g4IdxComp_eq (g : G4Paper) : g4IdxComp g = g4IdxEquiv g := by
  apply Equiv.ext
  intro j
  change permIndex4 (g.1 * w4permC j * revPow4 g.2) =
    paperPermEquiv4.symm (g.1 * paperPermEquiv4 j * revPow4 g.2)
  rw [paperPermEquiv4_symm_eq_permIndex4, paperPermEquiv4_apply,
    ← w4permC_w4perm]

/-- Computable pullback action. -/
def actG4Comp (g : G4Paper) (v : P4c F) : P4c F :=
  fun i => v (permIndex4
    (g.1⁻¹ * w4permC i * (revPow4 g.2)⁻¹))

lemma actG4Comp_eq (g : G4Paper) (v : P4c F) : actG4Comp g v = actG4 g v := by
  ext i
  change v (permIndex4 (g.1⁻¹ * w4permC i * (revPow4 g.2)⁻¹)) =
    v ((g4IdxEquiv g).symm i)
  rw [← g4IdxComp_eq g]
  rfl

lemma actG4Comp_smul (g : G4Paper) (c : F) (v : P4c F) :
    actG4Comp g (c • v) = c • actG4Comp g v := by
  rw [actG4Comp_eq, actG4Comp_eq, actG4_smul]

lemma actG4Comp_sub (g : G4Paper) (v w : P4c F) :
    actG4Comp g (v - w) = actG4Comp g v - actG4Comp g w := by
  ext i
  rfl

lemma actG4Comp_add (g : G4Paper) (v w : P4c F) :
    actG4Comp g (v + w) = actG4Comp g v + actG4Comp g w := by
  rw [actG4Comp_eq, actG4Comp_eq, actG4Comp_eq, actG4_add]

lemma actG4Comp_mul (g h : G4Paper) (v : P4c F) :
    actG4Comp (g * h) v = actG4Comp g (actG4Comp h v) := by
  rw [actG4Comp_eq, actG4Comp_eq, actG4Comp_eq, actG4_mul_apply]

lemma actG4Comp_one (v : P4c F) : actG4Comp (1 : G4Paper) v = v := by
  rw [actG4Comp_eq, actG4_one_apply]

/-! ### The standard polynomial spans an invariant line -/

/-- The sign of a permutation read from the lexicographic table. -/
def sgn4 (π : Equiv.Perm (Fin 4)) : ℤ := Zpd.M2Deg4.s4Sign (permIndex4 π)

lemma sgn4_w4perm (j : Fin 24) : sgn4 (w4permC j) =
    Zpd.M2Deg4.s4Sign j := by
  rw [sgn4, permIndex4_w4permC]

/-- The lexicographic table agrees with the usual permutation sign. -/
lemma sgn4_eq_sign (π : Equiv.Perm (Fin 4)) :
    sgn4 π = ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  fin_cases π <;> exact of_decide_eq_true rfl

lemma sgn4_mul (π ρ : Equiv.Perm (Fin 4)) :
    sgn4 (π * ρ) = sgn4 π * sgn4 ρ := by
  rw [sgn4_eq_sign, sgn4_eq_sign, sgn4_eq_sign, Equiv.Perm.sign_mul]
  rfl

lemma sgn4_inv (π : Equiv.Perm (Fin 4)) : sgn4 π⁻¹ = sgn4 π := by
  rw [sgn4_eq_sign, sgn4_eq_sign, Equiv.Perm.sign_inv]

lemma sgn4_revPow4 (ε : C2) : sgn4 (revPow4 ε) = 1 := by
  fin_cases ε <;> exact of_decide_eq_true rfl

/-- The word action multiplies the standard-polynomial sign by `sgn4 g.1`. -/
lemma s4Sign_act_int : ∀ (g : G4Paper) (i : Fin 24),
    Zpd.M2Deg4.s4Sign ((g4IdxComp g).symm i) =
      sgn4 g.1 * Zpd.M2Deg4.s4Sign i := by
  intro g i
  rw [g4IdxComp_symm_apply]
  change sgn4 (g.1⁻¹ * w4permC i * (revPow4 g.2)⁻¹) =
    sgn4 g.1 * Zpd.M2Deg4.s4Sign i
  rw [← sgn4_w4perm i, sgn4_mul, sgn4_mul, sgn4_inv, sgn4_inv, sgn4_revPow4]
  ring

lemma actG4Comp_s4 (F : Type*) [Field F] (g : G4Paper) :
    actG4Comp g (s4Coeff F) = (sgn4 g.1 : F) • s4Coeff F := by
  ext i
  have h := congrArg (fun z : ℤ => (z : F)) (s4Sign_act_int g i)
  change (Zpd.M2Deg4.s4Sign ((g4IdxComp g).symm i) : F) =
    ((sgn4 g.1 * Zpd.M2Deg4.s4Sign i : ℤ) : F) at h
  rw [Int.cast_mul] at h
  exact h

lemma sgn4_ne_zero (π : Equiv.Perm (Fin 4)) : sgn4 π ≠ 0 := by
  fin_cases π <;> exact of_decide_eq_true rfl

lemma s4Coeff_zero : s4Coeff F 0 = 1 := by
  norm_num [s4Coeff, Zpd.M2Deg4.s4, Zpd.M2Deg4.s4Sign]

/-! ### Normalized representatives modulo `F s₄` -/

/-- The unique representative with zeroth coordinate zero. -/
def norm4 (v : P4c F) : P4c F := v - v 0 • s4Coeff F

lemma norm4_zero_coord (v : P4c F) : norm4 v 0 = 0 := by
  simp only [norm4, Pi.sub_apply, Pi.smul_apply, s4Coeff_zero, smul_eq_mul,
    mul_one, sub_self]

lemma norm4_add_line (v : P4c F) (t : F) :
    norm4 (v + t • s4Coeff F) = norm4 v := by
  ext i
  simp only [norm4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, s4Coeff_zero,
    smul_eq_mul, mul_one, add_sub_cancel_right]
  ring

lemma norm4_idem (v : P4c F) : norm4 (norm4 v) = norm4 v := by
  have h := norm4_add_line v (-v 0)
  rw [neg_smul, ← sub_eq_add_neg] at h
  exact h

lemma norm4_smul (c : F) (v : P4c F) : norm4 (c • v) = c • norm4 v := by
  ext i
  change c * v i - (c * v 0) * s4Coeff F i = c * (v i - v 0 * s4Coeff F i)
  ring

lemma norm4_act (g : G4Paper) (v : P4c F) :
    norm4 (actG4Comp g (norm4 v)) = norm4 (actG4Comp g v) := by
  have hs : actG4Comp g (norm4 v) = actG4Comp g v +
      (-(sgn4 g.1 : F) * v 0) • s4Coeff F := by
    rw [norm4, actG4Comp_sub, actG4Comp_smul, actG4Comp_s4]
    module
  rw [hs, norm4_add_line]

/-- Evaluation at the zeroth coefficient. -/
def eval0LM : P4c F →ₗ[F] F where
  toFun v := v 0
  map_add' v w := rfl
  map_smul' c v := rfl

/-- Vectors with zero zeroth coordinate, a 23-dimensional model of
`P₄(F) / F s₄`. -/
def N4 (F : Type*) [Field F] : Submodule F (P4c F) := LinearMap.ker eval0LM

/-- Membership in `N₄` is decidable from the zeroth coordinate. -/
instance decidableN4Mem [DecidableEq F] (v : P4c F) : Decidable (v ∈ N4 F) :=
  decidable_of_iff (v 0 = 0) Iff.rfl

lemma norm4_of_mem (v : N4 F) : norm4 v.1 = v.1 := by
  ext i
  change v.1 i - v.1 0 * s4Coeff F i = v.1 i
  rw [show v.1 0 = 0 from v.property, zero_mul, sub_zero]

/-- Normalize a vector into `N₄`. -/
def toN4 (v : P4c F) : N4 F := ⟨norm4 v, norm4_zero_coord v⟩

/-- Induced action on normalized representatives. -/
def actN4 (g : G4Paper) (v : N4 F) : N4 F := toN4 (actG4Comp g v.1)

lemma actN4_smul (g : G4Paper) (c : F) (v : N4 F) :
    actN4 g (c • v) = c • actN4 g v := by
  apply Subtype.ext
  change norm4 (actG4Comp g (c • v.1)) = c • norm4 (actG4Comp g v.1)
  rw [actG4Comp_smul, norm4_smul]

lemma actN4_zero (g : G4Paper) : actN4 g (0 : N4 F) = 0 := by
  apply Subtype.ext
  change norm4 (actG4Comp g (0 : P4c F)) = 0
  have h0 : actG4Comp g (0 : P4c F) = 0 := rfl
  rw [h0]
  ext i
  simp only [norm4, Pi.zero_apply, zero_smul, sub_zero]

instance mulActionN4 : MulAction G4Paper (N4 F) where
  smul := actN4
  one_smul v := by
    apply Subtype.ext
    change norm4 (actG4Comp (1 : G4Paper) v.1) = v.1
    rw [actG4Comp_one, norm4_of_mem]
  mul_smul g h v := by
    apply Subtype.ext
    change norm4 (actG4Comp (g * h) v.1) =
      norm4 (actG4Comp g (norm4 (actG4Comp h v.1)))
    rw [norm4_act, actG4Comp_mul]

/-- Scaled action on normalized vectors. -/
def actFullN4 (h : Fˣ × G4Paper) (v : N4 F) : N4 F := (h.1 : F) • actN4 h.2 v

instance mulActionFullN4 : MulAction (Fˣ × G4Paper) (N4 F) where
  smul := actFullN4
  one_smul v := by
    change ((1 : Fˣ) : F) • actN4 (1 : G4Paper) v = v
    rw [Units.val_one, one_smul]
    exact one_smul G4Paper v
  mul_smul h k v := by
    show ((h.1 * k.1 : Fˣ) : F) • actN4 (h.2 * k.2) v =
      (h.1 : F) • actN4 h.2 ((k.1 : F) • actN4 k.2 v)
    rw [Units.val_mul, actN4_smul, ← mul_smul]
    congr 1
    change (h.2 * k.2) • v = h.2 • (k.2 • v)
    exact mul_smul h.2 k.2 v

lemma actFullN4_zero (h : Fˣ × G4Paper) : h • (0 : N4 F) = 0 := by
  change (h.1 : F) • actN4 h.2 (0 : N4 F) = 0
  rw [actN4_zero, smul_zero]

/-- Nonzero projective vectors in the normalized model. -/
abbrev X4 (F : Type*) [Field F] := {v : N4 F // v ≠ 0}

instance mulActionX4 : MulAction (Fˣ × G4Paper) (X4 F) where
  smul h v := ⟨h • v.1, by
    intro hv
    apply v.2
    have h' := congrArg (fun z : N4 F => h⁻¹ • z) hv
    rw [actFullN4_zero] at h'
    simpa only [← mul_smul, inv_mul_cancel, one_smul] using h'⟩
  one_smul v := Subtype.ext (one_smul (Fˣ × G4Paper) v.1)
  mul_smul h k v := Subtype.ext (mul_smul h k v.1)

/-- Fixed nonzero normalized vectors in the computable model. -/
def FixedComp (F : Type*) [Field F] (h : Fˣ × G4Paper) :=
  {x : X4 F // (h.1 : F) • actN4 h.2 x.1 = x.1}

instance fintypeN4Compute (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype (N4 F) := Subtype.fintype _

instance fintypeX4Compute (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype (X4 F) := Subtype.fintype _

instance fintypeFixedComp (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fˣ × G4Paper) : Fintype (FixedComp F h) := Subtype.fintype _

/-- Number of nonzero fixed vectors. -/
def fixedCardComp (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fˣ × G4Paper) : ℕ := Fintype.card (FixedComp F h)

end

end Zpd.FZPDM2.OrbitDeg4M9
