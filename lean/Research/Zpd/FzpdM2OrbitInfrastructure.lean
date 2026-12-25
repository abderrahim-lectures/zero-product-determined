import Research.Zpd.FzpdM2StatementsFixes
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

/-!
# Degree-three projective orbit counts via Burnside's lemma

This file proves the corrected `prop:orbit-deg3` statement
`Zpd.FzpdM2.Statement_orbit_deg3_fixed`.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

/-! ## Paper lexicographic indexing and the `G_3` action -/

/-- The equivalence between internal and paper lexicographic index sets. -/
def lexEquiv3 : Fin 6 ≃ Fin 6 where
  toFun := lexPos3
  invFun := lexInv3
  left_inv := lexInv3_lexPos3
  right_inv := lexPos3_lexInv3

/-- Paper index `k` corresponds to `permOf (lexInv3 k)`. -/
def paperPermEquiv3 : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  lexEquiv3.symm.trans Zpd.w

lemma paperPermEquiv3_apply (k : Fin 6) :
    paperPermEquiv3 k = paperPerm3 k := rfl

lemma paperPermEquiv3_symm_apply (σ : Equiv.Perm (Fin 3)) :
    paperPermEquiv3.symm σ = lexPos3 (Zpd.w.symm σ) := rfl

/-- The `C_2` factor, represented by permutations of `Fin 2`. -/
abbrev C2 := Equiv.Perm (Fin 2)

/-- The group `G_3 = S_3 × C_2` acting on the six words. -/
abbrev G3Paper := Equiv.Perm (Fin 3) × C2

/-- `rev^ε` as a permutation of the variable positions: identity or reversal. -/
def revPow3 (ε : C2) : Equiv.Perm (Fin 3) :=
  if ε = 1 then 1 else Fin.revPerm

lemma C2_eq_one_or_swap (ε : C2) : ε = 1 ∨ ε = Equiv.swap 0 1 := by
  fin_cases ε
  · left; ext i; fin_cases i <;> rfl
  · right; ext i; fin_cases i <;> rfl

lemma revPow3_one : revPow3 (1 : C2) = 1 := by
  show (if (1 : C2) = 1 then (1 : Equiv.Perm (Fin 3)) else Fin.revPerm) = 1
  rw [if_pos rfl]

lemma revPow3_swap : revPow3 (Equiv.swap (0 : Fin 2) 1) = Fin.revPerm := by
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg (fun e : Equiv.Perm (Fin 2) => (e : Fin 2 → Fin 2)) h) 0
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h0
    exact absurd h0 (by decide)
  show (if (Equiv.swap (0 : Fin 2) 1) = 1 then (1 : Equiv.Perm (Fin 3)) else Fin.revPerm) = Fin.revPerm
  rw [if_neg hne]

lemma revPow3_mul (ε₁ ε₂ : C2) :
    revPow3 (ε₁ * ε₂) = revPow3 ε₁ * revPow3 ε₂ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · simp only [one_mul, revPow3_one]
  · simp only [one_mul, revPow3_one, revPow3_swap]
  · simp only [mul_one, revPow3_one, revPow3_swap]
  · have hsq : (Equiv.swap (0 : Fin 2) 1) * (Equiv.swap (0 : Fin 2) 1) = 1 := by
      ext i; fin_cases i <;> rfl
    have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 3)) := by
      ext i; fin_cases i <;> rfl
    rw [hsq, revPow3_one, revPow3_swap, hrev]

lemma revPow3_comm (ε₁ ε₂ : C2) :
    revPow3 ε₁ * revPow3 ε₂ = revPow3 ε₂ * revPow3 ε₁ := by
  rcases C2_eq_one_or_swap ε₁ with rfl | rfl <;>
  rcases C2_eq_one_or_swap ε₂ with rfl | rfl
  · rfl
  · rw [revPow3_one, one_mul, mul_one]
  · rw [revPow3_one, one_mul, mul_one]
  · rfl

/-- Action of `(π, r)` on words: `σ ↦ π ∘ σ ∘ r`. -/
def wordActionEquiv3 (π r : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Equiv.Perm (Fin 3)) where
  toFun σ := π * σ * r
  invFun τ := π⁻¹ * τ * r⁻¹
  left_inv σ := by group
  right_inv τ := by group

/-- Induced permutation of the six paper indices. -/
def g3IdxEquiv (g : G3Paper) : Equiv.Perm (Fin 6) :=
  (paperPermEquiv3.trans (wordActionEquiv3 g.1 (revPow3 g.2))).trans
    paperPermEquiv3.symm

lemma g3IdxEquiv_apply (g : G3Paper) (k : Fin 6) :
    g3IdxEquiv g k =
      paperPermEquiv3.symm (g.1 * paperPermEquiv3 k * revPow3 g.2) := rfl

lemma g3IdxEquiv_mul (g h : G3Paper) :
    g3IdxEquiv (g * h) = g3IdxEquiv g * g3IdxEquiv h := by
  apply Equiv.ext
  intro k
  rw [Equiv.Perm.mul_apply]
  rw [g3IdxEquiv_apply (g * h) k, g3IdxEquiv_apply g (g3IdxEquiv h k),
    g3IdxEquiv_apply h k]
  simp only [Prod.fst_mul, Prod.snd_mul, revPow3_mul]
  rw [Equiv.apply_symm_apply]
  apply congrArg (fun x => paperPermEquiv3.symm x)
  calc
    (g.1 * h.1) * paperPermEquiv3 k * (revPow3 g.2 * revPow3 h.2)
        = (g.1 * h.1 * paperPermEquiv3 k) * (revPow3 g.2 * revPow3 h.2) := by group
    _ = (g.1 * h.1 * paperPermEquiv3 k) * (revPow3 h.2 * revPow3 g.2) := by
          rw [revPow3_comm g.2 h.2]
    _ = g.1 * (h.1 * paperPermEquiv3 k * revPow3 h.2) * revPow3 g.2 := by group

variable {F : Type*} [Field F]

/-- The action of `G_3` on coefficient vectors by pullback. -/
def actG3 (g : G3Paper) (v : P3c F) : P3c F :=
  fun i => v ((g3IdxEquiv g).symm i)

instance mulActionG3 : MulAction G3Paper (P3c F) where
  smul := actG3
  one_smul v := by
    ext i
    show v ((g3IdxEquiv 1).symm i) = v i
    have h1 : g3IdxEquiv (1 : G3Paper) = 1 := by
      ext k
      simp only [g3IdxEquiv_apply, Prod.fst_one, Prod.snd_one, one_mul, revPow3_one,
        mul_one, Equiv.Perm.one_apply, Equiv.symm_apply_apply]
    rw [h1]
    rfl
  mul_smul g h v := by
    ext i
    show v ((g3IdxEquiv (g * h))⁻¹ i) = v ((g3IdxEquiv h)⁻¹ ((g3IdxEquiv g)⁻¹ i))
    rw [g3IdxEquiv_mul, mul_inv_rev]
    rfl

lemma actG3_smul (g : G3Paper) (c : F) (v : P3c F) :
    actG3 g (c • v) = c • actG3 g v := by
  ext i
  rfl

lemma actG3_zero (g : G3Paper) : actG3 g (0 : P3c F) = 0 := by
  ext i
  rfl

lemma actG3_injective (g : G3Paper) : Function.Injective (actG3 (F := F) g) := by
  intro v w h
  have h' : (g : G3Paper) • v = (g : G3Paper) • w := h
  have h2 := congrArg (fun z : P3c F => (g⁻¹ : G3Paper) • z) h'
  simp only [← mul_smul, inv_mul_cancel, one_smul] at h2
  exact h2

lemma actG3_eq_zero_iff (g : G3Paper) (v : P3c F) :
    actG3 g v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply actG3_injective g
    rw [h, actG3_zero]
  · intro h
    rw [h, actG3_zero]

/-! ## Relating `paperRelabel3` and `paperRev3` to `actG3` -/

lemma g3IdxEquiv_relabel_apply (π : Equiv.Perm (Fin 3)) (k : Fin 6) :
    g3IdxEquiv (π, (1 : C2)) k =
      paperPermEquiv3.symm (π * paperPermEquiv3 k) := by
  rw [g3IdxEquiv_apply]
  simp only [Prod.snd_one, revPow3_one, mul_one]

lemma g3IdxEquiv_relabel_symm_apply (π : Equiv.Perm (Fin 3)) (i : Fin 6) :
    (g3IdxEquiv (π, (1 : C2))).symm i =
      paperPermEquiv3.symm (π⁻¹ * paperPermEquiv3 i) := by
  rw [Equiv.symm_apply_eq]
  rw [g3IdxEquiv_relabel_apply, Equiv.apply_symm_apply, ← mul_assoc,
    mul_inv_cancel, one_mul, Equiv.symm_apply_apply]

lemma paperRelabel3_eq_actG3 (π : Equiv.Perm (Fin 3)) (v : P3c F) :
    paperRelabel3 π v = actG3 (π, 1) v := by
  ext i
  simp only [paperRelabel3, actG3, g3IdxEquiv_relabel_symm_apply]
  rw [paperPermEquiv3_symm_apply]
  rfl

lemma g3IdxEquiv_rev_apply (k : Fin 6) :
    g3IdxEquiv ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) k =
      paperPermEquiv3.symm (paperPermEquiv3 k * Fin.revPerm) := by
  rw [g3IdxEquiv_apply, revPow3_swap]
  simp only [Prod.fst_one, one_mul]

lemma g3IdxEquiv_rev_symm_apply (i : Fin 6) :
    (g3IdxEquiv ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1)).symm i =
      paperPermEquiv3.symm (paperPermEquiv3 i * Fin.revPerm) := by
  rw [Equiv.symm_apply_eq]
  rw [g3IdxEquiv_rev_apply]
  have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin 3)) := by
    ext t; fin_cases t <;> rfl
  rw [Equiv.apply_symm_apply, mul_assoc, hrev, mul_one, Equiv.symm_apply_apply]

lemma paperRev3_eq_actG3 (v : P3c F) :
    paperRev3 v = actG3 (1, Equiv.swap (0 : Fin 2) 1) v := by
  ext i
  simp only [paperRev3, actG3, g3IdxEquiv_rev_symm_apply]
  rw [paperPermEquiv3_symm_apply]
  rfl

/-! ## The full group action on nonzero coefficient vectors -/

/-- The action of `Fˣ × G_3` on coefficient vectors: scale and permute. -/
def actFull (h : Fˣ × G3Paper) (v : P3c F) : P3c F :=
  (h.1 : F) • actG3 h.2 v

instance mulActionFull : MulAction (Fˣ × G3Paper) (P3c F) where
  smul := actFull
  one_smul v := by
    show ((1 : Fˣ) : F) • actG3 (1 : G3Paper) v = v
    have h1 : actG3 (1 : G3Paper) v = v := by
      change (1 : G3Paper) • v = v
      exact one_smul G3Paper v
    rw [h1, Units.val_one, one_smul F]
  mul_smul h k v := by
    show ((h.1 * k.1 : Fˣ) : F) • actG3 (h.2 * k.2) v =
      (h.1 : F) • actG3 h.2 ((k.1 : F) • actG3 k.2 v)
    rw [Units.val_mul, actG3_smul,
      ← mul_smul (h.1 : F) (k.1 : F) (actG3 h.2 (actG3 k.2 v))]
    congr 1
    change (h.2 * k.2) • v = h.2 • (k.2 • v)
    exact mul_smul h.2 k.2 v

lemma actG3_mul_apply (g h : G3Paper) (v : P3c F) :
    actG3 (g * h) v = actG3 g (actG3 h v) := by
  change (g * h) • v = g • (h • v)
  exact mul_smul g h v

lemma actG3_one_apply (v : P3c F) :
    actG3 (1 : G3Paper) v = v := by
  change (1 : G3Paper) • v = v
  exact one_smul G3Paper v

/-- The type of nonzero coefficient vectors. -/
abbrev X (F : Type*) [Field F] := {v : P3c F // v ≠ 0}

instance mulActionX : MulAction (Fˣ × G3Paper) (X F) where
  smul h v := ⟨actFull h v.1, by
    intro hv
    have h2 := congrArg (fun z : P3c F => ((h.1 : F)⁻¹) • z) hv
    simp only [actFull, smul_smul, inv_mul_cancel₀ (Units.ne_zero h.1),
      one_smul, smul_zero] at h2
    exact v.2 ((actG3_eq_zero_iff (F := F) h.2 v.1).mp h2)⟩
  one_smul v := Subtype.ext (one_smul (Fˣ × G3Paper) v.1)
  mul_smul h k v := Subtype.ext (mul_smul h k v.1)

/-! ## Comparing the generated equivalence with the group orbits -/

lemma eqvGen_scale (c : F) (hc : c ≠ 0) (v : P3c F) :
    Relation.EqvGen (g3StepPaper F) (c • v) v :=
  Relation.EqvGen.symm v (c • v) (Relation.EqvGen.rel v (c • v) (Or.inl ⟨c, hc, rfl⟩))

lemma eqvGen_paperRelabel (π : Equiv.Perm (Fin 3)) (v : P3c F) :
    Relation.EqvGen (g3StepPaper F) (paperRelabel3 π v) v :=
  Relation.EqvGen.symm v (paperRelabel3 π v)
    (Relation.EqvGen.rel v (paperRelabel3 π v) (Or.inr (Or.inl ⟨π, rfl⟩)))

lemma eqvGen_paperRev (v : P3c F) :
    Relation.EqvGen (g3StepPaper F) (paperRev3 v) v :=
  Relation.EqvGen.symm v (paperRev3 v)
    (Relation.EqvGen.rel v (paperRev3 v) (Or.inr (Or.inr rfl)))

lemma eqvGen_actG3 (g : G3Paper) (v : P3c F) :
    Relation.EqvGen (g3StepPaper F) (actG3 g v) v := by
  rcases g with ⟨π, ε⟩
  have hdecomp : actG3 (π, ε) v =
      actG3 (π, (1 : C2)) (actG3 ((1 : Equiv.Perm (Fin 3)), ε) v) := by
    rw [← actG3_mul_apply]
    congr 1
  rw [hdecomp, ← paperRelabel3_eq_actG3]
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · have h1 : actG3 ((1 : Equiv.Perm (Fin 3)), (1 : C2)) v = v := by
      change actG3 (1 : G3Paper) v = v
      exact actG3_one_apply v
    rw [h1]
    exact eqvGen_paperRelabel π v
  · rw [← paperRev3_eq_actG3 v]
    exact Relation.EqvGen.trans _ _ _
      (eqvGen_paperRelabel π (paperRev3 v)) (eqvGen_paperRev v)

lemma eqvGen_actFull (h : Fˣ × G3Paper) (v : P3c F) :
    Relation.EqvGen (g3StepPaper F) (actFull h v) v := by
  rcases h with ⟨u, g⟩
  show Relation.EqvGen (g3StepPaper F) ((u : F) • actG3 g v) v
  exact Relation.EqvGen.trans _ _ _
    (eqvGen_scale (u : F) (Units.ne_zero u) (actG3 g v)) (eqvGen_actG3 g v)

/-- A single paper step between nonzero vectors gives an orbit relation. -/
lemma step_orbit {a b : P3c F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : g3StepPaper F a b) :
    (⟨a, ha⟩ : X F) ∈ MulAction.orbit (Fˣ × G3Paper) ⟨b, hb⟩ := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
  · refine ⟨(Units.mk0 c⁻¹ (inv_ne_zero hc), (1 : G3Paper)), ?_⟩
    apply Subtype.ext
    show ((Units.mk0 c⁻¹ (inv_ne_zero hc) : Fˣ) : F) • actG3 (1 : G3Paper) (c • a) = a
    rw [Units.val_mk0, actG3_one_apply, smul_smul, inv_mul_cancel₀ hc, one_smul F]
  · refine ⟨((1 : Fˣ), ((π⁻¹, (1 : C2)) : G3Paper)), ?_⟩
    apply Subtype.ext
    show ((1 : Fˣ) : F) • actG3 (π⁻¹, (1 : C2)) (paperRelabel3 π a) = a
    rw [paperRelabel3_eq_actG3, ← actG3_mul_apply]
    have hprod : (π⁻¹, (1 : C2)) * (π, (1 : C2)) = (1 : G3Paper) := by
      apply Prod.ext
      · ext i; simp
      · rfl
    rw [hprod, actG3_one_apply, Units.val_one, one_smul]
  · refine ⟨((1 : Fˣ), ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1)), ?_⟩
    apply Subtype.ext
    show ((1 : Fˣ) : F) • actG3 ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1)
      (paperRev3 a) = a
    rw [paperRev3_eq_actG3, ← actG3_mul_apply]
    have hsq : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) *
        ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) = (1 : G3Paper) := by
      apply Prod.ext
      · rfl
      · ext i; fin_cases i <;> rfl
    rw [hsq, actG3_one_apply, Units.val_one, one_smul F]

/-- Every paper step preserves nonzeroness. -/
lemma step_ne {a b : P3c F} (h : g3StepPaper F a b) (ha : a ≠ 0) : b ≠ 0 := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
  · intro h0
    apply ha
    have hx : c • a = 0 := h0
    rcases (smul_eq_zero.mp hx) with hc0 | ha0
    · exact absurd hc0 hc
    · exact ha0
  · intro h0
    apply ha
    have h' := congrArg (fun z => actG3 (π⁻¹, (1 : C2)) z) h0
    rw [paperRelabel3_eq_actG3, ← actG3_mul_apply] at h'
    have hprod : (π⁻¹, (1 : C2)) * (π, (1 : C2)) = (1 : G3Paper) := by
      apply Prod.ext
      · ext i; simp
      · rfl
    rw [hprod, actG3_one_apply, actG3_zero] at h'
    exact h'
  · intro h0
    apply ha
    have h' := congrArg (fun z => actG3 ((1 : Equiv.Perm (Fin 3)),
      Equiv.swap (0 : Fin 2) 1) z) h0
    rw [paperRev3_eq_actG3, ← actG3_mul_apply] at h'
    have hsq : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) *
        ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) = (1 : G3Paper) := by
      apply Prod.ext
      · rfl
      · ext i; fin_cases i <;> rfl
    rw [hsq, actG3_one_apply, actG3_zero] at h'
    exact h'

lemma step_symm {a b : P3c F} (h : g3StepPaper F a b) :
    g3StepPaper F b a := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl
  · exact Or.inl ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul F]⟩
  · right; left
    refine ⟨π⁻¹, ?_⟩
    rw [paperRelabel3_eq_actG3, paperRelabel3_eq_actG3, ← actG3_mul_apply]
    have hprod : (π⁻¹, (1 : C2)) * (π, (1 : C2)) = (1 : G3Paper) := by
      apply Prod.ext
      · ext i; simp
      · rfl
    rw [hprod, actG3_one_apply]
  · right; right
    rw [paperRev3_eq_actG3, paperRev3_eq_actG3, ← actG3_mul_apply]
    have hsq : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) *
        ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) = (1 : G3Paper) := by
      apply Prod.ext
      · rfl
      · ext i; fin_cases i <;> rfl
    rw [hsq, actG3_one_apply]

lemma step_ne_iff {a b : P3c F} (h : g3StepPaper F a b) :
    a = 0 ↔ b = 0 := by
  constructor
  · intro ha
    by_contra hb
    exact step_ne (step_symm h) hb ha
  · intro hb
    by_contra ha
    exact step_ne h ha hb

lemma eqvGen_zero_iff {a b : P3c F}
    (h : Relation.EqvGen (g3StepPaper F) a b) : a = 0 ↔ b = 0 := by
  induction h with
  | rel x y hxy => exact step_ne_iff hxy
  | refl x => exact Iff.rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ih1 ih2 => exact ih1.trans ih2

lemma eqvGen_step_ne {a b : P3c F}
    (h : Relation.EqvGen (g3StepPaper F) a b) (ha : a ≠ 0) : b ≠ 0 :=
  fun hb => ha ((eqvGen_zero_iff h).mpr hb)

/-- EqvGen of paper steps implies an orbit relation. -/
lemma eqvGen_imp_orbit {a b : P3c F}
    (h : Relation.EqvGen (g3StepPaper F) a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (⟨a, ha⟩ : X F) ∈ MulAction.orbit (Fˣ × G3Paper) ⟨b, hb⟩ := by
  induction h with
  | rel x y hxy => exact step_orbit ha hb hxy
  | refl x => exact MulAction.mem_orbit_self _
  | symm x y hxy ih =>
      exact MulAction.mem_orbit_symm.mpr (ih hb ha)
  | trans x y z hxy hyz ih1 ih2 =>
      have hy : y ≠ 0 := eqvGen_step_ne hxy ha
      exact MulAction.mem_orbit_trans (ih1 ha hy) (ih2 hy hb)

/-- An orbit relation implies EqvGen of paper steps. -/
lemma orbit_imp_eqvGen (a b : X F)
    (h : a ∈ MulAction.orbit (Fˣ × G3Paper) b) :
    Relation.EqvGen (g3StepPaper F) a.1 b.1 := by
  rcases MulAction.mem_orbit_iff.mp h with ⟨g, rfl⟩
  exact eqvGen_actFull g b.1

/-- The two equivalence relations on nonzero vectors agree. -/
lemma eqvGen_iff_orbit (a b : X F) :
    Relation.EqvGen (g3StepPaper F) a.1 b.1 ↔
      a ∈ MulAction.orbit (Fˣ × G3Paper) b :=
  ⟨fun h => eqvGen_imp_orbit h a.2 b.2, orbit_imp_eqvGen a b⟩


end

end Zpd.FZPDM2.OrbitDeg3

namespace Zpd.FZPDM2.OrbitDeg3

variable {F : Type*} [Field F]

/-! ## A kernel-computable model of the same word action -/

/-- Explicit inverse of `Zpd.permOf`, using decidable equality of permutations. -/
def permIndex3 (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  if σ = Zpd.pv1 then 0 else
  if σ = Zpd.pv2 then 1 else
  if σ = Zpd.pv3 then 2 else
  if σ = Zpd.pv4 then 3 else
  if σ = Zpd.pv5 then 4 else 5

/-- The explicit inverse recovers each of the six enumeration indices. -/
lemma permIndex3_permOf (i : Fin 6) : permIndex3 (Zpd.permOf i) = i := by
  fin_cases i <;> rfl

/-- Every permutation of `Fin 3` is recovered from its explicit index. -/
lemma permOf_permIndex3 (σ : Equiv.Perm (Fin 3)) :
    Zpd.permOf (permIndex3 σ) = σ := by
  fin_cases σ <;> exact of_decide_eq_true rfl

/-- The project equivalence and `permOf` have the same forward map. -/
lemma w_apply_eq_permOf (i : Fin 6) : Zpd.w i = Zpd.permOf i := rfl

/-- The opaque project inverse agrees with the explicit computable inverse. -/
lemma w_symm_eq_permIndex3 (σ : Equiv.Perm (Fin 3)) :
    Zpd.w.symm σ = permIndex3 σ := by
  apply Zpd.w.injective
  rw [Zpd.w.apply_symm_apply, w_apply_eq_permOf]
  exact (permOf_permIndex3 σ).symm

/-- Computable word permutation, with both directions written explicitly. -/
def g3IdxComp (g : G3Paper) : Equiv.Perm (Fin 6) where
  toFun k := lexPos3 (permIndex3
    (g.1 * Zpd.permOf (lexInv3 k) * revPow3 g.2))
  invFun k := lexPos3 (permIndex3
    (g.1⁻¹ * Zpd.permOf (lexInv3 k) * (revPow3 g.2)⁻¹))
  left_inv k := by
    change lexPos3 (permIndex3 (g.1⁻¹ *
      Zpd.permOf (lexInv3 (lexPos3 (permIndex3
        (g.1 * Zpd.permOf (lexInv3 k) * revPow3 g.2)))) *
      (revPow3 g.2)⁻¹)) = k
    rw [lexInv3_lexPos3, permOf_permIndex3]
    have hg : g.1⁻¹ * (g.1 * Zpd.permOf (lexInv3 k) * revPow3 g.2) *
        (revPow3 g.2)⁻¹ = Zpd.permOf (lexInv3 k) := by group
    rw [hg, permIndex3_permOf]
    exact lexPos3_lexInv3 k
  right_inv k := by
    change lexPos3 (permIndex3 (g.1 *
      Zpd.permOf (lexInv3 (lexPos3 (permIndex3
        (g.1⁻¹ * Zpd.permOf (lexInv3 k) * (revPow3 g.2)⁻¹)))) *
      revPow3 g.2)) = k
    rw [lexInv3_lexPos3, permOf_permIndex3]
    have hg : g.1 * (g.1⁻¹ * Zpd.permOf (lexInv3 k) * (revPow3 g.2)⁻¹) *
        revPow3 g.2 = Zpd.permOf (lexInv3 k) := by group
    rw [hg, permIndex3_permOf]
    exact lexPos3_lexInv3 k

/-- The computable and project word permutations are equal. -/
lemma g3IdxComp_eq (g : G3Paper) : g3IdxComp g = g3IdxEquiv g := by
  apply Equiv.ext
  intro k
  change lexPos3 (permIndex3
    (g.1 * Zpd.permOf (lexInv3 k) * revPow3 g.2)) =
      paperPermEquiv3.symm (g.1 * paperPermEquiv3 k * revPow3 g.2)
  simp only [paperPermEquiv3_symm_apply, paperPermEquiv3_apply, paperPerm3,
    w_symm_eq_permIndex3, w_apply_eq_permOf]

/-- Pullback action using the explicit inverse word permutation. -/
def actG3Comp (g : G3Paper) (v : P3c F) : P3c F :=
  fun i => v (lexPos3 (permIndex3
    (g.1⁻¹ * Zpd.permOf (lexInv3 i) * (revPow3 g.2)⁻¹)))

/-- The computable pullback is the action used in the orbit equivalence. -/
lemma actG3Comp_eq (g : G3Paper) (v : P3c F) : actG3Comp g v = actG3 g v := by
  ext i
  change v (lexPos3 (permIndex3
    (g.1⁻¹ * Zpd.permOf (lexInv3 i) * (revPow3 g.2)⁻¹))) =
      v ((g3IdxEquiv g).symm i)
  rw [← g3IdxComp_eq g]
  rfl

/-- Scaled computable action on coefficient vectors. -/
def actFullComp (h : Fˣ × G3Paper) (v : P3c F) : P3c F :=
  (h.1 : F) • actG3Comp h.2 v

/-- Nonzero vectors fixed by the computable scaled action. -/
def FixedComp (F : Type*) [Field F] (h : Fˣ × G3Paper) :=
  {x : X F // actFullComp h x.1 = x.1}

instance fintypeXCompute (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype (X F) := Subtype.fintype _

instance fintypeFixedComp (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fˣ × G3Paper) : Fintype (FixedComp F h) := Subtype.fintype _

/-- Number of nonzero fixed vectors in the computable model. -/
def fixedCardComp (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fˣ × G3Paper) : ℕ := Fintype.card (FixedComp F h)


end Zpd.FZPDM2.OrbitDeg3



/-! Exact cardinality lemmas for scaled permutation fixed spaces. -/

open scoped BigOperators
open Zpd Zpd.FzpdM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

variable {F : Type*} [Field F]

lemma card_nonzero_functions (F : Type*) [Field F] [Fintype F] [DecidableEq F] (N : ℕ) :
    Nat.card {w : Fin N → F // w ≠ 0} = Fintype.card F ^ N - 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hzero : Fintype.card {w : Fin N → F // w = 0} = 1 :=
    Fintype.card_subtype_eq (0 : Fin N → F)
  have hcompl := Fintype.card_subtype_compl (fun w : Fin N → F => w = 0)
  rw [Fintype.card_fun, Fintype.card_fin, hzero] at hcompl
  exact hcompl

/-- The solution predicate `v (τ i) = c * v i`. -/
def Sol (τ : Fin 6 → Fin 6) (c : F) (v : Fin 6 → F) : Prop :=
  ∀ i : Fin 6, v (τ i) = c * v i

/-- A transport lemma: an explicit bijection between solutions and all functions
on `N` coordinates gives the cardinality `q^N - 1`. -/
lemma card_sol_equiv {τ : Fin 6 → Fin 6} {c : F} {N : ℕ}
    (toFn : (Fin 6 → F) → (Fin N → F)) (invFn : (Fin N → F) → (Fin 6 → F))
    (hzeroL : invFn 0 = 0) (hzeroR : toFn 0 = 0)
    (hsol : ∀ w, Sol τ c (invFn w))
    (hleft : ∀ v, Sol τ c v → invFn (toFn v) = v)
    (hright : ∀ w, toFn (invFn w) = w)
    [Fintype F] [DecidableEq F] :
    Nat.card {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} =
      Fintype.card F ^ N - 1 := by
  classical
  let e : {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} ≃ {w : Fin N → F // w ≠ 0} :=
  { toFun := fun v => ⟨toFn v.1, by
      intro h0
      have h := hleft v.1 v.2.2
      rw [h0, hzeroL] at h
      exact v.2.1 h.symm⟩
    invFun := fun w => ⟨invFn w.1, by
      refine ⟨?_, hsol w.1⟩
      intro h0
      have h := hright w.1
      rw [h0, hzeroR] at h
      exact w.2 h.symm⟩
    left_inv := fun v => Subtype.ext (hleft v.1 v.2.2)
    right_inv := fun w => Subtype.ext (hright w.1) }
  rw [Nat.card_congr e]
  exact card_nonzero_functions F N

/-- Helper: a pair relation with `c^2 ≠ 1` forces both entries to vanish. -/
lemma pair_zero (v : Fin 6 → F) (c : F) (hc : c ^ 2 ≠ 1) {i j : Fin 6}
    (hi : v j = c * v i) (hj : v i = c * v j) :
    v i = 0 ∧ v j = 0 := by
  have hsq : v i = c ^ 2 * v i := by
    calc v i = c * v j := hj
      _ = c * (c * v i) := by rw [hi]
      _ = c ^ 2 * v i := by ring
  have hz : (1 - c ^ 2) * v i = 0 := by
    calc (1 - c ^ 2) * v i = v i - c ^ 2 * v i := by ring
      _ = 0 := by rw [← hsq]; ring
  have hne : (1 - c ^ 2) ≠ 0 := sub_ne_zero.mpr (fun h => hc h.symm)
  have hvi : v i = 0 := (mul_eq_zero.mp hz).resolve_left hne
  have hvj : v j = 0 := by rw [hi, hvi, mul_zero]
  exact ⟨hvi, hvj⟩

/-- Helper: a 3-cycle relation with `c^3 ≠ 1` forces all three entries to vanish. -/
lemma cycle3_zero (v : Fin 6 → F) (c : F) (hc : c ^ 3 ≠ 1) {a b d : Fin 6}
    (h1 : v b = c * v a) (h2 : v d = c * v b) (h3 : v a = c * v d) :
    v a = 0 ∧ v b = 0 ∧ v d = 0 := by
  have hcube : v a = c ^ 3 * v a := by
    calc v a = c * v d := h3
      _ = c * (c * v b) := by rw [h2]
      _ = c * (c * (c * v a)) := by rw [h1]
      _ = c ^ 3 * v a := by ring
  have hz : (1 - c ^ 3) * v a = 0 := by
    calc (1 - c ^ 3) * v a = v a - c ^ 3 * v a := by ring
      _ = 0 := by rw [← hcube]; ring
  have hne : (1 - c ^ 3) ≠ 0 := sub_ne_zero.mpr (fun h => hc h.symm)
  have hva : v a = 0 := (mul_eq_zero.mp hz).resolve_left hne
  have hvb : v b = 0 := by rw [h1, hva, mul_zero]
  have hvd : v d = 0 := by rw [h2, hvb, mul_zero]
  exact ⟨hva, hvb, hvd⟩

/-- Helper: a 6-cycle relation with `c^6 ≠ 1` forces all six entries to vanish. -/
lemma cycle6_zero (v : Fin 6 → F) (c : F) (hc : c ^ 6 ≠ 1) {a b d e f g : Fin 6}
    (h1 : v b = c * v a) (h2 : v d = c * v b) (h3 : v e = c * v d)
    (h4 : v f = c * v e) (h5 : v g = c * v f) (h6 : v a = c * v g) :
    v a = 0 ∧ v b = 0 ∧ v d = 0 ∧ v e = 0 ∧ v f = 0 ∧ v g = 0 := by
  have hpow : v a = c ^ 6 * v a := by
    calc v a = c * v g := h6
      _ = c * (c * v f) := by rw [h5]
      _ = c * (c * (c * v e)) := by rw [h4]
      _ = c * (c * (c * (c * v d))) := by rw [h3]
      _ = c * (c * (c * (c * (c * v b)))) := by rw [h2]
      _ = c * (c * (c * (c * (c * (c * v a))))) := by rw [h1]
      _ = c ^ 6 * v a := by ring
  have hz : (1 - c ^ 6) * v a = 0 := by
    calc (1 - c ^ 6) * v a = v a - c ^ 6 * v a := by ring
      _ = 0 := by rw [← hpow]; ring
  have hne : (1 - c ^ 6) ≠ 0 := sub_ne_zero.mpr (fun h => hc h.symm)
  have hva : v a = 0 := (mul_eq_zero.mp hz).resolve_left hne
  have hvb : v b = 0 := by rw [h1, hva, mul_zero]
  have hvd : v d = 0 := by rw [h2, hvb, mul_zero]
  have hve : v e = 0 := by rw [h3, hvd, mul_zero]
  have hvf : v f = 0 := by rw [h4, hve, mul_zero]
  have hvg : v g = 0 := by rw [h5, hvf, mul_zero]
  exact ⟨hva, hvb, hvd, hve, hvf, hvg⟩

/-- Shape `1^6`: the identity permutation. -/
lemma card_sol_id (τ : Fin 6 → Fin 6) (hτ : ∀ i, τ i = i) (c : F)
    [Fintype F] [DecidableEq F] :
    Nat.card {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} =
      if c = 1 then Fintype.card F ^ 6 - 1 else 0 := by
  classical
  by_cases hc : c = 1
  · subst hc
    have h := card_sol_equiv (F := F) (τ := τ) (c := 1) (N := 6)
      (fun v => v) (fun w => w)
      rfl rfl
      (by intro w i; rw [hτ i]; ring)
      (by intro v _; rfl)
      (by intro w; rfl)
    rw [if_pos rfl]
    exact h
  · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 0)
      (fun _ => 0) (fun _ _ => 0) rfl (by funext i; exact Fin.elim0 i)
      (by intro w i; simp only [Sol, Pi.zero_apply, mul_zero])
      (by
        intro v hv
        funext i
        have hvi : v i = c * v i := by
          have := hv i
          rwa [hτ i] at this
        have hz : (1 - c) * v i = 0 := by
          calc (1 - c) * v i = v i - c * v i := by ring
            _ = 0 := by rw [← hvi]; ring
        have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (fun h => hc h.symm)
        exact ((mul_eq_zero.mp hz).resolve_left h1c).symm)
      (by intro w; funext i; exact Fin.elim0 i)
    rw [pow_zero, Nat.sub_self] at h
    rw [if_neg hc]
    exact h

/-- Shape `2^3` with pairs `(0,1)`, `(2,3)`, `(4,5)`. -/
lemma card_sol_pairs3 (τ : Fin 6 → Fin 6)
    (h0 : τ 0 = 1) (h1 : τ 1 = 0)
    (h2 : τ 2 = 3) (h3 : τ 3 = 2)
    (h4 : τ 4 = 5) (h5 : τ 5 = 4) (c : F) [Fintype F] [DecidableEq F] :
    Nat.card {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} =
      if c ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0 := by
  classical
  by_cases hc : c ^ 2 = 1
  · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 3)
      (fun v => ![v 0, v 2, v 4])
      (fun w => ![w 0, c * w 0, w 1, c * w 1, w 2, c * w 2])
      (by
        funext i
        match i with
        | 0 => rfl
        | 1 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 2 => rfl
        | 3 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 4 => rfl
        | 5 => simp only [Pi.zero_apply, mul_zero] <;> rfl)
      (by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl)
      (by
        intro w i
        match i with
        | 0 => rw [h0]; rfl
        | 1 =>
          rw [h1]
          change w 0 = c * (c * w 0)
          rw [← mul_assoc, ← pow_two, hc, one_mul]
        | 2 => rw [h2]; rfl
        | 3 =>
          rw [h3]
          change w 1 = c * (c * w 1)
          rw [← mul_assoc, ← pow_two, hc, one_mul]
        | 4 => rw [h4]; rfl
        | 5 =>
          rw [h5]
          change w 2 = c * (c * w 2)
          rw [← mul_assoc, ← pow_two, hc, one_mul])
      (by
        intro v hv
        funext i
        match i with
        | 0 => rfl
        | 1 => have h := hv 0; rw [h0] at h; exact h.symm
        | 2 => rfl
        | 3 => have h := hv 2; rw [h2] at h; exact h.symm
        | 4 => rfl
        | 5 => have h := hv 4; rw [h4] at h; exact h.symm)
      (by
        intro w
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl)
    rw [if_pos hc]
    exact h
  · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 0)
      (fun _ => 0) (fun _ _ => 0) rfl (by funext i; exact Fin.elim0 i)
      (by intro w i; simp only [Sol, Pi.zero_apply, mul_zero])
      (by
        intro v hv
        have a0 := hv 0
        have a1 := hv 1
        have a2 := hv 2
        have a3 := hv 3
        have a4 := hv 4
        have a5 := hv 5
        rw [h0] at a0
        rw [h1] at a1
        rw [h2] at a2
        rw [h3] at a3
        rw [h4] at a4
        rw [h5] at a5
        have e01 := pair_zero v c hc a0 a1
        have e23 := pair_zero v c hc a2 a3
        have e45 := pair_zero v c hc a4 a5
        funext i
        match i with
        | 0 => simp only [e01.1]
        | 1 => simp only [e01.2]
        | 2 => simp only [e23.1]
        | 3 => simp only [e23.2]
        | 4 => simp only [e45.1]
        | 5 => simp only [e45.2])
      (by intro w; funext i; exact Fin.elim0 i)
    rw [pow_zero, Nat.sub_self] at h
    rw [if_neg hc]
    exact h

/-- A fixed coordinate with scalar different from one must vanish. -/
lemma fixed_coordinate_zero (v : Fin 6 → F) (c : F) (hc : c ≠ 1) {i : Fin 6}
    (hi : v i = c * v i) : v i = 0 := by
  have hz : (1 - c) * v i = 0 := by
    calc
      (1 - c) * v i = v i - c * v i := by ring
      _ = 0 := by rw [← hi]; ring
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun h => hc h.symm))

/-- Shape `1^2 2^2` with fixed points `0,5` and pairs `(1,2)`, `(3,4)`. -/
lemma card_sol_fixed_pairs (τ : Fin 6 → Fin 6)
    (h0 : τ 0 = 0) (h1 : τ 1 = 2) (h2 : τ 2 = 1)
    (h3 : τ 3 = 4) (h4 : τ 4 = 3) (h5 : τ 5 = 5) (c : F)
    [Fintype F] [DecidableEq F] :
    Nat.card {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} =
      if c = 1 then Fintype.card F ^ 4 - 1
      else if c ^ 2 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  classical
  by_cases hc1 : c = 1
  · subst hc1
    have h := card_sol_equiv (F := F) (τ := τ) (c := 1) (N := 4)
      (fun v => ![v 0, v 1, v 3, v 5])
      (fun w => ![w 0, w 1, w 1, w 2, w 2, w 3])
      (by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | 4 => rfl
        | 5 => rfl)
      (by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl)
      (by
        intro w i
        match i with
        | 0 => rw [h0, one_mul]
        | 1 =>
          rw [h1, one_mul]
          rfl
        | 2 =>
          rw [h2, one_mul]
          rfl
        | 3 =>
          rw [h3, one_mul]
          rfl
        | 4 =>
          rw [h4, one_mul]
          rfl
        | 5 => rw [h5, one_mul])
      (by
        intro v hv
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 =>
          have h := hv 1
          rw [h1] at h
          simp only [one_mul] at h
          exact h.symm
        | 3 => rfl
        | 4 =>
          have h := hv 3
          rw [h3] at h
          simp only [one_mul] at h
          exact h.symm
        | 5 => rfl)
      (by
        intro w
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl)
    rw [if_pos rfl]
    exact h
  · by_cases hc2 : c ^ 2 = 1
    · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 2)
        (fun v => ![v 1, v 3])
        (fun w => ![0, w 0, c * w 0, w 1, c * w 1, 0])
        (by
          funext i
          match i with
          | 0 => simp only [Pi.zero_apply, mul_zero] <;> rfl
          | 1 => simp only [Pi.zero_apply, mul_zero] <;> rfl
          | 2 => simp only [Pi.zero_apply, mul_zero] <;> rfl
          | 3 => simp only [Pi.zero_apply, mul_zero] <;> rfl
          | 4 => simp only [Pi.zero_apply, mul_zero] <;> rfl
          | 5 => simp only [Pi.zero_apply, mul_zero] <;> rfl)
        (by
          funext i
          match i with
          | 0 => rfl
          | 1 => rfl)
        (by
          intro w i
          match i with
          | 0 =>
            rw [h0]
            change (0 : F) = c * 0
            rw [mul_zero]
          | 1 => rw [h1]; rfl
          | 2 =>
            rw [h2]
            change w 0 = c * (c * w 0)
            rw [← mul_assoc, ← pow_two, hc2, one_mul]
          | 3 => rw [h3]; rfl
          | 4 =>
            rw [h4]
            change w 1 = c * (c * w 1)
            rw [← mul_assoc, ← pow_two, hc2, one_mul]
          | 5 =>
            rw [h5]
            change (0 : F) = c * 0
            rw [mul_zero])
        (by
          intro v hv
          have a0 := hv 0
          have a1 := hv 1
          have a3 := hv 3
          have a5 := hv 5
          rw [h0] at a0
          rw [h1] at a1
          rw [h3] at a3
          rw [h5] at a5
          have hz0 := fixed_coordinate_zero v c hc1 a0
          have hz5 := fixed_coordinate_zero v c hc1 a5
          funext i
          match i with
          | 0 => exact hz0.symm
          | 1 => rfl
          | 2 => exact a1.symm
          | 3 => rfl
          | 4 => exact a3.symm
          | 5 => exact hz5.symm)
        (by
          intro w
          funext i
          match i with
          | 0 => rfl
          | 1 => rfl)
      rw [if_neg hc1, if_pos hc2]
      exact h
    · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 0)
        (fun _ => 0) (fun _ _ => 0) rfl (by funext i; exact Fin.elim0 i)
        (by intro w i; simp only [Sol, Pi.zero_apply, mul_zero])
        (by
          intro v hv
          have a0 := hv 0
          have a1 := hv 1
          have a2 := hv 2
          have a3 := hv 3
          have a4 := hv 4
          have a5 := hv 5
          rw [h0] at a0
          rw [h1] at a1
          rw [h2] at a2
          rw [h3] at a3
          rw [h4] at a4
          rw [h5] at a5
          have hz0 := fixed_coordinate_zero v c hc1 a0
          have hz5 := fixed_coordinate_zero v c hc1 a5
          have e12 := pair_zero v c hc2 a1 a2
          have e34 := pair_zero v c hc2 a3 a4
          funext i
          match i with
          | 0 => exact hz0.symm
          | 1 => exact e12.1.symm
          | 2 => exact e12.2.symm
          | 3 => exact e34.1.symm
          | 4 => exact e34.2.symm
          | 5 => exact hz5.symm)
        (by intro w; funext i; exact Fin.elim0 i)
      rw [pow_zero, Nat.sub_self] at h
      rw [if_neg hc1, if_neg hc2]
      exact h

/-- Shape `3^2` with cycles `(0,4,3)` and `(1,5,2)`. -/
lemma card_sol_two_cycles3 (τ : Fin 6 → Fin 6)
    (h0 : τ 0 = 4) (h4 : τ 4 = 3) (h3 : τ 3 = 0)
    (h1 : τ 1 = 5) (h5 : τ 5 = 2) (h2 : τ 2 = 1) (c : F)
    [Fintype F] [DecidableEq F] :
    Nat.card {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} =
      if c ^ 3 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  classical
  by_cases hc : c ^ 3 = 1
  · have hc3 : c * c ^ 2 = 1 := by
      calc
        c * c ^ 2 = c ^ 3 := by ring
        _ = 1 := hc
    have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 2)
      (fun v => ![v 0, v 1])
      (fun w => ![w 0, w 1, c ^ 2 * w 1, c ^ 2 * w 0, c * w 0, c * w 1])
      (by
        funext i
        match i with
        | 0 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 1 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 2 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 3 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 4 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 5 => simp only [Pi.zero_apply, mul_zero] <;> rfl)
      (by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl)
      (by
        intro w i
        match i with
        | 0 => rw [h0]; rfl
        | 1 => rw [h1]; rfl
        | 2 =>
          rw [h2]
          change w 1 = c * (c ^ 2 * w 1)
          rw [← mul_assoc, hc3, one_mul]
        | 3 =>
          rw [h3]
          change w 0 = c * (c ^ 2 * w 0)
          rw [← mul_assoc, hc3, one_mul]
        | 4 =>
          rw [h4]
          change c ^ 2 * w 0 = c * (c * w 0)
          ring
        | 5 =>
          rw [h5]
          change c ^ 2 * w 1 = c * (c * w 1)
          ring)
      (by
        intro v hv
        have a0 := hv 0
        have a4 := hv 4
        have a1 := hv 1
        have a5 := hv 5
        rw [h0] at a0
        rw [h4] at a4
        rw [h1] at a1
        rw [h5] at a5
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 =>
          change c ^ 2 * v 1 = v 2
          rw [a5, a1]
          ring
        | 3 =>
          change c ^ 2 * v 0 = v 3
          rw [a4, a0]
          ring
        | 4 => exact a0.symm
        | 5 => exact a1.symm)
      (by
        intro w
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl)
    rw [if_pos hc]
    exact h
  · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 0)
      (fun _ => 0) (fun _ _ => 0) rfl (by funext i; exact Fin.elim0 i)
      (by intro w i; simp only [Sol, Pi.zero_apply, mul_zero])
      (by
        intro v hv
        have a0 := hv 0
        have a4 := hv 4
        have a3 := hv 3
        have a1 := hv 1
        have a5 := hv 5
        have a2 := hv 2
        rw [h0] at a0
        rw [h4] at a4
        rw [h3] at a3
        rw [h1] at a1
        rw [h5] at a5
        rw [h2] at a2
        obtain ⟨z0, z4, z3⟩ := cycle3_zero v c hc a0 a4 a3
        obtain ⟨z1, z5, z2⟩ := cycle3_zero v c hc a1 a5 a2
        funext i
        match i with
        | 0 => exact z0.symm
        | 1 => exact z1.symm
        | 2 => exact z2.symm
        | 3 => exact z3.symm
        | 4 => exact z4.symm
        | 5 => exact z5.symm)
      (by intro w; funext i; exact Fin.elim0 i)
    rw [pow_zero, Nat.sub_self] at h
    rw [if_neg hc]
    exact h

/-- Shape `6` with cycle `(0,2,3,5,4,1)`. -/
lemma card_sol_cycle6 (τ : Fin 6 → Fin 6)
    (h0 : τ 0 = 2) (h2 : τ 2 = 3) (h3 : τ 3 = 5)
    (h5 : τ 5 = 4) (h4 : τ 4 = 1) (h1 : τ 1 = 0) (c : F)
    [Fintype F] [DecidableEq F] :
    Nat.card {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v} =
      if c ^ 6 = 1 then Fintype.card F - 1 else 0 := by
  classical
  by_cases hc : c ^ 6 = 1
  · have hc6 : c * c ^ 5 = 1 := by
      calc
        c * c ^ 5 = c ^ 6 := by ring
        _ = 1 := hc
    have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 1)
      (fun v => ![v 0])
      (fun w => ![w 0, c ^ 5 * w 0, c * w 0, c ^ 2 * w 0,
        c ^ 4 * w 0, c ^ 3 * w 0])
      (by
        funext i
        match i with
        | 0 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 1 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 2 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 3 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 4 => simp only [Pi.zero_apply, mul_zero] <;> rfl
        | 5 => simp only [Pi.zero_apply, mul_zero] <;> rfl)
      (by
        funext i
        match i with
        | 0 => rfl)
      (by
        intro w i
        match i with
        | 0 => rw [h0]; rfl
        | 1 =>
          rw [h1]
          change w 0 = c * (c ^ 5 * w 0)
          rw [← mul_assoc, hc6, one_mul]
        | 2 =>
          rw [h2]
          change c ^ 2 * w 0 = c * (c * w 0)
          ring
        | 3 =>
          rw [h3]
          change c ^ 3 * w 0 = c * (c ^ 2 * w 0)
          ring
        | 4 =>
          rw [h4]
          change c ^ 5 * w 0 = c * (c ^ 4 * w 0)
          ring
        | 5 =>
          rw [h5]
          change c ^ 4 * w 0 = c * (c ^ 3 * w 0)
          ring)
      (by
        intro v hv
        have a0 := hv 0
        have a2 := hv 2
        have a3 := hv 3
        have a5 := hv 5
        have a4 := hv 4
        have a1 := hv 1
        rw [h0] at a0
        rw [h2] at a2
        rw [h3] at a3
        rw [h5] at a5
        rw [h4] at a4
        rw [h1] at a1
        funext i
        match i with
        | 0 => rfl
        | 1 =>
          change c ^ 5 * v 0 = v 1
          calc
            c ^ 5 * v 0 = c ^ 5 * (c * v 1) := by rw [a1]
            _ = c ^ 6 * v 1 := by ring
            _ = v 1 := by rw [hc, one_mul]
        | 2 => exact a0.symm
        | 3 =>
          change c ^ 2 * v 0 = v 3
          rw [a2, a0]
          ring
        | 4 =>
          change c ^ 4 * v 0 = v 4
          rw [a5, a3, a2, a0]
          ring
        | 5 =>
          change c ^ 3 * v 0 = v 5
          rw [a3, a2, a0]
          ring)
      (by
        intro w
        funext i
        match i with
        | 0 => rfl)
    rw [if_pos hc]
    simpa only [pow_one] using h
  · have h := card_sol_equiv (F := F) (τ := τ) (c := c) (N := 0)
      (fun _ => 0) (fun _ _ => 0) rfl (by funext i; exact Fin.elim0 i)
      (by intro w i; simp only [Sol, Pi.zero_apply, mul_zero])
      (by
        intro v hv
        have a0 := hv 0
        have a2 := hv 2
        have a3 := hv 3
        have a5 := hv 5
        have a4 := hv 4
        have a1 := hv 1
        rw [h0] at a0
        rw [h2] at a2
        rw [h3] at a3
        rw [h5] at a5
        rw [h4] at a4
        rw [h1] at a1
        obtain ⟨z0, z2, z3, z5, z4, z1⟩ :=
          cycle6_zero v c hc a0 a2 a3 a5 a4 a1
        funext i
        match i with
        | 0 => exact z0.symm
        | 1 => exact z1.symm
        | 2 => exact z2.symm
        | 3 => exact z3.symm
        | 4 => exact z4.symm
        | 5 => exact z5.symm)
      (by intro w; funext i; exact Fin.elim0 i)
    rw [pow_zero, Nat.sub_self] at h
    rw [if_neg hc]
    exact h

end
end Zpd.FZPDM2.OrbitDeg3

namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

variable {F : Type*} [Field F]

/-- A computable permutation of six coordinates, with both maps explicit. -/
structure Perm6Data where
  toFun : Fin 6 → Fin 6
  invFun : Fin 6 → Fin 6
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun

/-- Nonzero scaled solutions of a coordinate permutation. -/
abbrev SolSpace (τ : Fin 6 → Fin 6) (c : F) :=
  {v : Fin 6 → F // v ≠ 0 ∧ Sol τ c v}

/-- Composition with one side of an explicit inverse pair preserves nonzeroness. -/
lemma comp_ne_zero_of_inverse (v : Fin 6 → F) (e ei : Fin 6 → Fin 6)
    (h : ∀ i, e (ei i) = i) (hv : v ≠ 0) : (fun i => v (e i)) ≠ 0 := by
  intro hzero
  apply hv
  funext i
  have hi := congrFun hzero (ei i)
  rw [h i] at hi
  exact hi

/-- Transport scaled solutions along an explicit coordinate permutation. -/
def solCongrOf (E : Perm6Data) (τ : Fin 6 → Fin 6) (c : F) :
    SolSpace τ c ≃ SolSpace (fun i => E.invFun (τ (E.toFun i))) c where
  toFun v := ⟨fun i => v.1 (E.toFun i),
    comp_ne_zero_of_inverse v.1 E.toFun E.invFun E.right_inv v.2.1,
    by
      intro i
      change v.1 (E.toFun (E.invFun (τ (E.toFun i)))) = c * v.1 (E.toFun i)
      rw [E.right_inv]
      exact v.2.2 (E.toFun i)⟩
  invFun w := ⟨fun i => w.1 (E.invFun i),
    comp_ne_zero_of_inverse w.1 E.invFun E.toFun E.left_inv w.2.1,
    by
      intro i
      have h := w.2.2 (E.invFun i)
      change w.1 (E.invFun (τ (E.toFun (E.invFun i)))) = c * w.1 (E.invFun i) at h
      rw [E.right_inv] at h
      exact h⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    exact congrArg v.1 (E.right_inv i)
  right_inv w := by
    apply Subtype.ext
    funext i
    exact congrArg w.1 (E.left_inv i)

/-- Cardinality is invariant under the explicit coordinate transport. -/
lemma card_sol_congrOf (E : Perm6Data) (τ : Fin 6 → Fin 6) (c : F) :
    Nat.card (SolSpace (fun i => E.invFun (τ (E.toFun i))) c) =
      Nat.card (SolSpace τ c) :=
  (Nat.card_congr (solCongrOf E τ c)).symm

end
end Zpd.FZPDM2.OrbitDeg3


namespace Zpd.FZPDM2.OrbitDeg3

/-! ## Explicit twelve-element enumeration and coordinate transports -/

/-- The twelve elements of `S₃ × C₂`, in the order used by the certificate. -/
def g3OfIndex : Fin 12 → G3Paper
  | 0 => (Zpd.permOf 0, 1)
  | 1 => (Zpd.permOf 0, Equiv.swap 0 1)
  | 2 => (Zpd.permOf 1, 1)
  | 3 => (Zpd.permOf 1, Equiv.swap 0 1)
  | 4 => (Zpd.permOf 2, 1)
  | 5 => (Zpd.permOf 2, Equiv.swap 0 1)
  | 6 => (Zpd.permOf 3, 1)
  | 7 => (Zpd.permOf 3, Equiv.swap 0 1)
  | 8 => (Zpd.permOf 4, 1)
  | 9 => (Zpd.permOf 4, Equiv.swap 0 1)
  | 10 => (Zpd.permOf 5, 1)
  | 11 => (Zpd.permOf 5, Equiv.swap 0 1)

/-- Representative cycle permutations used by the five cardinality lemmas. -/
def tauId6 : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
def tauPairs3 : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def tauFixedPairs : Fin 6 → Fin 6 := ![0, 2, 1, 4, 3, 5]
def tauTwo3 : Fin 6 → Fin 6 := ![4, 5, 1, 0, 3, 2]
def tauCycle6 : Fin 6 → Fin 6 := ![2, 0, 3, 5, 1, 4]

/-- Package two explicit inverse maps as coordinate permutation data. -/
def perm6Of (f g : Fin 6 → Fin 6)
    (h₁ : Function.LeftInverse g f) (h₂ : Function.RightInverse g f) : Perm6Data :=
  ⟨f, g, h₁, h₂⟩

/-- Identity coordinate transport. -/
def transportId : Perm6Data :=
  perm6Of ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 5]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 1, cycle type `2³`. -/
def transport1 : Perm6Data :=
  perm6Of ![0, 2, 4, 3, 5, 1] ![0, 5, 1, 3, 2, 4]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 2, cycle type `2³`. -/
def transport2 : Perm6Data :=
  perm6Of ![0, 1, 2, 4, 3, 5] ![0, 1, 2, 4, 3, 5]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 3, cycle type `1² 2²`. -/
def transport3 : Perm6Data :=
  perm6Of ![1, 3, 0, 2, 5, 4] ![2, 0, 3, 1, 5, 4]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 6, cycle type `2³`. -/
def transport6 : Perm6Data :=
  perm6Of ![0, 2, 4, 5, 3, 1] ![0, 5, 1, 4, 2, 3]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 8, cycle type `3²`. -/
def transport8 : Perm6Data :=
  perm6Of ![0, 1, 5, 4, 3, 2] ![0, 1, 5, 4, 3, 2]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 9, cycle type `6`. -/
def transport9 : Perm6Data :=
  perm6Of ![0, 2, 1, 4, 3, 5] ![0, 2, 1, 4, 3, 5]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 10, cycle type `2³`. -/
def transport10 : Perm6Data :=
  perm6Of ![0, 2, 1, 3, 4, 5] ![0, 2, 1, 3, 4, 5]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Transport for element 11, cycle type `1² 2²`. -/
def transport11 : Perm6Data :=
  perm6Of ![1, 0, 3, 5, 2, 4] ![1, 0, 4, 2, 5, 3]
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- The explicit enumeration is a bijection, proved by finite kernel computation. -/
noncomputable def g3Equiv : Fin 12 ≃ G3Paper :=
  Equiv.ofBijective g3OfIndex (by exact of_decide_eq_true rfl)

/-- The forward map of `g3Equiv` is definitionally the explicit enumeration. -/
lemma g3Equiv_apply (i : Fin 12) : g3Equiv i = g3OfIndex i := rfl

end Zpd.FZPDM2.OrbitDeg3


namespace Zpd.FZPDM2.OrbitDeg3

noncomputable section

variable {F : Type*} [Field F]

/-- The computable pullback is evaluation at the explicit inverse permutation. -/
lemma actG3Comp_apply (g : G3Paper) (v : P3c F) (i : Fin 6) :
    actG3Comp g v i = v ((g3IdxComp g).symm i) := rfl

/-- Fixed nonzero vectors are exactly nonzero scaled solutions of the word permutation. -/
def fixedCompSolEquiv (h : Fˣ × G3Paper) :
    FixedComp F h ≃ SolSpace (g3IdxComp h.2) (h.1 : F) where
  toFun x := ⟨x.1.1, x.1.2, by
    intro j
    have hx := congrFun x.2 (g3IdxComp h.2 j)
    simp only [actFullComp, Pi.smul_apply, smul_eq_mul, actG3Comp_apply,
      Equiv.symm_apply_apply] at hx
    exact hx.symm⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, by
    funext i
    have hy := y.2.2 ((g3IdxComp h.2).symm i)
    rw [Equiv.apply_symm_apply] at hy
    simp only [actFullComp, Pi.smul_apply, smul_eq_mul, actG3Comp_apply]
    exact hy.symm⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

/-- The computable fixed cardinality is the cardinality of the solution space. -/
lemma fixedCardComp_eq_card_sol (h : Fˣ × G3Paper) [Fintype F] [DecidableEq F] :
    fixedCardComp F h = Nat.card (SolSpace (g3IdxComp h.2) (h.1 : F)) := by
  calc
    fixedCardComp F h = Nat.card (FixedComp F h) := (Nat.card_eq_fintype_card).symm
    _ = Nat.card (SolSpace (g3IdxComp h.2) (h.1 : F)) :=
      Nat.card_congr (fixedCompSolEquiv h)

/-- Apply a representative cycle lemma after an explicit coordinate transport. -/
lemma fixedCard_of_transport (h : Fˣ × G3Paper) (τ : Fin 6 → Fin 6) (E : Perm6Data)
    (hτ : (fun i => g3IdxComp h.2 i) = (fun i => E.invFun (τ (E.toFun i))))
    [Fintype F] [DecidableEq F] :
    fixedCardComp F h = Nat.card (SolSpace τ (h.1 : F)) := by
  rw [fixedCardComp_eq_card_sol]
  change Nat.card (SolSpace (fun i => g3IdxComp h.2 i) (h.1 : F)) = _
  rw [hτ]
  exact card_sol_congrOf E τ (h.1 : F)

/-- Element 0: identity, type `1^6`. -/
lemma fixedCard_0 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 0) =
      if (u : F) = 1 then Fintype.card F ^ 6 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 0) tauId6 transportId
    (by exact of_decide_eq_true rfl)]
  apply card_sol_id <;> exact of_decide_eq_true rfl

/-- Element 1: three pairs. -/
lemma fixedCard_1 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 1) =
      if (u : F) ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 1) tauPairs3 transport1
    (by exact of_decide_eq_true rfl)]
  apply card_sol_pairs3 <;> exact of_decide_eq_true rfl

/-- Element 2: three pairs. -/
lemma fixedCard_2 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 2) =
      if (u : F) ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 2) tauPairs3 transport2
    (by exact of_decide_eq_true rfl)]
  apply card_sol_pairs3 <;> exact of_decide_eq_true rfl

/-- Element 3: two fixed points and two pairs. -/
lemma fixedCard_3 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 3) =
      if (u : F) = 1 then Fintype.card F ^ 4 - 1
      else if (u : F) ^ 2 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 3) tauFixedPairs transport3
    (by exact of_decide_eq_true rfl)]
  apply card_sol_fixed_pairs <;> exact of_decide_eq_true rfl

/-- Element 4: two three-cycles. -/
lemma fixedCard_4 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 4) =
      if (u : F) ^ 3 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 4) tauTwo3 transportId
    (by exact of_decide_eq_true rfl)]
  apply card_sol_two_cycles3 <;> exact of_decide_eq_true rfl

/-- Element 5: one six-cycle. -/
lemma fixedCard_5 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 5) =
      if (u : F) ^ 6 = 1 then Fintype.card F - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 5) tauCycle6 transportId
    (by exact of_decide_eq_true rfl)]
  apply card_sol_cycle6 <;> exact of_decide_eq_true rfl

/-- Element 6: three pairs. -/
lemma fixedCard_6 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 6) =
      if (u : F) ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 6) tauPairs3 transport6
    (by exact of_decide_eq_true rfl)]
  apply card_sol_pairs3 <;> exact of_decide_eq_true rfl

/-- Element 7: two fixed points and two pairs. -/
lemma fixedCard_7 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 7) =
      if (u : F) = 1 then Fintype.card F ^ 4 - 1
      else if (u : F) ^ 2 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 7) tauFixedPairs transportId
    (by exact of_decide_eq_true rfl)]
  apply card_sol_fixed_pairs <;> exact of_decide_eq_true rfl

/-- Element 8: two three-cycles. -/
lemma fixedCard_8 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 8) =
      if (u : F) ^ 3 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 8) tauTwo3 transport8
    (by exact of_decide_eq_true rfl)]
  apply card_sol_two_cycles3 <;> exact of_decide_eq_true rfl

/-- Element 9: one six-cycle. -/
lemma fixedCard_9 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 9) =
      if (u : F) ^ 6 = 1 then Fintype.card F - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 9) tauCycle6 transport9
    (by exact of_decide_eq_true rfl)]
  apply card_sol_cycle6 <;> exact of_decide_eq_true rfl

/-- Element 10: three pairs. -/
lemma fixedCard_10 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 10) =
      if (u : F) ^ 2 = 1 then Fintype.card F ^ 3 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 10) tauPairs3 transport10
    (by exact of_decide_eq_true rfl)]
  apply card_sol_pairs3 <;> exact of_decide_eq_true rfl

/-- Element 11: two fixed points and two pairs. -/
lemma fixedCard_11 (u : Fˣ) [Fintype F] [DecidableEq F] :
    fixedCardComp F (u, g3OfIndex 11) =
      if (u : F) = 1 then Fintype.card F ^ 4 - 1
      else if (u : F) ^ 2 = 1 then Fintype.card F ^ 2 - 1 else 0 := by
  rw [fixedCard_of_transport (u, g3OfIndex 11) tauFixedPairs transport11
    (by exact of_decide_eq_true rfl)]
  apply card_sol_fixed_pairs <;> exact of_decide_eq_true rfl

end
end Zpd.FZPDM2.OrbitDeg3
