import Research.Zpd.FzpdM2OrbitDeg4FixedSpaceM9
import Research.Zpd.FzpdM2V0Dim

/-!
# Invariance of the scalar-blind subspace under the corrected word action
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0Dim

namespace Zpd.FZPDM2.V0F3

variable {F : Type*} [Field F]

/-- The lexicographic coefficient form of corrected variable relabelling. -/
lemma coeffP4_paperRelabel4 (π : Equiv.Perm (Fin 4)) (α : P4c F) :
    coeffP4 (paperRelabel4 π α) = Zpd.FZPDM2.M8.permCoeffGen π (coeffP4 α) := by
  funext σ
  change α (w4idx (fun i => π⁻¹ (Zpd.M2Deg4.w4 (w4idx (σ : Fin 4 → Fin 4)) i))) =
    α (w4idx ((π⁻¹ * σ : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4))
  have hw : Zpd.M2Deg4.w4 (w4idx (σ : Fin 4 → Fin 4)) = (σ : Fin 4 → Fin 4) :=
    congrArg (fun e : Equiv.Perm (Fin 4) => (e : Fin 4 → Fin 4)) (w4perm_w4idx σ)
  rw [hw]
  rfl

/-- The lexicographic coefficient form of word reversal. -/
lemma coeffP4_rev4 (α : P4c F) :
    coeffP4 (rev4 α) = Zpd.FZPDM2.M8.revCoeffGen (coeffP4 α) := by
  funext σ
  simp only [coeffP4, rev4, Zpd.FZPDM2.M8.revCoeffGen]
  have hw : Zpd.M2Deg4.w4 (w4idx (σ : Fin 4 → Fin 4)) = (σ : Fin 4 → Fin 4) :=
    congrArg (fun e : Equiv.Perm (Fin 4) => (e : Fin 4 → Fin 4)) (w4perm_w4idx σ)
  rw [hw]
  rfl

/-- Evaluation under corrected variable relabelling permutes the input variables. -/
lemma eval4_paperRelabel4 (π : Equiv.Perm (Fin 4)) (α : P4c F)
    (y : Fin 4 → M2 F) :
    eval4 (paperRelabel4 π α) y = eval4 α (fun j => y (π j)) := by
  change Zpd.M2Deg4.evalP4 (paperRelabel4 π α) y =
    Zpd.M2Deg4.evalP4 α (fun j => y (π j))
  rw [← evalMap_coeffP4_apply, coeffP4_paperRelabel4,
    Zpd.FZPDM2.M8.evalMap_permCoeffGen, evalMap_coeffP4_apply]

/-- Evaluation under word reversal is the transpose of evaluation at transposes. -/
lemma eval4_rev4 (α : P4c F) (y : Fin 4 → M2 F) :
    eval4 (rev4 α) y = (eval4 α (fun j => (y j)ᵀ))ᵀ := by
  change Zpd.M2Deg4.evalP4 (rev4 α) y =
    (Zpd.M2Deg4.evalP4 α (fun j => (y j)ᵀ))ᵀ
  rw [← evalMap_coeffP4_apply, coeffP4_rev4,
    Zpd.FZPDM2.M8.evalMap_revCoeffGen, evalMap_coeffP4_apply]

/-- Deleting the slot `i` and reinserting it with `Fin.succAbove` is the identity
on the internal contraction index. -/
lemma shiftIdx_succAbove (i : Fin 4) (k : Fin 3) :
    shiftIdx i (i.succAbove k) = k := by
  fin_cases i <;> fin_cases k <;> rfl

/-- Scalar-blindness is equivalent to vanishing on every tuple containing an
identity matrix, without choosing coordinates for the other three slots. -/
lemma memV0_iff_eval_with_one (α : P4c F) :
    MemV0 F α ↔ ∀ (i : Fin 4) (y : Fin 4 → M2 F), y i = 1 → eval4 α y = 0 := by
  constructor
  · intro hα i y hy
    let x : Fin 3 → M2 F := fun k => y (i.succAbove k)
    have hc := hα i x
    rw [singleContraction4_eq_shift] at hc
    have ht : (fun j => if j = i then (1 : M2 F) else x (shiftIdx i j)) = y := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [ite_true, hy]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp only [Fin.succAbove_ne, ite_false, x, shiftIdx_succAbove]
    rw [← ht]
    exact hc
  · intro h i x
    rw [singleContraction4_eq_shift]
    apply h i
    simp only [ite_true]

/-- Corrected variable relabelling preserves scalar-blindness. -/
lemma paperRelabel4_memV0 (π : Equiv.Perm (Fin 4)) (α : P4c F)
    (hα : MemV0 F α) : MemV0 F (paperRelabel4 π α) := by
  rw [memV0_iff_eval_with_one] at hα ⊢
  intro i y hy
  rw [eval4_paperRelabel4]
  apply hα (π⁻¹ i)
  change y (π (π.symm i)) = 1
  rw [Equiv.apply_symm_apply]
  exact hy

/-- Word reversal preserves scalar-blindness through transposition. -/
lemma rev4_memV0 (α : P4c F) (hα : MemV0 F α) : MemV0 F (rev4 α) := by
  rw [memV0_iff_eval_with_one] at hα ⊢
  intro i y hy
  rw [eval4_rev4]
  have hz := hα i (fun j => (y j)ᵀ) (by rw [hy, Matrix.transpose_one])
  rw [hz, Matrix.transpose_zero]

/-- The computable word action is relabelling after optional reversal. -/
lemma actG4Comp_eq_paperRelabel_rev (g : G4Paper) (α : P4c F) :
    actG4Comp g α = paperRelabel4 g.1
      (if g.2 = 1 then α else rev4 α) := by
  rw [actG4Comp_eq]
  rcases g with ⟨π, ε⟩
  have hdecomp : actG4 (π, ε) α =
      actG4 (π, (1 : C2)) (actG4 ((1 : Equiv.Perm (Fin 4)), ε) α) := by
    rw [← actG4_mul_apply]
    congr 1
  rw [hdecomp, ← paperRelabel4_eq_actG4]
  rcases C2_eq_one_or_swap ε with rfl | rfl
  · rw [if_pos rfl, show actG4 ((1 : Equiv.Perm (Fin 4)), (1 : C2)) α = α from
      actG4_one_apply α]
  · rw [if_neg (by
      intro h
      have h0 := congrFun (congrArg (fun e : C2 => (e : Fin 2 → Fin 2)) h) 0
      exact (zero_ne_one : (0 : Fin 2) ≠ 1) (by simpa only [Equiv.swap_apply_left, Equiv.Perm.one_apply, id_eq] using h0.symm)),
      ← paperRev4_eq_actG4]

/-- Every corrected word-group element preserves scalar-blindness. -/
lemma actG4Comp_memV0 (g : G4Paper) (α : P4c F)
    (hα : MemV0 F α) : MemV0 F (actG4Comp g α) := by
  rw [actG4Comp_eq_paperRelabel_rev]
  by_cases hg : g.2 = 1
  · rw [if_pos hg]
    exact paperRelabel4_memV0 g.1 α hα
  · rw [if_neg hg]
    exact paperRelabel4_memV0 g.1 (rev4 α) (rev4_memV0 α hα)

end Zpd.FZPDM2.V0F3

/-! Included from `V0F3Model.lean`. -/


/-!
# The normalized scalar-blind group action over `F₃`
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9
open Zpd.FZPDM2.V0Dim

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace Zpd.FZPDM2.V0F3

noncomputable section

variable {F : Type*} [Field F]

/-- Normalizing a word-group image preserves scalar-blindness. -/
lemma norm_act_memV0 (g : G4Paper) (α : V0Space F) :
    MemV0 F (norm4 (actG4Comp g (α : P4c F))) := by
  have ha : actG4Comp g (α : P4c F) ∈ V0Space F := actG4Comp_memV0 g (α : P4c F) α.property
  have hs : s4Coeff F ∈ V0Space F := s4Coeff_mem_V0Space F
  exact (V0Space F).sub_mem ha ((V0Space F).smul_mem ((actG4Comp g (α : P4c F)) 0) hs)

/-- Scalar-blind vectors normalized at coordinate zero. -/
abbrev V0N4 := {v : V0Space (ZMod 3) // (v : P4c (ZMod 3)) 0 = 0}

/-- The zero normalized vector. -/
instance zeroV0N4 : Zero V0N4 := ⟨⟨0, rfl⟩⟩

/-- Nonzero normalized scalar-blind vectors. -/
abbrev XV0 := {v : V0N4 // v ≠ 0}

/-- Normalize a scalar-blind vector inside `V₀`. -/
def toV0N4 (α : V0Space (ZMod 3)) : V0N4 :=
  ⟨⟨norm4 (α : P4c (ZMod 3)), by
      have hs : s4Coeff (ZMod 3) ∈ V0Space (ZMod 3) := s4Coeff_mem_V0Space (ZMod 3)
      exact (V0Space (ZMod 3)).sub_mem α.property
        ((V0Space (ZMod 3)).smul_mem ((α : P4c (ZMod 3)) 0) hs)⟩,
    norm4_zero_coord (α : P4c (ZMod 3))⟩

/-- The normalized word action on scalar-blind vectors. -/
def actV0N4 (g : G4Paper) (v : V0N4) : V0N4 :=
  ⟨⟨norm4 (actG4Comp g (v.1 : P4c (ZMod 3))), norm_act_memV0 g v.1⟩,
    norm4_zero_coord _⟩

/-- Scalar multiplication on the normalized subtype is inherited. -/
instance smulV0N4 : SMul (ZMod 3) V0N4 where
  smul c v := ⟨c • v.1, by
    change (c • (v.1 : V0Space (ZMod 3)) : P4c (ZMod 3)) 0 = 0
    simp only [Submodule.coe_smul, Pi.smul_apply, v.2, smul_zero]⟩

/-- The normalized word action is a multiplicative group action. -/
instance mulActionV0N4 : MulAction G4Paper V0N4 where
  smul := actV0N4
  one_smul v := by
    apply Subtype.ext
    apply Subtype.ext
    change norm4 (actG4Comp 1 (v.1 : P4c (ZMod 3))) = (v.1 : P4c (ZMod 3))
    rw [actG4Comp_one]
    exact norm4_of_mem (v := ⟨(v.1 : P4c (ZMod 3)), v.2⟩)
  mul_smul g h v := by
    apply Subtype.ext
    apply Subtype.ext
    change norm4 (actG4Comp (g * h) (v.1 : P4c (ZMod 3))) =
      norm4 (actG4Comp g (norm4 (actG4Comp h (v.1 : P4c (ZMod 3)))))
    rw [actG4Comp_mul, norm4_act]

/-- Units and word symmetries act jointly on normalized vectors. -/
instance mulActionFullV0N4 : MulAction ((ZMod 3)ˣ × G4Paper) V0N4 where
  smul h v := (h.1 : ZMod 3) • actV0N4 h.2 v
  one_smul v := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 : ZMod 3) • norm4 (actG4Comp 1 (v.1 : P4c (ZMod 3))) =
      (v.1 : P4c (ZMod 3))
    rw [actG4Comp_one, one_smul]
    exact norm4_of_mem (v := ⟨(v.1 : P4c (ZMod 3)), v.2⟩)
  mul_smul g h v := by
    apply Subtype.ext
    apply Subtype.ext
    change ((g.1 * h.1 : (ZMod 3)ˣ) : ZMod 3) •
        norm4 (actG4Comp (g.2 * h.2) (v.1 : P4c (ZMod 3))) =
      (g.1 : ZMod 3) • norm4 (actG4Comp g.2
        ((h.1 : ZMod 3) • norm4 (actG4Comp h.2 (v.1 : P4c (ZMod 3)))))
    rw [actG4Comp_mul, actG4Comp_smul, norm4_smul, norm4_act]
    simp only [Units.val_mul, mul_smul]

/-- The joint action fixes the zero normalized vector. -/
instance smulZeroFullV0N4 : SMulZeroClass ((ZMod 3)ˣ × G4Paper) V0N4 where
  smul_zero h := by
    apply Subtype.ext
    apply Subtype.ext
    change (h.1 : ZMod 3) • norm4 (actG4Comp h.2 (0 : P4c (ZMod 3))) = 0
    have hz : actG4Comp h.2 (0 : P4c (ZMod 3)) = 0 := by
      have h0 := actG4Comp_smul h.2 (0 : ZMod 3) (0 : P4c (ZMod 3))
      simpa only [zero_smul] using h0
    rw [hz, norm4_zero, smul_zero]

/-- The joint action preserves nonzero vectors. -/
instance mulActionXV0 : MulAction ((ZMod 3)ˣ × G4Paper) XV0 where
  smul h v := ⟨h • v.1, by
    intro hz
    apply v.2
    have h' := congrArg (fun z : V0N4 => h⁻¹ • z) hz
    change h⁻¹ • (h • v.1) = h⁻¹ • (0 : V0N4) at h'
    rw [← mul_smul, inv_mul_cancel, one_smul, smul_zero] at h'
    exact h'⟩
  one_smul v := by
    apply Subtype.ext
    exact one_smul ((ZMod 3)ˣ × G4Paper) v.1
  mul_smul g h v := by
    apply Subtype.ext
    exact mul_smul g h v.1

end

end Zpd.FZPDM2.V0F3



/-!
# Bridge from the paper's `V₀` relation to normalized group orbits
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4M9

set_option maxHeartbeats 800000

namespace Zpd.FZPDM2.V0F3

noncomputable section

/-- The projective paper classes counted by `thm:v0-f3`. -/
abbrev PaperOrbits := {x : Quotient (g4OrbitSetoidV0Paper (ZMod 3)) //
  ∃ α : V0Space (ZMod 3), (α : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} ∧
    Quotient.mk (g4OrbitSetoidV0Paper (ZMod 3)) α = x}

/-- Noncomputable finite enumeration of normalized scalar-blind vectors. -/
noncomputable instance fintypeV0N4 : Fintype V0N4 := by
  classical
  infer_instance

/-- Noncomputable finite enumeration of nonzero normalized vectors. -/
noncomputable instance fintypeXV0 : Fintype XV0 := by
  classical
  infer_instance

/-- Fixed-point subtypes are finite. -/
noncomputable instance fintypeFixedV0 (h : (ZMod 3)ˣ × G4Paper) :
    Fintype (MulAction.fixedBy XV0 h) := by
  classical
  infer_instance

/-- Group orbits on nonzero normalized scalar-blind vectors. -/
abbrev OrbitQuotient := Quotient (MulAction.orbitRel ((ZMod 3)ˣ × G4Paper) XV0)

/-- Relabelling as an endomorphism of the scalar-blind subtype. -/
def relV0 (π : Equiv.Perm (Fin 4)) (v : V0Space (ZMod 3)) : V0Space (ZMod 3) :=
  ⟨paperRelabel4 π (v : P4c (ZMod 3)), paperRelabel4_memV0 π (v : P4c (ZMod 3)) v.property⟩

/-- Reversal as an endomorphism of the scalar-blind subtype. -/
def revV0 (v : V0Space (ZMod 3)) : V0Space (ZMod 3) :=
  ⟨rev4 (v : P4c (ZMod 3)), rev4_memV0 (v : P4c (ZMod 3)) v.property⟩

/-- The full computable word action on the scalar-blind subtype. -/
def actV0 (g : G4Paper) (v : V0Space (ZMod 3)) : V0Space (ZMod 3) :=
  ⟨actG4Comp g (v : P4c (ZMod 3)), actG4Comp_memV0 g (v : P4c (ZMod 3)) v.property⟩

/-- Projective scaling is a paper step. -/
lemma eqvGen_scale (c : ZMod 3) (hc : c ≠ 0) (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (c • v) v :=
  Relation.EqvGen.symm v (c • v)
    (Relation.EqvGen.rel v (c • v) (Or.inl ⟨c, hc, rfl⟩))

/-- Relabelling is a paper step. -/
lemma eqvGen_relabel (π : Equiv.Perm (Fin 4)) (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (relV0 π v) v :=
  Relation.EqvGen.symm v (relV0 π v)
    (Relation.EqvGen.rel v (relV0 π v) (Or.inr (Or.inl ⟨π, rfl⟩)))

/-- Reversal is a paper step. -/
lemma eqvGen_rev (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (revV0 v) v :=
  Relation.EqvGen.symm v (revV0 v)
    (Relation.EqvGen.rel v (revV0 v) (Or.inr (Or.inr (Or.inl rfl))))

/-- The standard polynomial as a scalar-blind vector. -/
def s4V0 : V0Space (ZMod 3) := ⟨s4Coeff (ZMod 3), s4Coeff_mem_V0Space (ZMod 3)⟩

/-- Translation by the standard polynomial is a paper step. -/
lemma eqvGen_translate (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3))
      (v + s4V0) v :=
  Relation.EqvGen.symm v _
    (Relation.EqvGen.rel v _ (Or.inr (Or.inr (Or.inr rfl))))

/-- Every scalar multiple of the translation generator is in the generated relation. -/
lemma eqvGen_translate_smul (t : ZMod 3) (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (v + t • s4V0) v := by
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero]
    exact Relation.EqvGen.refl v
  · have h₁ : Relation.EqvGen (g4StepV0Paper (ZMod 3))
        (v + t • s4V0) (t⁻¹ • (v + t • s4V0)) :=
      (eqvGen_scale t⁻¹ (inv_ne_zero ht) (v + t • s4V0)).symm
    have hscale : t⁻¹ • (v + t • s4V0) = t⁻¹ • v + s4V0 := by
      apply Subtype.ext
      change t⁻¹ • ((v : P4c (ZMod 3)) + t • s4Coeff (ZMod 3)) =
        t⁻¹ • (v : P4c (ZMod 3)) + s4Coeff (ZMod 3)
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have h₂ : Relation.EqvGen (g4StepV0Paper (ZMod 3))
        (t⁻¹ • (v + t • s4V0)) (t⁻¹ • v) := by
      rw [hscale]
      exact eqvGen_translate (t⁻¹ • v)
    have hcancel : t • (t⁻¹ • v) = v := by
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    have h₃ : Relation.EqvGen (g4StepV0Paper (ZMod 3)) (t⁻¹ • v) v := by
      have h := eqvGen_scale t ht (t⁻¹ • v)
      rw [hcancel] at h
      exact h.symm
    exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.trans _ _ _ h₂ h₃)

/-- Normalization is in the paper relation. -/
lemma eqvGen_norm (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (toV0N4 v).1 v := by
  have heq : (toV0N4 v).1 = v + (-(v : P4c (ZMod 3)) 0) • s4V0 := by
    apply Subtype.ext
    change norm4 (v : P4c (ZMod 3)) =
      (v : P4c (ZMod 3)) + (-(v : P4c (ZMod 3)) 0) • s4Coeff (ZMod 3)
    simp only [norm4, neg_smul, sub_eq_add_neg]
  rw [heq]
  exact eqvGen_translate_smul (-(v : P4c (ZMod 3)) 0) v

/-- A whole word-group element is in the paper relation. -/
lemma eqvGen_actV0 (g : G4Paper) (v : V0Space (ZMod 3)) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (actV0 g v) v := by
  by_cases hg : g.2 = 1
  · have heq : actV0 g v = relV0 g.1 v := by
      apply Subtype.ext
      change actG4Comp g (v : P4c (ZMod 3)) = paperRelabel4 g.1 (v : P4c (ZMod 3))
      rw [actG4Comp_eq_paperRelabel_rev, if_pos hg]
    rw [heq]
    exact eqvGen_relabel g.1 v
  · have heq : actV0 g v = relV0 g.1 (revV0 v) := by
      apply Subtype.ext
      change actG4Comp g (v : P4c (ZMod 3)) =
        paperRelabel4 g.1 (rev4 (v : P4c (ZMod 3)))
      rw [actG4Comp_eq_paperRelabel_rev, if_neg hg]
    rw [heq]
    exact Relation.EqvGen.trans _ _ _ (eqvGen_relabel g.1 (revV0 v)) (eqvGen_rev v)

/-- A normalized group image is in the paper relation. -/
lemma eqvGen_actV0N4 (g : G4Paper) (v : V0N4) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (actV0N4 g v).1 v.1 := by
  exact Relation.EqvGen.trans _ _ _ (eqvGen_norm (actV0 g v.1)) (eqvGen_actV0 g v.1)

/-- Scaling and word action together are in the paper relation. -/
lemma eqvGen_actFullV0N4 (h : (ZMod 3)ˣ × G4Paper) (v : V0N4) :
    Relation.EqvGen (g4StepV0Paper (ZMod 3)) (h • v).1 v.1 := by
  exact Relation.EqvGen.trans _ _ _
    (eqvGen_scale (h.1 : ZMod 3) (Units.ne_zero h.1) (actV0N4 h.2 v).1)
    (eqvGen_actV0N4 h.2 v)

/-- A paper step preserves non-membership in the standard-polynomial line. -/
lemma step_not_mem_iff {a b : V0Space (ZMod 3)} (h : g4StepV0Paper (ZMod 3) a b) :
    (a : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} ↔
      (b : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} := by
  exact OrbitDeg4M9.step_not_mem_iff h

/-- The generated paper relation preserves non-membership in the line. -/
lemma eqvGen_not_mem_iff {a b : V0Space (ZMod 3)}
    (h : Relation.EqvGen (g4StepV0Paper (ZMod 3)) a b) :
    (a : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} ↔
      (b : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} := by
  induction h with
  | rel x y hxy => exact step_not_mem_iff hxy
  | refl x => exact Iff.rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ih₁ ih₂ => exact ih₁.trans ih₂

/-- A normalized scalar-blind representative equipped with its non-line proof. -/
def normX (α : V0Space (ZMod 3))
    (hα : (α : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)}) : XV0 :=
  ⟨toV0N4 α, by
    intro hz
    have hn : norm4 (α : P4c (ZMod 3)) = 0 := congrArg (fun z : V0N4 => (z.1 : P4c (ZMod 3))) hz
    exact hα ((norm4_eq_zero_iff (α : P4c (ZMod 3))).mp hn)⟩

/-- One paper step gives an orbit relation between normalized representatives. -/
lemma step_orbit {a b : V0Space (ZMod 3)}
    (ha : (a : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)})
    (hb : (b : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)})
    (h : g4StepV0Paper (ZMod 3) a b) :
    normX a ha ∈ MulAction.orbit ((ZMod 3)ˣ × G4Paper) (normX b hb) := by
  have hf := OrbitDeg4M9.step_orbit ha hb h
  rcases MulAction.mem_orbit_iff.mp hf with ⟨k, hk⟩
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨k, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : X4 (ZMod 3) => (z.1.1 : P4c (ZMod 3))) hk

/-- Any chain of paper steps gives an orbit relation. -/
lemma eqvGen_orbit {a b : V0Space (ZMod 3)}
    (h : Relation.EqvGen (g4StepV0Paper (ZMod 3)) a b)
    (ha : (a : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)})
    (hb : (b : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)}) :
    normX a ha ∈ MulAction.orbit ((ZMod 3)ˣ × G4Paper) (normX b hb) := by
  induction h with
  | rel x y hxy => exact step_orbit ha hb hxy
  | refl x => exact MulAction.mem_orbit_self _
  | symm x y hxy ih => exact MulAction.mem_orbit_symm.mpr (ih hb ha)
  | trans x y z hxy hyz ih₁ ih₂ =>
      have hy : (y : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} :=
        (eqvGen_not_mem_iff hxy).mp ha
      exact MulAction.mem_orbit_trans (ih₁ ha hy) (ih₂ hy hb)

/-- Image of a paper representative in the group-orbit quotient. -/
def normOrbit (α : V0Space (ZMod 3))
    (hα : (α : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)}) : OrbitQuotient :=
  Quotient.mk (MulAction.orbitRel ((ZMod 3)ˣ × G4Paper) XV0) (normX α hα)

/-- Send a paper class to a group orbit using its stored representative. -/
def paperToOrbit (x : PaperOrbits) : OrbitQuotient :=
  normOrbit (Classical.choose x.property) (Classical.choose_spec x.property).1

/-- The map `paperToOrbit` is independent of the chosen representative. -/
lemma paperToOrbit_eq (x : PaperOrbits) (α : V0Space (ZMod 3))
    (hα : (α : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)})
    (hq : Quotient.mk (g4OrbitSetoidV0Paper (ZMod 3)) α = x.1) :
    paperToOrbit x = normOrbit α hα := by
  unfold paperToOrbit
  apply Quotient.sound
  apply eqvGen_orbit _ (Classical.choose_spec x.property).1 hα
  change (g4OrbitSetoidV0Paper (ZMod 3)).r _ _
  exact Quotient.exact ((Classical.choose_spec x.property).2.trans hq.symm)

/-- A nonzero normalized vector is outside the standard-polynomial line. -/
lemma normalized_not_mem (v : V0N4) (hv : v ≠ 0) :
    (v.1 : P4c (ZMod 3)) ∉ Submodule.span (ZMod 3) {s4Coeff (ZMod 3)} := by
  let nv : N4 (ZMod 3) := ⟨(v.1 : P4c (ZMod 3)), v.2⟩
  have hnv : nv ≠ 0 := by
    intro hz
    apply hv
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : N4 (ZMod 3) => (z : P4c (ZMod 3))) hz
  exact OrbitDeg4M9.normalized_not_mem nv hnv

/-- Send a group orbit back to its paper class. -/
def orbitToPaper (q : OrbitQuotient) : PaperOrbits :=
  Quotient.liftOn' q
    (fun a : XV0 =>
      ⟨Quotient.mk (g4OrbitSetoidV0Paper (ZMod 3)) a.1.1,
        ⟨a.1.1, normalized_not_mem a.1 a.2, rfl⟩⟩)
    (by
      intro a b hab
      apply Subtype.ext
      apply Quotient.sound
      rcases MulAction.mem_orbit_iff.mp hab with ⟨h, rfl⟩
      exact eqvGen_actFullV0N4 h b.1)

/-- The paper classes and normalized group orbits are equivalent types. -/
def paperOrbitEquiv : OrbitQuotient ≃ PaperOrbits where
  toFun := orbitToPaper
  invFun := paperToOrbit
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      rw [paperToOrbit_eq _ a.1.1 (normalized_not_mem a.1 a.2) rfl]
      have hn : normX a.1.1 (normalized_not_mem a.1 a.2) = a := by
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        exact norm4_of_mem (v := ⟨(a.1.1 : P4c (ZMod 3)), a.1.2⟩)
      apply Quotient.sound
      change normX a.1.1 (normalized_not_mem a.1 a.2) ∈
        MulAction.orbit ((ZMod 3)ˣ × G4Paper) a
      rw [hn]
      exact MulAction.mem_orbit_self _
  right_inv x := by
    apply Subtype.ext
    change (orbitToPaper (paperToOrbit x)).1 = x.1
    unfold paperToOrbit orbitToPaper normOrbit
    change Quotient.mk (g4OrbitSetoidV0Paper (ZMod 3))
      (toV0N4 (Classical.choose x.property)).1 = x.1
    calc
      Quotient.mk (g4OrbitSetoidV0Paper (ZMod 3))
          (toV0N4 (Classical.choose x.property)).1 =
          Quotient.mk (g4OrbitSetoidV0Paper (ZMod 3)) (Classical.choose x.property) :=
        Quotient.sound (eqvGen_norm (Classical.choose x.property))
      _ = x.1 := (Classical.choose_spec x.property).2

/-- Burnside's formula in the paper's corrected `V₀` orbit notation. -/
lemma paperOrbitCount_mul_card_group :
    v0OrbitCountPaper (ZMod 3) * Fintype.card ((ZMod 3)ˣ × G4Paper) =
      ∑ h : (ZMod 3)ˣ × G4Paper, Fintype.card (MulAction.fixedBy XV0 h) := by
  classical
  have hcard : v0OrbitCountPaper (ZMod 3) = Fintype.card OrbitQuotient := by
    rw [v0OrbitCountPaper, Nat.card_congr paperOrbitEquiv.symm,
      Nat.card_eq_fintype_card]
  rw [hcard]
  exact (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    ((ZMod 3)ˣ × G4Paper) XV0).symm

end

end Zpd.FZPDM2.V0F3


namespace Zpd.FZPDM2.V0F3

noncomputable section

open Zpd.FZPDM2.OrbitDeg4M9

def v0Matrix : Matrix (Fin 25) (Fin 24) (ZMod 3) := fun r k =>
  Fin.lastCases (if k = 0 then 1 else 0)
    (fun r24 =>
      let ij := (finProdFinEquiv (m := 4) (n := 6)).symm r24
      if Zpd.FZPDM2.V0Dim.redIdx ij.1 k = ij.2 then 1 else 0) r

/-- A contraction row of `v0Matrix` computes one contracted coefficient. -/
lemma v0Matrix_mulVec_castSucc (v : P4c (ZMod 3)) (r : Fin 24) :
    (v0Matrix *ᵥ v) r.castSucc =
      Zpd.FZPDM2.V0Dim.contractCoeff v ((finProdFinEquiv (m := 4) (n := 6)).symm r).1
        ((finProdFinEquiv (m := 4) (n := 6)).symm r).2 := by
  simp only [v0Matrix, Matrix.mulVec, dotProduct, Fin.lastCases_castSucc]
  rw [Zpd.FZPDM2.V0Dim.contractCoeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : Zpd.FZPDM2.V0Dim.redIdx ((finProdFinEquiv (m := 4) (n := 6)).symm r).1 k =
      ((finProdFinEquiv (m := 4) (n := 6)).symm r).2
  · simp only [hk, ite_true, one_mul]
  · simp only [hk, ite_false, zero_mul]

/-- The last row of `v0Matrix` reads coordinate zero. -/
lemma v0Matrix_mulVec_last (v : P4c (ZMod 3)) :
    (v0Matrix *ᵥ v) (Fin.last 24) = v 0 := by
  simp only [v0Matrix, Matrix.mulVec, dotProduct, Fin.lastCases_last,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The kernel of `v0Matrix` is exactly normalized scalar-blindness. -/
lemma mem_v0N4_iff_matrix (v : P4c (ZMod 3)) :
    MemV0 (ZMod 3) v ∧ v 0 = 0 ↔ v0Matrix *ᵥ v = 0 := by
  constructor
  · rintro ⟨hv, h0⟩
    funext r
    refine Fin.lastCases ?_ (fun r24 => ?_) r
    · rw [v0Matrix_mulVec_last, h0]
      rfl
    · rw [v0Matrix_mulVec_castSucc,
        (Zpd.FZPDM2.V0Dim.memV0_iff_contractCoeff_eq_zero v).mp hv]
      rfl
  · intro h
    have hc : ∀ i j, Zpd.FZPDM2.V0Dim.contractCoeff v i j = 0 := by
      intro i j
      let r : Fin 24 := finProdFinEquiv (i, j)
      have hr := congrFun h r.castSucc
      rw [v0Matrix_mulVec_castSucc] at hr
      simpa only [r, Equiv.symm_apply_apply, Pi.zero_apply] using hr
    have h0 := congrFun h (Fin.last 24)
    rw [v0Matrix_mulVec_last] at h0
    exact ⟨(Zpd.FZPDM2.V0Dim.memV0_iff_contractCoeff_eq_zero v).mpr hc, h0⟩


/-- The normalized scalar-blind kernel certificate. -/
def v0Cert : Zpd.FzpdM2Certs.KernelCert (F := ZMod 3) 25 24 8 where
  B := !![0,0,0,0,0,0,0,0;0,0,0,0,1,1,0,0;1,0,2,2,2,2,0,0;2,0,1,1,1,1,1,1;0,0,2,0,2,2,0,0;0,0,0,2,0,0,2,2;0,0,0,0,0,0,2,2;0,0,1,1,0,0,1,1;0,1,2,2,2,2,0,0;0,2,1,1,1,1,1,1;0,0,2,2,2,0,0,0;0,0,0,0,0,2,2,2;2,0,1,1,0,0,0,0;1,0,0,0,0,0,0,0;0,2,0,0,1,1,0,0;0,1,0,0,0,0,0,0;0,0,2,2,0,0,2,0;0,0,0,0,2,2,0,2;0,0,1,0,0,0,0,0;0,0,0,1,0,0,0,0;0,0,0,0,1,0,0,0;0,0,0,0,0,1,0,0;0,0,0,0,0,0,1,0;0,0,0,0,0,0,0,1]
  C := !![0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
  Y := !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1;0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,2;0,0,0,2,2,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0;0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0;0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;1,0,0,1,1,1,0,0,0,0,2,2,0,0,0,0,0,0,0,2,0,0,0,0,2;0,1,1,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,1;0,0,0,2,2,2,0,0,0,0,0,1,0,0,1,1,0,0,0,1,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,2,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,1,1,1,0,0,0,0,0,0,0,1,0,2,2,0,0,2,2,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,2,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,1,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]


set_option maxRecDepth 1000000 in
/-- The coordinate-read matrix is a left inverse of the kernel basis. -/
lemma v0Cert_check_CB : Zpd.FzpdM2Certs.matEqBool 3 (v0Cert.C * v0Cert.B) 1 = true := by
  with_unfolding_all rfl

set_option maxRecDepth 1000000 in
/-- Every certified basis column lies in the contraction kernel. -/
lemma v0Cert_check_AB : Zpd.FzpdM2Certs.matEqBool 3 (v0Matrix * v0Cert.B) 0 = true := by
  with_unfolding_all rfl

set_option maxRecDepth 1000000 in
/-- The complementary projection factors through the contraction matrix. -/
lemma v0Cert_check_Y : Zpd.FzpdM2Certs.matEqBool 3
    (1 - v0Cert.B * v0Cert.C) (v0Cert.Y * v0Matrix) = true := by
  with_unfolding_all rfl

/-- The three matrix equations certified by `v0Cert`. -/
lemma v0Cert_check : v0Cert.Check 25 24 8 v0Matrix :=
  ⟨Zpd.FzpdM2Certs.matEqBool_spec v0Cert_check_CB,
    Zpd.FzpdM2Certs.matEqBool_spec v0Cert_check_AB,
    Zpd.FzpdM2Certs.matEqBool_spec v0Cert_check_Y⟩

/-- Normalized scalar-blind vectors are exactly the kernel of `v0Matrix`. -/
def v0N4EquivKernel : V0N4 ≃ {v : P4c (ZMod 3) // v0Matrix *ᵥ v = 0} where
  toFun v := ⟨(v.1 : P4c (ZMod 3)),
    (mem_v0N4_iff_matrix (v.1 : P4c (ZMod 3))).mp ⟨v.1.property, v.2⟩⟩
  invFun v := ⟨⟨v.1, ((mem_v0N4_iff_matrix v.1).mpr v.2).1⟩,
    ((mem_v0N4_iff_matrix v.1).mpr v.2).2⟩
  left_inv v := rfl
  right_inv v := rfl

/-- A checked kernel certificate supplies coordinates on its kernel. -/
def kernelCoordEquiv {m n d : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod 3)}
    (cert : Zpd.FzpdM2Certs.KernelCert (F := ZMod 3) m n d)
    (h : cert.Check m n d A) :
    {v : Fin n → ZMod 3 // A *ᵥ v = 0} ≃ (Fin d → ZMod 3) where
  toFun v := cert.C *ᵥ v.1
  invFun w := ⟨cert.B *ᵥ w, by
    rw [Matrix.mulVec_mulVec, h.2.1, Matrix.zero_mulVec]⟩
  left_inv v := by
    apply Subtype.ext
    have hfac : (1 - cert.B * cert.C) *ᵥ v.1 = (cert.Y * A) *ᵥ v.1 := by
      rw [h.2.2]
    have hleft : (1 - cert.B * cert.C) *ᵥ v.1 =
        v.1 - cert.B *ᵥ (cert.C *ᵥ v.1) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hright : (cert.Y * A) *ᵥ v.1 = 0 := by
      rw [← Matrix.mulVec_mulVec, v.2, Matrix.mulVec_zero]
    rw [hleft, hright] at hfac
    exact (sub_eq_zero.mp hfac).symm
  right_inv w := by
    have hCB : cert.C * cert.B = 1 := h.1
    change cert.C *ᵥ (cert.B *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]

/-- Eight coordinates for normalized scalar-blind vectors, read by `v0Cert.C`. -/
def v0CoordEquiv : V0N4 ≃ (Fin 8 → ZMod 3) :=
  v0N4EquivKernel.trans (kernelCoordEquiv v0Cert v0Cert_check)

/-- Coordinates of the zero vector are zero. -/
lemma v0CoordEquiv_zero : v0CoordEquiv 0 = 0 := by
  change v0Cert.C *ᵥ (0 : P4c (ZMod 3)) = 0
  rw [Matrix.mulVec_zero]

/-- Reconstruct a normalized scalar-blind vector from its eight coordinates. -/
lemma v0Coord_expand (v : V0N4) :
    (v.1 : P4c (ZMod 3)) = v0Cert.B *ᵥ v0CoordEquiv v := by
  have h := congrArg (fun z : V0N4 => (z.1 : P4c (ZMod 3)))
    (v0CoordEquiv.symm_apply_apply v)
  exact h.symm

/-- Drop coordinate zero from the eight-column normalized basis. -/
def v0BasisN : Matrix (Fin 23) (Fin 8) (ZMod 3) := fun i j => v0Cert.B i.succ j

/-- The normalized 23-coordinate representation is multiplication by `v0BasisN`. -/
lemma n4ToVec_eq_basisN (v : V0N4) :
    n4ToVec ⟨(v.1 : P4c (ZMod 3)), v.2⟩ = v0BasisN *ᵥ v0CoordEquiv v := by
  funext i
  change (v.1 : P4c (ZMod 3)) i.succ = (v0BasisN *ᵥ v0CoordEquiv v) i
  rw [v0Coord_expand]
  rfl

end

end Zpd.FZPDM2.V0F3
