import Research.Zpd.FzpdM2StatementsFixes
import Research.Zpd.FzpdM2OrbitDeg4BridgeM9

/-!
# Degree-four lifting: injectivity of the binary classes over a characteristic-two field

This scratch module proves the first conjunct of `thm:f4-lift` for the
corrected `G_4` action: the binary classes over `F_2` remain distinct over any
characteristic-two field (in particular `F_4`).  The second conjunct (the
count 432 over `F_4`) is not proved here.

The key observation is that in characteristic two `s_4` is the all-ones
coefficient vector.  A group-orbit relation over a characteristic-two
extension has the form `w = c · (g · v) + t · 1` with `v,w` binary vectors;
if `v` is not constant, the coordinates force `c = 1` and `t ∈ {0,1}`, so the
relation descends to `F_2`.  If `v` is constant then both forms lie in the
zero class `{0, s_4}`.
-/

open scoped BigOperators
open Zpd Zpd.FzpdM2 Zpd.FZPDM2.OrbitDeg4M9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.F4Lift

/-! ## `s_4` is the all-ones coefficient vector in characteristic two -/

lemma s4Sign_eq_one_or_neg (j : Fin 24) :
    Zpd.M2Deg4.s4Sign j = 1 ∨ Zpd.M2Deg4.s4Sign j = -1 := by
  fin_cases j <;> norm_num [Zpd.M2Deg4.s4Sign]

lemma s4Coeff_char2 (K : Type*) [Field K] [CharP K 2] :
    s4Coeff K = fun _ : Fin 24 => (1 : K) := by
  funext j
  rw [s4Coeff, Zpd.M2Deg4.s4]
  rcases s4Sign_eq_one_or_neg j with h | h
  · rw [h]; norm_num
  · rw [h, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one]

lemma sgn4_eq_one_or_neg (π : Equiv.Perm (Fin 4)) :
    sgn4 π = 1 ∨ sgn4 π = -1 := by
  unfold sgn4
  generalize permIndex4 π = j
  fin_cases j <;> norm_num [Zpd.M2Deg4.s4Sign]

lemma sgn4_cast_eq_one (K : Type*) [Field K] [CharP K 2]
    (π : Equiv.Perm (Fin 4)) : ((sgn4 π : ℤ) : K) = 1 := by
  rcases sgn4_eq_one_or_neg π with h | h
  · rw [h]; norm_num
  · rw [h, Int.cast_neg, Int.cast_one, CharTwo.neg_one_eq_one]

lemma actG4_s4_char2 (K : Type*) [Field K] [CharP K 2] (g : G4Paper) :
    actG4 g (s4Coeff K) = s4Coeff K := by
  have h := actG4Comp_s4 K g
  have hcomp : actG4Comp g (s4Coeff K) = actG4 g (s4Coeff K) :=
    actG4Comp_eq g (s4Coeff K)
  rw [hcomp] at h
  rw [h, sgn4_cast_eq_one K g.1, one_smul]

section CharTwoField

variable {F : Type*} [Field F] [CharP F 2]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma embedF2_apply (α : P4c (ZMod 2)) (j : Fin 24) :
    embedF2 (F := F) α j = if α j = 0 then 0 else 1 := rfl

lemma embedF2_zero_or_one (α : P4c (ZMod 2)) (j : Fin 24) :
    embedF2 (F := F) α j = 0 ∨ embedF2 (F := F) α j = 1 := by
  rw [embedF2_apply]
  by_cases h : α j = 0
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

lemma embedF2_injective : Function.Injective (embedF2 (F := F)) := by
  intro α β h
  funext j
  have hj := congrFun h j
  rw [embedF2_apply, embedF2_apply] at hj
  by_cases ha : α j = 0 <;> by_cases hb : β j = 0
  · rw [ha, hb]
  · exfalso
    rw [if_pos ha, if_neg hb] at hj
    exact one_ne_zero hj.symm
  · exfalso
    rw [if_neg ha, if_pos hb] at hj
    exact one_ne_zero hj
  · rcases zmod2_eq_zero_or_one (α j) with ha0 | ha1
    · exact absurd ha0 ha
    · rcases zmod2_eq_zero_or_one (β j) with hb0 | hb1
      · exact absurd hb0 hb
      · rw [ha1, hb1]

lemma embedF2_add (a b : P4c (ZMod 2)) :
    embedF2 (F := F) (a + b) = embedF2 (F := F) a + embedF2 (F := F) b := by
  funext j
  rw [Pi.add_apply, embedF2_apply, embedF2_apply, embedF2_apply, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (a j) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (b j) with hb | hb
  · rw [ha, hb]
    have h00 : (0 : ZMod 2) + 0 = 0 := by rfl
    rw [h00]
    simp only [ite_true, add_zero]
  · rw [ha, hb]
    have h01 : (0 : ZMod 2) + 1 = 1 := by rfl
    rw [h01]
    have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
    simp only [ite_false, h10, ite_true, zero_add]
  · rw [ha, hb]
    have h10 : (1 : ZMod 2) + 0 = 1 := by rfl
    rw [h10]
    have hne : (1 : ZMod 2) ≠ 0 := one_ne_zero
    simp only [hne, ite_false, ite_true, add_zero]
  · rw [ha, hb]
    have h11 : (1 : ZMod 2) + 1 = 0 := by rfl
    rw [h11]
    have hne : (1 : ZMod 2) ≠ 0 := one_ne_zero
    simp only [ite_true, hne, ite_false]
    exact (CharTwo.add_self_eq_zero (1 : F)).symm

lemma embedF2_s4 :
    embedF2 (F := F) (s4Coeff (ZMod 2)) = s4Coeff F := by
  rw [s4Coeff_char2 (ZMod 2), s4Coeff_char2 F]
  funext j
  rw [embedF2_apply]
  norm_num

lemma embedF2_paperRelabel4 (π : Equiv.Perm (Fin 4)) (v : P4c (ZMod 2)) :
    embedF2 (F := F) (paperRelabel4 π v) = paperRelabel4 π (embedF2 (F := F) v) := by
  funext i
  rfl

lemma embedF2_rev4 (v : P4c (ZMod 2)) :
    embedF2 (F := F) (rev4 v) = rev4 (embedF2 (F := F) v) := by
  funext i
  rfl

lemma embedF2_actG4 (g : G4Paper) (v : P4c (ZMod 2)) :
    actG4 g (embedF2 (F := F) v) = embedF2 (F := F) (actG4 g v) := by
  funext i
  rfl

/-- The group action `actG4 g` is injective (its inverse is `actG4 g⁻¹`). -/
lemma actG4_injective (K : Type*) [Field K] (g : G4Paper) :
    Function.Injective (actG4 (F := K) g) := by
  intro x y h
  calc x = actG4 (F := K) g⁻¹ (actG4 (F := K) g x) := by
        rw [← actG4_mul_apply (F := K) g⁻¹ g x, inv_mul_cancel, actG4_one_apply]
    _ = actG4 (F := K) g⁻¹ (actG4 (F := K) g y) := by rw [h]
    _ = y := by
        rw [← actG4_mul_apply (F := K) g⁻¹ g y, inv_mul_cancel, actG4_one_apply]

/-- A single affine group relation: `b = c · (g · a) + t · s₄` with `c ≠ 0`. -/
def g4Rel (K : Type*) [Field K] [CharP K 2] (a b : P4c K) : Prop :=
  ∃ (c : K) (g : G4Paper) (t : K), c ≠ 0 ∧
    b = c • actG4 g a + t • s4Coeff K

lemma g4Rel_refl (K : Type*) [Field K] [CharP K 2] (a : P4c K) : g4Rel K a a := by
  refine ⟨1, 1, 0, one_ne_zero, ?_⟩
  rw [actG4_one_apply, one_smul, zero_smul, add_zero]

lemma g4Rel_symm (K : Type*) [Field K] [CharP K 2] {a b : P4c K}
    (h : g4Rel K a b) : g4Rel K b a := by
  rcases h with ⟨c, g, t, hc, rfl⟩
  refine ⟨c⁻¹, g⁻¹, -c⁻¹ * t, inv_ne_zero hc, ?_⟩
  apply actG4_injective K g
  rw [actG4_add, actG4_smul, actG4_smul]
  rw [← actG4_mul_apply (F := K) g g⁻¹ (c • actG4 g a + t • s4Coeff K)]
  rw [mul_inv_cancel, actG4_one_apply]
  rw [actG4_s4_char2 K g]
  rw [smul_add, smul_smul, smul_smul]
  rw [inv_mul_cancel₀ hc, one_smul]
  have hneg : (-c⁻¹ * t) = -(c⁻¹ * t) := by ring
  rw [hneg, neg_smul, add_assoc, add_neg_cancel, add_zero]

lemma g4Rel_trans (K : Type*) [Field K] [CharP K 2] {a b c : P4c K}
    (h1 : g4Rel K a b) (h2 : g4Rel K b c) : g4Rel K a c := by
  rcases h1 with ⟨c1, g1, t1, hc1, rfl⟩
  rcases h2 with ⟨c2, g2, t2, hc2, rfl⟩
  refine ⟨c2 * c1, g2 * g1, c2 * t1 + t2, mul_ne_zero hc2 hc1, ?_⟩
  rw [actG4_add, actG4_smul, actG4_smul]
  rw [actG4_mul_apply g2 g1 a]
  rw [actG4_s4_char2 K g2]
  rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]

lemma g4Step_sub_g4Rel (K : Type*) [Field K] [CharP K 2] {a b : P4c K}
    (h : g4StepPaper K a b) : g4Rel K a b := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · refine ⟨c, 1, 0, hc, ?_⟩
    rw [actG4_one_apply, zero_smul, add_zero]
  · refine ⟨1, (π, 1), 0, one_ne_zero, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    exact paperRelabel4_eq_actG4 π a
  · refine ⟨1, (1, Equiv.swap (0 : Fin 2) 1), 0, one_ne_zero, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    exact paperRev4_eq_actG4 a
  · refine ⟨1, 1, 1, one_ne_zero, ?_⟩
    rw [actG4_one_apply, one_smul, one_smul]

lemma eqvGen_eqvGen_g4Rel (K : Type*) [Field K] [CharP K 2] {a b : P4c K}
    (h : Relation.EqvGen (g4StepPaper K) a b) : g4Rel K a b := by
  induction h with
  | refl => exact g4Rel_refl K _
  | rel _ _ hstep => exact g4Step_sub_g4Rel K hstep
  | symm _ _ _ ih => exact g4Rel_symm K ih
  | trans _ _ _ _ _ ih1 ih2 => exact g4Rel_trans K ih1 ih2

lemma g4Rel_sub_eqvGen (K : Type*) [Field K] [CharP K 2] {a b : P4c K}
    (h : g4Rel K a b) : Relation.EqvGen (g4StepPaper K) a b := by
  rcases h with ⟨c, g, t, hc, rfl⟩
  have hrewrite : c • actG4 g a + t • s4Coeff K =
      c • (actG4 g a + (c⁻¹ * t) • s4Coeff K) := by
    rw [smul_add, smul_smul]
    have hcoef : c * (c⁻¹ * t) = t := by
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [hcoef]
  rw [hrewrite]
  have h1 : Relation.EqvGen (g4StepPaper K)
      (c • (actG4 g a + (c⁻¹ * t) • s4Coeff K))
      (actG4 g a + (c⁻¹ * t) • s4Coeff K) :=
    eqvGen_scale c hc _
  have h2 : Relation.EqvGen (g4StepPaper K)
      (actG4 g a + (c⁻¹ * t) • s4Coeff K) (actG4 g a) :=
    eqvGen_translate_smul (c⁻¹ * t) _
  have h3 : Relation.EqvGen (g4StepPaper K) (actG4 g a) a :=
    eqvGen_actG4 g a
  exact Relation.EqvGen.symm _ _
    (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3))

lemma g4StepPaper_embed (a b : P4c (ZMod 2)) (h : g4StepPaper (ZMod 2) a b) :
    Relation.EqvGen (g4StepPaper F) (embedF2 (F := F) a) (embedF2 (F := F) b) := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨π, rfl⟩ | rfl | rfl
  · rcases zmod2_eq_zero_or_one c with hc0 | hc1
    · exact absurd hc0 hc
    · rw [hc1, one_smul]
      exact Relation.EqvGen.refl _
  · rw [embedF2_paperRelabel4]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨π, rfl⟩))
  · rw [embedF2_rev4]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl rfl)))
  · rw [embedF2_add, embedF2_s4]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr rfl)))

lemma eqvGen_embed (a b : P4c (ZMod 2))
    (h : Relation.EqvGen (g4StepPaper (ZMod 2)) a b) :
    Relation.EqvGen (g4StepPaper F) (embedF2 (F := F) a) (embedF2 (F := F) b) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | rel _ _ hstep => exact g4StepPaper_embed _ _ hstep
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- The map induced by `embedF2` on the corrected quotient classes. -/
noncomputable def f4LiftFn :
    Quotient (g4OrbitSetoidPaper (ZMod 2)) → Quotient (g4OrbitSetoidPaper F) :=
  Quotient.lift (fun α => Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) α))
    (fun a b h => Quotient.sound (eqvGen_embed a b h))

lemma f4LiftFn_mk (α : P4c (ZMod 2)) :
    f4LiftFn (F := F) (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α) =
      Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) α) := rfl

/-- If `embedF2 α` and `embedF2 β` are in the same corrected `G_4`-orbit over
`F`, then `α` and `β` are in the same corrected `G_4`-orbit over `F_2`. -/
lemma eqvGen_of_embed_eqvGen {α β : P4c (ZMod 2)}
    (h : Relation.EqvGen (g4StepPaper F) (embedF2 (F := F) α) (embedF2 (F := F) β)) :
    Relation.EqvGen (g4StepPaper (ZMod 2)) α β := by
  rcases eqvGen_eqvGen_g4Rel F h with ⟨c, g, t, hc, heq⟩
  have heq' : embedF2 (F := F) β = c • actG4 g (embedF2 (F := F) α) + t • s4Coeff F := heq
  rw [embedF2_actG4, s4Coeff_char2 F] at heq'
  have hcoord : ∀ j : Fin 24, embedF2 (F := F) β j =
      c * embedF2 (F := F) (actG4 g α) j + t := by
    intro j
    have hj := congrFun heq' j
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
  by_cases hconst : ∀ j k : Fin 24, actG4 g α j = actG4 g α k
  · -- constant binary intermediate vector: both forms lie in the zero class
    have hαconst : ∀ j k : Fin 24, α j = α k := by
      intro j k
      have h1 := hconst (g4IdxEquiv g j) (g4IdxEquiv g k)
      simpa [actG4] using h1
    have hβconst : ∀ j k : Fin 24, β j = β k := by
      intro j k
      have hv : embedF2 (F := F) (actG4 g α) j = embedF2 (F := F) (actG4 g α) k := by
        rw [embedF2_apply, embedF2_apply, hconst j k]
      have hjk : embedF2 (F := F) β j = embedF2 (F := F) β k := by
        rw [hcoord j, hcoord k, hv]
      rw [embedF2_apply, embedF2_apply] at hjk
      rcases zmod2_eq_zero_or_one (β j) with hj0 | hj1 <;>
        rcases zmod2_eq_zero_or_one (β k) with hk0 | hk1
      · rw [hj0, hk0]
      · rw [hj0, hk1] at hjk
        exact absurd hjk zero_ne_one
      · rw [hj1, hk0] at hjk
        exact absurd hjk one_ne_zero
      · rw [hj1, hk1]
    have hαcase : α = 0 ∨ α = s4Coeff (ZMod 2) := by
      rcases zmod2_eq_zero_or_one (α 0) with hα0 | hα1
      · left; funext j; rw [hαconst j 0, hα0]; rfl
      · right; funext j
        rw [hαconst j 0, hα1, s4Coeff_char2 (ZMod 2)]
    have hβcase : β = 0 ∨ β = s4Coeff (ZMod 2) := by
      rcases zmod2_eq_zero_or_one (β 0) with hβ0 | hβ1
      · left; funext j; rw [hβconst j 0, hβ0]; rfl
      · right; funext j
        rw [hβconst j 0, hβ1, s4Coeff_char2 (ZMod 2)]
    rcases hαcase with rfl | rfl <;> rcases hβcase with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (by rw [zero_add]))))
    · exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (by rw [zero_add])))))
    · exact Relation.EqvGen.refl _
  · -- nonconstant intermediate vector: force the scalars to lie in F_2
    push_neg at hconst
    obtain ⟨j0, j1, hjne⟩ := hconst
    have branch : ∀ (i0 i1 : Fin 24), actG4 g α i0 = 0 → actG4 g α i1 = 1 →
        Relation.EqvGen (g4StepPaper (ZMod 2)) α β := by
      intro i0 i1 hi0 hi1
      have ht01 : t = 0 ∨ t = 1 := by
        have h0eq := hcoord i0
        have hv0 : embedF2 (F := F) (actG4 g α) i0 = 0 := by
          rw [embedF2_apply, hi0]; rfl
        rw [hv0, mul_zero, zero_add] at h0eq
        rw [← h0eq]
        exact embedF2_zero_or_one (F := F) β i0
      have hcval : c = 1 := by
        have h1eq := hcoord i1
        have hv1 : embedF2 (F := F) (actG4 g α) i1 = 1 := by
          rw [embedF2_apply, hi1]; rfl
        rw [hv1, mul_one] at h1eq
        rcases embedF2_zero_or_one (F := F) β i1 with hb0 | hb1 <;>
          rcases ht01 with ht0 | ht1
        · rw [hb0, ht0] at h1eq
          exfalso
          apply hc
          simpa using h1eq.symm
        · rw [hb0, ht1] at h1eq
          have hsum : c + 1 = 0 := by rw [← h1eq]
          have hneg : c = -1 := by
            have := eq_neg_of_add_eq_zero_left hsum
            simpa using this
          rwa [CharTwo.neg_one_eq_one] at hneg
        · rw [hb1, ht0] at h1eq
          simpa using h1eq.symm
        · rw [hb1, ht1] at h1eq
          exfalso
          apply hc
          have hsum : c + 1 = 1 := h1eq.symm
          have := congrArg (fun x : F => x - 1) hsum
          simpa using this
      have hcoord' : ∀ j : Fin 24, embedF2 (F := F) β j =
          embedF2 (F := F) (actG4 g α) j + t := by
        intro j
        rw [hcoord j, hcval, one_mul]
      rcases ht01 with ht0 | ht1
      · have hβ : β = actG4 g α := by
          apply embedF2_injective (F := F)
          funext j
          have hj := hcoord' j
          rw [ht0, add_zero] at hj
          exact hj
        rw [hβ]
        exact g4Rel_sub_eqvGen (ZMod 2) (a := α) (b := actG4 g α)
          ⟨1, g, 0, one_ne_zero, by rw [one_smul, zero_smul, add_zero]⟩
      · have hβ : β = actG4 g α + s4Coeff (ZMod 2) := by
          apply embedF2_injective (F := F)
          funext j
          rw [embedF2_add, Pi.add_apply, embedF2_s4]
          have hj := hcoord' j
          rw [ht1] at hj
          have hs : s4Coeff F j = 1 := by
            rw [s4Coeff_char2 F]
          rw [hs]
          exact hj
        rw [hβ]
        exact g4Rel_sub_eqvGen (ZMod 2) (a := α)
          (b := actG4 g α + s4Coeff (ZMod 2))
          ⟨1, g, 1, one_ne_zero, by rw [one_smul, one_smul]⟩
    rcases zmod2_eq_zero_or_one (actG4 g α j0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (actG4 g α j1) with h1 | h1
    · exfalso; exact hjne (by rw [h0, h1])
    · exact branch j0 j1 h0 h1
    · exact branch j1 j0 h1 h0
    · exfalso; exact hjne (by rw [h0, h1])

/-- **First conjunct of `thm:f4-lift`** (corrected `G_4` action): the map on
orbit classes induced by `embedF2` is injective. -/
theorem f4LiftFn_injective : Function.Injective (f4LiftFn (F := F)) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ α =>
    induction y using Quotient.inductionOn with
    | _ β =>
      have h' : Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) α) =
          Quotient.mk (g4OrbitSetoidPaper F) (embedF2 (F := F) β) := h
      have he := Quotient.exact h'
      have := eqvGen_of_embed_eqvGen (F := F) he
      exact Quotient.sound this

/-- `thm:f4-lift` with the corrected `G_4` action: the induced map on orbit
classes is injective, and over `F_4` exactly 432 of the image classes are
negative. -/
def Statement_f4_lift_fixed : Prop :=
  (∃ f : Quotient (g4OrbitSetoidPaper (ZMod 2)) →
        Quotient (g4OrbitSetoidPaper (GaloisField 2 2)),
      Function.Injective f ∧
        ∀ α : P4c (ZMod 2),
          f (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α) =
            Quotient.mk (g4OrbitSetoidPaper (GaloisField 2 2))
              (embedF2 (F := GaloisField 2 2) α)) ∧
  Nat.card { x : Quotient (g4OrbitSetoidPaper (GaloisField 2 2)) //
      (∃ α : P4c (ZMod 2),
          Quotient.mk (g4OrbitSetoidPaper (GaloisField 2 2))
            (embedF2 (F := GaloisField 2 2) α) = x) ∧
      (∃ β : P4c (GaloisField 2 2),
        Quotient.mk (g4OrbitSetoidPaper (GaloisField 2 2)) β = x ∧
          ¬ IsFZPD4 β) } = 432

/-- The first conjunct of the corrected `thm:f4-lift`: the map on the
corrected `G_4` orbit classes induced by `embedF2` is injective.  The second
conjunct (the count 432 over `F_4`) is not included. -/
theorem paper_thm_f4_lift_distinct :
    ∃ f : Quotient (g4OrbitSetoidPaper (ZMod 2)) →
        Quotient (g4OrbitSetoidPaper (GaloisField 2 2)),
      Function.Injective f ∧
        ∀ α : P4c (ZMod 2),
          f (Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α) =
            Quotient.mk (g4OrbitSetoidPaper (GaloisField 2 2))
              (embedF2 (F := GaloisField 2 2) α) :=
  ⟨f4LiftFn (F := GaloisField 2 2), f4LiftFn_injective (F := GaloisField 2 2),
    fun _ => rfl⟩

end CharTwoField

end Zpd.FzpdM2.F4Lift
