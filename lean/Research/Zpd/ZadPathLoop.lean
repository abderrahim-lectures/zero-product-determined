import Research.Zpd.ZadPath
import Research.Zpd.ZadLocal

open Research.Zpd

/-!
# Path algebras with a loop: failing two-dimensional modules

This file begins the formalization of Theorem `thm:path-modules` (ii) of
*Zero Action Determined Modules for Associative Algebras*: if a finite quiver
has a loop at a vertex, its path algebra has a two-dimensional failing module,
and every one-dimensional module is zero action determined.

The construction sends the vertex idempotent at the loop vertex to `1` in the
dual numbers `K[ε]/(ε²)`, all other vertex idempotents to `0`, every arrow with
both endpoints at the loop vertex to `ε`, and every other arrow to `0`.  The
resulting algebra homomorphism `PathAlgebra K V →ₐ[K] DualNumber K` pulls the
regular dual-number module back to a two-dimensional module over the path
algebra.  The functional `(a, x) ↦ fst(φ a) * snd x` witnesses failure of the
zero action determined property.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace PathLoop

universe u v

variable {K : Type u} [Field K] {V : Type v} [Quiver V] [Fintype V] [DecidableEq V]

/-! ## The algebra homomorphism to the dual numbers -/

/-- Map the path-algebra presentation generators to the dual numbers: the
vertex `v` goes to `1`, other vertices to `0`, every arrow with both endpoints
at `v` goes to `ε`, and all other arrows to `0`. -/
noncomputable def loopGen (v : V) : PathQuiver.PathGen V → DualNumber K := by
  classical
  exact fun g => match g with
    | Sum.inl u => if u = v then 1 else 0
    | Sum.inr s =>
        if s.1 = v ∧ s.2.1 = v then (DualNumber.eps : DualNumber K) else 0

/-- The induced algebra homomorphism from the free algebra on the path
generators to the dual numbers. -/
noncomputable def loopFreeHom (v : V) :
    FreeAlgebra K (PathQuiver.PathGen V) →ₐ[K] DualNumber K :=
  FreeAlgebra.lift (R := K) (loopGen (K := K) (V := V) v)

/-- The free-algebra homomorphism sends the vertex generator `u` to `1` when
`u` is the chosen loop vertex and to `0` otherwise. -/
@[simp]
lemma loopFreeHom_genIdem (v u : V) :
    loopFreeHom (K := K) (V := V) v (PathQuiver.genIdem (K := K) u) =
      if u = v then (1 : DualNumber K) else 0 := by
  -- Unfold to the generating map on the free algebra.
  unfold loopFreeHom PathQuiver.genIdem
  rw [FreeAlgebra.lift_ι_apply]
  rfl

/-- The free-algebra homomorphism sends an arrow `a ⟶ b` to `ε` when both
endpoints are the chosen loop vertex and to `0` otherwise. -/
@[simp]
lemma loopFreeHom_genArrow (v : V) {a b : V} (x : a ⟶ b) :
    loopFreeHom (K := K) (V := V) v (PathQuiver.genArrow (K := K) x) =
      if a = v ∧ b = v then (DualNumber.eps : DualNumber K) else 0 := by
  -- Unfold to the generating map on the free algebra.
  unfold loopFreeHom PathQuiver.genArrow
  rw [FreeAlgebra.lift_ι_apply]
  rfl

/-- The sum of all vertex images is `1`: only the vertex `v` contributes. -/
lemma sum_vertex_ite (v : V) :
    (∑ u : V, (if u = v then (1 : DualNumber K) else 0)) = 1 := by
  -- Isolate the unique nonzero summand at `v`.
  rw [Finset.sum_eq_single v]
  · rw [ite_eq_left rfl]
  · intro u _ huv
    rw [ite_eq_right huv]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

/-- Every defining path relation vanishes in the dual numbers. -/
lemma loopFreeHom_eq_zero_of_mem_relSet (v : V)
    {r : FreeAlgebra K (PathQuiver.PathGen V)}
    (hr : r ∈ PathQuiver.relSet (K := K) (V := V)) :
    loopFreeHom (K := K) (V := V) v r = 0 := by
  rcases hr with ⟨u, rfl⟩ | ⟨u, w, huw, rfl⟩ |
    ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, c, hc, rfl⟩ | ⟨s, c, hc, rfl⟩ | rfl
  · -- `e_u^2 - e_u = 0`
    simp only [map_sub, map_mul, loopFreeHom_genIdem]
    by_cases hu : u = v
    · rw [ite_eq_left hu]
      simp only [one_mul, sub_self]
    · rw [ite_eq_right hu]
      simp only [zero_mul, sub_zero]
  · -- `e_u e_w = 0` for `u ≠ w`
    simp only [map_mul, loopFreeHom_genIdem]
    by_cases hu : u = v
    · have hw : w ≠ v := fun h => huw (hu.trans h.symm)
      rw [ite_eq_left hu, ite_eq_right hw, mul_zero]
    · rw [ite_eq_right hu, zero_mul]
  · -- `e_a x - x = 0`
    rcases s with ⟨a, b, x⟩
    simp only [map_sub, map_mul, loopFreeHom_genIdem, loopFreeHom_genArrow]
    by_cases ha : a = v
    · by_cases hb : b = v
      · rw [ite_eq_left ha, ite_eq_left (show a = v ∧ b = v from ⟨ha, hb⟩)]
        simp only [one_mul, sub_self]
      · have hab : ¬ (a = v ∧ b = v) := fun h => hb h.2
        rw [ite_eq_left ha, ite_eq_right hab]
        simp only [mul_zero, sub_zero]
    · have hab : ¬ (a = v ∧ b = v) := fun h => ha h.1
      rw [ite_eq_right ha, ite_eq_right hab]
      simp only [zero_mul, sub_zero]
  · -- `x e_b - x = 0`
    rcases s with ⟨a, b, x⟩
    simp only [map_sub, map_mul, loopFreeHom_genIdem, loopFreeHom_genArrow]
    by_cases hb : b = v
    · by_cases ha : a = v
      · rw [ite_eq_left (show a = v ∧ b = v from ⟨ha, hb⟩), ite_eq_left hb]
        simp only [mul_one, sub_self]
      · have hab : ¬ (a = v ∧ b = v) := fun h => ha h.1
        rw [ite_eq_right hab, ite_eq_left hb]
        simp only [zero_mul, sub_zero]
    · have hab : ¬ (a = v ∧ b = v) := fun h => hb h.2
      rw [ite_eq_right hab, ite_eq_right hb]
      simp only [mul_zero, sub_zero]
  · -- `e_c x = 0` for `c ≠ a`
    rcases s with ⟨a, b, x⟩
    simp only [map_mul, loopFreeHom_genIdem, loopFreeHom_genArrow]
    by_cases hc' : c = v
    · have ha : a ≠ v := fun h => hc (hc'.trans h.symm)
      have hab : ¬ (a = v ∧ b = v) := fun h => ha h.1
      rw [ite_eq_left hc', ite_eq_right hab, mul_zero]
    · rw [ite_eq_right hc', zero_mul]
  · -- `x e_c = 0` for `c ≠ b`
    rcases s with ⟨a, b, x⟩
    simp only [map_mul, loopFreeHom_genIdem, loopFreeHom_genArrow]
    by_cases hc' : c = v
    · have hb : b ≠ v := fun h => hc (hc'.trans h.symm)
      have hab : ¬ (a = v ∧ b = v) := fun h => hb h.2
      rw [ite_eq_right hab, ite_eq_left hc', zero_mul]
    · rw [ite_eq_right hc', mul_zero]
  · -- `(∑ e_u) - 1 = 0`
    rw [map_sub, map_sum, map_one]
    have hsum : (∑ u : V, loopFreeHom (K := K) (V := V) v
        (PathQuiver.genIdem (K := K) u)) = 1 := by
      simp only [loopFreeHom_genIdem]
      exact sum_vertex_ite v
    rw [hsum, sub_self]

/-- The path-algebra congruence is contained in the kernel of the free-algebra
map to the dual numbers. -/
lemma pathCon_le_ker_loopFreeHom (v : V) :
    PathQuiver.pathCon (K := K) (V := V) ≤
      RingCon.ker (loopFreeHom (K := K) (V := V) v).toRingHom := by
  -- It suffices to check the defining relations of `pathCon`.
  rw [PathQuiver.pathCon, RingCon.ringConGen_le]
  intro x y hxy
  rcases hxy with ⟨r, hr, rfl, rfl⟩
  rw [RingCon.ker_apply, map_zero]
  exact loopFreeHom_eq_zero_of_mem_relSet v hr

/-- The algebra homomorphism `PathAlgebra K V →ₐ[K] DualNumber K` determined by
`loopGen`. -/
noncomputable def pathLoopAlgHom (v : V) :
    PathQuiver.PathAlgebra K V →ₐ[K] DualNumber K :=
  (PathQuiver.pathCon (K := K) (V := V)).liftₐ
    (loopFreeHom (K := K) (V := V) v) (pathCon_le_ker_loopFreeHom v)

/-- The value of `pathLoopAlgHom` on a vertex idempotent is `1` at the loop
vertex and `0` elsewhere. -/
@[simp]
lemma pathLoopAlgHom_vertexIdem (v u : V) :
    pathLoopAlgHom (K := K) (V := V) v (PathQuiver.vertexIdem (K := K) u) =
      if u = v then (1 : DualNumber K) else 0 := by
  -- Compute through the quotient universal property.
  unfold pathLoopAlgHom PathQuiver.vertexIdem PathQuiver.pathQ
  change ((PathQuiver.pathCon (K := K) (V := V)).liftₐ
      (loopFreeHom (K := K) (V := V) v) (pathCon_le_ker_loopFreeHom v))
      ((PathQuiver.genIdem (K := K) u : (PathQuiver.pathCon (K := K) (V := V)).Quotient)) = _
  rw [RingCon.liftₐ_mk]
  exact loopFreeHom_genIdem v u

/-- The value of `pathLoopAlgHom` on an arrow is `ε` at the loop vertex and
`0` otherwise. -/
@[simp]
lemma pathLoopAlgHom_arrowElem {v : V} {a b : V} (x : a ⟶ b) :
    pathLoopAlgHom (K := K) (V := V) v (PathQuiver.arrowElem (K := K) x) =
      if a = v ∧ b = v then (DualNumber.eps : DualNumber K) else 0 := by
  -- Compute through the quotient universal property.
  unfold pathLoopAlgHom PathQuiver.arrowElem PathQuiver.pathQ
  change ((PathQuiver.pathCon (K := K) (V := V)).liftₐ
      (loopFreeHom (K := K) (V := V) v) (pathCon_le_ker_loopFreeHom v))
      ((PathQuiver.genArrow (K := K) x : (PathQuiver.pathCon (K := K) (V := V)).Quotient)) = _
  rw [RingCon.liftₐ_mk]
  exact loopFreeHom_genArrow v x

/-- The loop vertex idempotent maps to `1`. -/
lemma pathLoopAlgHom_vertexIdem_self (v : V) :
    pathLoopAlgHom (K := K) (V := V) v (PathQuiver.vertexIdem (K := K) v) = 1 := by
  rw [pathLoopAlgHom_vertexIdem]
  exact ite_eq_left rfl

/-- A loop at the chosen vertex maps to the nilpotent dual-number generator
`ε`. -/
lemma pathLoopAlgHom_loop {v : V} (ℓ : v ⟶ v) :
    pathLoopAlgHom (K := K) (V := V) v (PathQuiver.arrowElem (K := K) ℓ) =
      (DualNumber.eps : DualNumber K) := by
  rw [pathLoopAlgHom_arrowElem]
  exact ite_eq_left ⟨rfl, rfl⟩

/-! ## Failure of the zero action determined property for the dual-number module -/

section DualNumberModule

/-- The dual numbers over `K` have `K`-dimension `2`. -/
lemma dualFinrank : Module.finrank K (DualNumber K) = 2 := by
  -- `DualNumber K` is definitionally `K × K`.
  change Module.finrank K (K × K) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- In the dual numbers `x * y = 0` implies `fst x * snd y = 0`. -/
lemma dual_fst_mul_snd_eq_zero_of_mul_eq_zero {x y : DualNumber K}
    (h : x * y = 0) :
    TrivSqZeroExt.fst x * TrivSqZeroExt.snd y = 0 := by
  have hf : TrivSqZeroExt.fst (x * y) = 0 := by
    rw [h]
    exact TrivSqZeroExt.fst_zero
  have hs : TrivSqZeroExt.snd (x * y) = 0 := by
    rw [h]
    exact TrivSqZeroExt.snd_zero
  rw [TrivSqZeroExt.fst_mul] at hf
  rw [DualNumber.snd_mul] at hs
  -- Inspect the scalar part of `x`.
  by_cases hp : TrivSqZeroExt.fst x = 0
  · rw [hp, zero_mul]
  · have hyf : TrivSqZeroExt.fst y = 0 := by
      rcases mul_eq_zero.mp hf with h' | h'
      · exact absurd h' hp
      · exact h'
    rw [hyf] at hs
    simp only [mul_zero, add_zero] at hs
    exact hs

/-- The bilinear form `(a, x) ↦ fst(φ a) * snd x` on `A × DualNumber K`. -/
noncomputable def dualForm {A : Type*} [Ring A] [Algebra K A]
    (φ : A →ₐ[K] DualNumber K) :
    A →ₗ[K] DualNumber K →ₗ[K] K where
  toFun a := TrivSqZeroExt.fst (φ a) • (TrivSqZeroExt.sndHom K K)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add,
      TrivSqZeroExt.fst_add, smul_eq_mul, add_mul]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply,
      TrivSqZeroExt.fst_smul, smul_eq_mul, smul_smul]

/-- Coordinate formula for `dualForm`: `(a, x) ↦ fst(φ a) * snd x`. -/
@[simp]
lemma dualForm_apply {A : Type*} [Ring A] [Algebra K A]
    (φ : A →ₐ[K] DualNumber K) (a : A) (x : DualNumber K) :
    dualForm φ a x = TrivSqZeroExt.fst (φ a) * TrivSqZeroExt.snd x := by
  change ((TrivSqZeroExt.fst (φ a)) • (TrivSqZeroExt.sndHom K K)) x = _
  rw [LinearMap.smul_apply, TrivSqZeroExt.sndHom_apply, smul_eq_mul]

/-- The form `dualForm φ` vanishes on pairs with `φ a * x = 0`. -/
lemma dualForm_eq_zero_of_mul_eq_zero {A : Type*} [Ring A] [Algebra K A]
    (φ : A →ₐ[K] DualNumber K) {a : A} {x : DualNumber K}
    (h : φ a * x = 0) : dualForm φ a x = 0 := by
  rw [dualForm_apply]
  exact dual_fst_mul_snd_eq_zero_of_mul_eq_zero h

/-- If the action of `A` on the dual numbers is via `φ`, with `φ e = 1` and
`φ ℓ = ε`, then the module is not zero action determined. -/
lemma not_isZADModule_of_smul_eq {A : Type*} [Ring A] [Algebra K A]
    [Module A (DualNumber K)] [IsScalarTower K A (DualNumber K)]
    (φ : A →ₐ[K] DualNumber K)
    (hsmul : ∀ (a : A) (x : DualNumber K), a • x = φ a * x)
    (e ℓ : A) (he : φ e = 1) (hℓ : φ ℓ = DualNumber.eps) :
    ¬ Zad.IsZADModule K A (DualNumber K) := by
  intro hzad
  let f := dualForm φ
  -- The form `f` vanishes on zero-action pairs.
  have hfzero : ∀ (a : A) (x : DualNumber K),
      Zad.moduleAct K A (DualNumber K) a x = 0 → f a x = 0 := by
    intro a x h0
    apply dualForm_eq_zero_of_mul_eq_zero φ
    rw [← hsmul a x]
    exact h0
  obtain ⟨Φ, hΦ⟩ := hzad f hfzero
  -- Testing on `(e, ε)` forces `Φ ε = 1`.
  have h1 : Φ (DualNumber.eps) = 1 := by
    have h := hΦ e (DualNumber.eps)
    have hfval : f e (DualNumber.eps) = 1 := by
      change dualForm φ e (DualNumber.eps) = 1
      rw [dualForm_apply, he]
      simp only [TrivSqZeroExt.fst_one, DualNumber.snd_eps, mul_one]
    have hact : Zad.moduleAct K A (DualNumber K) e (DualNumber.eps) =
        (DualNumber.eps : DualNumber K) := by
      rw [Zad.moduleAct_apply, hsmul e (DualNumber.eps), he, one_mul]
    rw [hfval, hact] at h
    exact h.symm
  -- Testing on `(ℓ, 1)` forces `Φ ε = 0`, a contradiction.
  have h0 : Φ (DualNumber.eps) = 0 := by
    have h := hΦ ℓ (1 : DualNumber K)
    have hfval : f ℓ (1 : DualNumber K) = 0 := by
      change dualForm φ ℓ (1 : DualNumber K) = 0
      rw [dualForm_apply, hℓ]
      simp only [DualNumber.fst_eps, zero_mul]
    have hact : Zad.moduleAct K A (DualNumber K) ℓ (1 : DualNumber K) =
        (DualNumber.eps : DualNumber K) := by
      rw [Zad.moduleAct_apply, hsmul ℓ (1 : DualNumber K), hℓ, mul_one]
    rw [hfval, hact] at h
    exact h.symm
  exact one_ne_zero (h1.symm.trans h0)

omit [DecidableEq V] in
/-- Theorem `thm:path-modules` (ii), existence part: if the finite quiver has a
loop at `v`, then the path algebra has a two-dimensional failing module. -/
theorem path_loop_failing_two_dim (v : V) (ℓ : v ⟶ v) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : Module (PathQuiver.PathAlgebra K V) W)
      (_ : IsScalarTower K (PathQuiver.PathAlgebra K V) W)
      (_ : FiniteDimensional K W),
      Module.finrank K W = 2 ∧
        ¬ Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W := by
  classical
  -- Provide decidable equality classically to invoke the helper lemmas.
  haveI hdec : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  let A := PathQuiver.PathAlgebra K V
  let φ : A →ₐ[K] DualNumber K := pathLoopAlgHom (K := K) (V := V) v
  -- Pull back the regular dual-number module along `φ`.
  letI : Module A (DualNumber K) := Module.compHom (DualNumber K) φ.toRingHom
  -- The induced action is multiplication by `φ a`.
  have hsmul : ∀ (a : A) (x : DualNumber K), a • x = φ a * x := by
    intro a x
    exact RingHom.toModule_smul φ.toRingHom a x
  -- The scalar action is compatible with the pulled-back action.
  haveI : IsScalarTower K A (DualNumber K) :=
    ⟨fun r a x => by
      rw [hsmul (r • a) x, hsmul a x, map_smul]
      exact Algebra.smul_mul_assoc r (φ a) x⟩
  -- The dual numbers form a two-dimensional space.
  haveI : FiniteDimensional K (DualNumber K) := by
    change Module.Finite K (K × K)
    infer_instance
  -- Package the dual-number module as the required two-dimensional space.
  refine ⟨DualNumber K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, dualFinrank (K := K), ?_⟩
  exact not_isZADModule_of_smul_eq φ hsmul
    (PathQuiver.vertexIdem (K := K) v)
    (PathQuiver.arrowElem (K := K) ℓ)
    (pathLoopAlgHom_vertexIdem_self v) (pathLoopAlgHom_loop ℓ)

omit [DecidableEq V] in
/-- Theorem `thm:path-modules` (ii), one-dimensional part: every
one-dimensional module over a path algebra is zero action determined. -/
theorem path_one_dim_isZADModule
    (W : Type*) [AddCommGroup W] [Module K W]
    [Module (PathQuiver.PathAlgebra K V) W]
    [IsScalarTower K (PathQuiver.PathAlgebra K V) W]
    [FiniteDimensional K W] (hW : Module.finrank K W = 1) :
    Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W :=
  -- This is the general one-dimensional criterion for any unital algebra.
  Zad.isZADModule_of_finrank_one (K := K)
    (A := PathQuiver.PathAlgebra K V) (V := W) hW

omit [DecidableEq V] in
/-- Theorem `thm:path-modules` (ii): if the quiver has a loop, there is a
two-dimensional failing module and every one-dimensional module is zero action
determined. -/
theorem path_modules_of_has_loop
    (hloop : ∃ v : V, Nonempty (v ⟶ v)) :
    (∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : Module (PathQuiver.PathAlgebra K V) W)
      (_ : IsScalarTower K (PathQuiver.PathAlgebra K V) W)
      (_ : FiniteDimensional K W),
      Module.finrank K W = 2 ∧
        ¬ Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W) ∧
    (∀ (W : Type u) [AddCommGroup W] [Module K W]
      [Module (PathQuiver.PathAlgebra K V) W]
      [IsScalarTower K (PathQuiver.PathAlgebra K V) W]
      [FiniteDimensional K W],
      Module.finrank K W = 1 →
        Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W) := by
  -- Extract the loop at a vertex and combine the two parts.
  rcases hloop with ⟨v, ⟨ℓ⟩⟩
  refine ⟨path_loop_failing_two_dim (K := K) (V := V) v ℓ, ?_⟩
  intro W hAdd hK hA hTower hFin hW
  exact path_one_dim_isZADModule (K := K) (V := V) W hW

end DualNumberModule

end PathLoop
end Zpd

/-! ## Paper-facing wrappers -/

namespace Zpd.PaperZadModules

/-- Theorem `thm:path-modules` (ii): a finite quiver with a loop has a
two-dimensional failing module over its path algebra, and every
one-dimensional module is zero action determined. -/
theorem paper_thm_path_modules_has_loop {K : Type u} [Field K] {V : Type v}
    [Quiver V] [Fintype V] (hloop : ∃ v : V, Nonempty (v ⟶ v)) :
    (∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : Module (PathQuiver.PathAlgebra K V) W)
      (_ : IsScalarTower K (PathQuiver.PathAlgebra K V) W)
      (_ : FiniteDimensional K W),
      Module.finrank K W = 2 ∧
        ¬ Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W) ∧
    (∀ (W : Type u) [AddCommGroup W] [Module K W]
      [Module (PathQuiver.PathAlgebra K V) W]
      [IsScalarTower K (PathQuiver.PathAlgebra K V) W]
      [FiniteDimensional K W],
      Module.finrank K W = 1 →
        Zad.IsZADModule K (PathQuiver.PathAlgebra K V) W) :=
  Zpd.PathLoop.path_modules_of_has_loop (K := K) (V := V) hloop

end Zpd.PaperZadModules