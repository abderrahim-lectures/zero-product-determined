import Research.Zpd.Dim7NilBridge

/-!
# Transport of nilpotent trilinear forms

This module defines the linear equivalences `mapBEquiv`, `cEquiv` and
`formN7Equiv` that transport the trilinear form of a nilpotent model along
changes of the two-dimensional parameter space and the central coordinate, and
proves the contraction and form-transport lemmas used in the nilpotent
classification.
-/


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open scoped BigOperators
open Zpd.Dim7
open ZpdDim7Nil
open ZpdNilBridge

namespace ZpdNilForm

variable {K : Type*} [Field K]

/-- Evaluation of a linear endomorphism in the standard coordinates. -/
lemma apply_eq_sum_std (f : V2 K →ₗ[K] V2 K) (u : V2 K) (p : Fin 2) :
    f u p = ∑ a : Fin 2, u a * f (stdV a) p := by
  conv_lhs => rw [vec_eq_coord u]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    stdV_zero, stdV_one]

/-- The covariant action of a linear automorphism on `V ⊗ V`, written in
coordinates. -/
def mapB (g : V2 K ≃ₗ[K] V2 K) : B2 K →ₗ[K] B2 K where
  toFun B := fun p => ∑ a : Fin 2, ∑ b : Fin 2,
    g (stdV a) p.1 * g (stdV b) p.2 * B (a, b)
  map_add' B B' := by
    funext p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c B := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring

lemma mapB_outer (g : V2 K ≃ₗ[K] V2 K) (u v : V2 K) :
    mapB g (outer u v) = outer (g u) (g v) := by
  funext p
  change (∑ a : Fin 2, ∑ b : Fin 2,
    g (stdV a) p.1 * g (stdV b) p.2 * (u a * v b)) = g u p.1 * g v p.2
  calc
    (∑ a : Fin 2, ∑ b : Fin 2,
        g (stdV a) p.1 * g (stdV b) p.2 * (u a * v b)) =
        (∑ a : Fin 2, u a * g (stdV a) p.1) *
          (∑ b : Fin 2, v b * g (stdV b) p.2) := by
      simp only [Fin.sum_univ_two]
      ring
    _ = g u p.1 * g v p.2 :=
      congrArg₂ (· * ·)
        (apply_eq_sum_std (g : V2 K →ₗ[K] V2 K) u p.1).symm
        (apply_eq_sum_std (g : V2 K →ₗ[K] V2 K) v p.2).symm

lemma mapB_symm_left (g : V2 K ≃ₗ[K] V2 K) (B : B2 K) :
    mapB g.symm (mapB g B) = B := by
  conv_lhs => rw [B_eq_sum_outer_std B]
  simp only [map_sum, map_smul, mapB_outer, LinearEquiv.symm_apply_apply]
  exact (B_eq_sum_outer_std B).symm

lemma mapB_symm_right (g : V2 K ≃ₗ[K] V2 K) (B : B2 K) :
    mapB g (mapB g.symm B) = B := by
  conv_lhs => rw [B_eq_sum_outer_std B]
  simp only [map_sum, map_smul, mapB_outer, LinearEquiv.apply_symm_apply]
  exact (B_eq_sum_outer_std B).symm

/-- The degree-two action as a linear equivalence. -/
def mapBEquiv (g : V2 K ≃ₗ[K] V2 K) : B2 K ≃ₗ[K] B2 K where
  toFun := mapB g
  invFun := mapB g.symm
  left_inv := mapB_symm_left g
  right_inv := mapB_symm_right g
  map_add' := map_add (mapB g)
  map_smul' := map_smul (mapB g)

@[simp] lemma mapBEquiv_apply (g : V2 K ≃ₗ[K] V2 K) (B : B2 K) :
    mapBEquiv g B = mapB g B := rfl

@[simp] lemma mapBEquiv_outer (g : V2 K ≃ₗ[K] V2 K) (u v : V2 K) :
    mapBEquiv g (outer u v) = outer (g u) (g v) := mapB_outer g u v

/-- Nonzero scalar multiplication on the top coordinate. -/
def cEquiv {c : K} (hc : c ≠ 0) : K ≃ₗ[K] K where
  toFun s := c * s
  invFun s := c⁻¹ * s
  left_inv s := by
    change c⁻¹ * (c * s) = s
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv s := by
    change c * (c⁻¹ * s) = s
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  map_add' x y := by ring
  map_smul' a x := by
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

@[simp] lemma cEquiv_apply {c : K} (hc : c ≠ 0) (s : K) :
    cEquiv hc s = c * s := rfl

/-- The automorphism of graded coordinates associated to `g` and `c`. -/
def formN7Equiv (g : V2 K ≃ₗ[K] V2 K) {c : K} (hc : c ≠ 0) : N7 K ≃ₗ[K] N7 K :=
  g.prodCongr ((mapBEquiv g).prodCongr (cEquiv hc))

lemma contractLeft_add_right
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (u : V2 K) (B B' : B2 K) :
    ZpdDim7Nil.contractLeft T u (B + B') =
      ZpdDim7Nil.contractLeft T u B + ZpdDim7Nil.contractLeft T u B' := by
  simp only [ZpdDim7Nil.contractLeft, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma contractRight_add_left
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (B B' : B2 K) (v : V2 K) :
    ZpdDim7Nil.contractRight T (B + B') v =
      ZpdDim7Nil.contractRight T B v + ZpdDim7Nil.contractRight T B' v := by
  simp only [ZpdDim7Nil.contractRight, Pi.add_apply, add_mul, Finset.sum_add_distrib]


/-- Left contraction, bundled in its degree-two argument. -/
noncomputable def psiLMap (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    B2 K →ₗ[K] (V2 K →ₗ[K] K) where
  toFun B :=
    { toFun := fun u => ZpdDim7Nil.contractLeft T u B
      map_add' := by
        intro u v
        simp only [ZpdDim7Nil.contractLeft, map_add, LinearMap.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        exact ZpdNilBridge.contractLeft_smul_left T c u B }
  map_add' B B' := by
    apply LinearMap.ext
    intro u
    exact contractLeft_add_right T u B B'
  map_smul' c B := by
    apply LinearMap.ext
    intro u
    exact ZpdNilBridge.contractLeft_smul_right T c u B

/-- Right contraction, bundled in its degree-two argument. -/
noncomputable def psiRMap (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    B2 K →ₗ[K] (V2 K →ₗ[K] K) where
  toFun B :=
    { toFun := fun v => ZpdDim7Nil.contractRight T B v
      map_add' := by
        intro v w
        simp only [ZpdDim7Nil.contractRight, map_add, mul_add,
          Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        exact ZpdNilBridge.contractRight_smul_right T c B v }
  map_add' B B' := by
    apply LinearMap.ext
    intro v
    exact contractRight_add_left T B B' v
  map_smul' c B := by
    apply LinearMap.ext
    intro v
    exact ZpdNilBridge.contractRight_smul_left T c B v

@[simp] lemma psiLMap_apply
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (B : B2 K) (u : V2 K) :
    psiLMap T B u = ZpdDim7Nil.contractLeft T u B := rfl

@[simp] lemma psiRMap_apply
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (B : B2 K) (v : V2 K) :
    psiRMap T B v = ZpdDim7Nil.contractRight T B v := rfl

/-- Compatibility of the left contraction with a form equivalence. -/
lemma contractLeft_formEquiv {T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (g : V2 K ≃ₗ[K] V2 K) {c : K}
    (h : ∀ u v w : V2 K, T' (g u) (g v) (g w) = c * T u v w)
    (u : V2 K) (B : B2 K) :
    ZpdDim7Nil.contractLeft T' (g u) (mapBEquiv g B) =
      c * ZpdDim7Nil.contractLeft T u B := by
  change (psiLMap T' (mapBEquiv g B)) (g u) =
    c * (psiLMap T B) u
  rw [B_eq_sum_outer_std B]
  simp only [map_sum, map_smul, mapBEquiv_apply, mapB_outer,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    psiLMap_apply, contractLeft_outer, h, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- Compatibility of the right contraction with a form equivalence. -/
lemma contractRight_formEquiv {T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (g : V2 K ≃ₗ[K] V2 K) {c : K}
    (h : ∀ u v w : V2 K, T' (g u) (g v) (g w) = c * T u v w)
    (B : B2 K) (v : V2 K) :
    ZpdDim7Nil.contractRight T' (mapBEquiv g B) (g v) =
      c * ZpdDim7Nil.contractRight T B v := by
  change (psiRMap T' (mapBEquiv g B)) (g v) =
    c * (psiRMap T B) v
  rw [B_eq_sum_outer_std B]
  simp only [map_sum, map_smul, mapBEquiv_apply, mapB_outer,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    psiRMap_apply, contractRight_outer, h, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- Multiplication compatibility of the graded-coordinate automorphism. -/
lemma formN7Equiv_nilMul {T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (g : V2 K ≃ₗ[K] V2 K) {c : K} (hc : c ≠ 0)
    (h : ∀ u v w : V2 K, T' (g u) (g v) (g w) = c * T u v w)
    (x y : N7 K) :
    formN7Equiv g hc (nilMul T x y) =
      nilMul T' (formN7Equiv g hc x) (formN7Equiv g hc y) := by
  ext p <;>
    simp only [formN7Equiv, LinearEquiv.prodCongr_apply, nilMul,
      mapBEquiv_outer, contractLeft_formEquiv g h, contractRight_formEquiv g h,
      cEquiv_apply, map_zero, LinearEquiv.map_zero, Pi.zero_apply]
    <;> try ring

/-- Transport a trilinear presentation along `FormEquiv`. -/
lemma isNilModel_of_formEquiv {A : Alg7 K}
    {T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (hA : IsNilModel A T) (h : FormEquiv T T') : IsNilModel A T' := by
  obtain ⟨g, c, hc, hg⟩ := h
  obtain ⟨e, he⟩ := hA
  refine ⟨e.trans (formN7Equiv g hc), ?_⟩
  intro x y
  change formN7Equiv g hc (e (A.mul x y)) =
    nilMul T' (formN7Equiv g hc (e x)) (formN7Equiv g hc (e y))
  rw [he]
  exact formN7Equiv_nilMul g hc hg (e x) (e y)

/-- A nonzero pure-tensor presentation gives one of the five explicit
nilpotent isomorphism classes. -/
theorem isIso_disjunction_of_isNilModel_pure {A : Alg7 K}
    {m n l : V2 K →ₗ[K] K} (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hA : IsNilModel A (pure3 m n l)) :
    IsIso A (Nall (K := K)) ∨ IsIso A (Nmn (K := K)) ∨
      IsIso A (Nml (K := K)) ∨ IsIso A (Nnl (K := K)) ∨
      IsIso A (Ndist (K := K)) := by
  rcases pure_tensor_classification hm hn hl with
    h | h | h | h | h
  · exact Or.inl (isIso_of_isNilModel_formAll
      (isNilModel_of_formEquiv hA h.2))
  · exact Or.inr (Or.inl (isIso_of_isNilModel_formMN
      (isNilModel_of_formEquiv hA h.2)))
  · exact Or.inr (Or.inr (Or.inl (isIso_of_isNilModel_formML
      (isNilModel_of_formEquiv hA h.2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isIso_of_isNilModel_formNL
      (isNilModel_of_formEquiv hA h.2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isIso_of_isNilModel_formDist
      (isNilModel_of_formEquiv hA h.2)))))

end ZpdNilForm
