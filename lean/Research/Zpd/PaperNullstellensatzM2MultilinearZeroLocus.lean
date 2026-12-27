import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Zero loci of scalar multilinear forms

Over an arbitrary field, inclusion of the zero locus of one scalar multilinear
form in that of another forces proportionality.  The proof also tracks the
companion statement about pointwise-proportional vector-valued forms.
-/

open scoped BigOperators

namespace Zpd.PaperM2.MultilinearZeroLocus

universe u v

variable {F : Type u} [Field F]

/-- A covector whose kernel contains another covector's kernel is a scalar
multiple of it. -/
theorem linearMap_exists_smul_of_ker_le_ker {V : Type v}
    [AddCommGroup V] [Module F V] (a b : V →ₗ[F] F)
    (h : ∀ x, a x = 0 → b x = 0) : ∃ c : F, b = c • a := by
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    subst a
    ext x
    have hb : b x = 0 := h x (by rfl)
    simp only [LinearMap.zero_apply, zero_smul, hb]
  · obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
      by_contra hn
      push Not at hn
      apply ha
      ext x
      exact hn x
    refine ⟨b v / a v, ?_⟩
    ext w
    by_cases haw : a w = 0
    · have hbw := h w haw
      simp only [LinearMap.smul_apply, smul_eq_mul, haw, mul_zero, hbw]
    · have hz : a ((a w) • v - (a v) • w) = 0 := by
        simp only [map_sub, map_smul, smul_eq_mul]
        ring
      have hbz := h ((a w) • v - (a v) • w) hz
      simp only [map_sub, map_smul, smul_eq_mul] at hbz
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hv]
      have heq : b w * a v - b v * a w = 0 := by
        calc
          b w * a v - b v * a w = -(a w * b v - a v * b w) := by ring
          _ = 0 := neg_eq_zero.mpr hbz
      exact sub_eq_zero.mp heq

/-- Two nonzero vectors admit one covector nonzero on both, over every field. -/
theorem exists_dual_ne_zero_and_ne_zero {Y : Type v}
    [AddCommGroup Y] [Module F Y] {x y : Y} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ φ : Y →ₗ[F] F, φ x ≠ 0 ∧ φ y ≠ 0 := by
  obtain ⟨φ, hφx⟩ := Module.Projective.exists_dual_ne_zero F hx
  by_cases hφy : φ y = 0
  · obtain ⟨ψ, hψy⟩ := Module.Projective.exists_dual_ne_zero F hy
    by_cases hψx : ψ x = 0
    · refine ⟨φ + ψ, ?_, ?_⟩
      · simp only [LinearMap.add_apply, hψx, add_zero]
        exact hφx
      · simp only [LinearMap.add_apply, hφy, zero_add]
        exact hψy
    · exact ⟨ψ, hψx, hψy⟩
  · exact ⟨φ, hφx, hφy⟩

/-- Scalar zero-locus inclusion in `n` vector variables. -/
def ScalarProp (n : ℕ) : Prop :=
  ∀ {M : Fin n → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (a b : (∀ i, M i) →ₘₗ[F] F),
    (∀ x, a x = 0 → b x = 0) → ∃ c : F, b = c • a

/-- Pointwise proportionality of multilinear maps into one vector space. -/
def VectorProp (n : ℕ) : Prop :=
  ∀ {M : Fin n → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {Y : Type (max u v)} [AddCommGroup Y] [Module F Y]
    (a b : (∀ i, M i) →ₘₗ[F] Y),
    (∀ x, ∃ c : F, b x = c • a x) → ∃ c : F, b = c • a

/-- The two forms of the multilinear proportionality lemma, proved by a single
induction on the number of variables. -/
theorem scalarProp_and_vectorProp : ∀ n : ℕ,
    @ScalarProp.{u,v} F _ n ∧ @VectorProp.{u,v} F _ n
  | 0 => by
      constructor
      · unfold ScalarProp
        intro M _ _ a b h
        let x₀ : ∀ i, M i := fun i => i.elim0
        by_cases ha : a x₀ = 0
        · refine ⟨0, ?_⟩
          ext x
          have hx : x = x₀ := Subsingleton.elim _ _
          subst x
          have hb := h x₀ ha
          simp only [hb, zero_smul, zero_apply]
        · refine ⟨b x₀ / a x₀, ?_⟩
          ext x
          have hx : x = x₀ := Subsingleton.elim _ _
          subst x
          simp only [smul_apply, smul_eq_mul]
          exact (div_mul_cancel₀ (b x₀) ha).symm
      · unfold VectorProp
        intro M _ _ Y _ _ a b h
        let x₀ : ∀ i, M i := fun i => i.elim0
        obtain ⟨c, hc⟩ := h x₀
        refine ⟨c, ?_⟩
        ext x
        have hx : x = x₀ := Subsingleton.elim _ _
        subst x
        exact hc
  | n + 1 => by
      have ih : @ScalarProp.{u,v} F _ n ∧ @VectorProp.{u,v} F _ n :=
        scalarProp_and_vectorProp n
      have hs : @ScalarProp.{u,v} F _ (n + 1) := by
        unfold ScalarProp
        intro M _ _ a b h
        have hp : ∀ w, ∃ c : F, b.curryRight w = c • a.curryRight w := by
          intro w
          apply linearMap_exists_smul_of_ker_le_ker
          intro x hx
          exact h (Fin.snoc w x) hx
        obtain ⟨c, hc⟩ := ih.2 a.curryRight b.curryRight hp
        refine ⟨c, ?_⟩
        ext x
        rw [← Fin.snoc_init_self x]
        change b.curryRight (Fin.init x) (x (Fin.last n)) =
          (c • a) (Fin.snoc (Fin.init x) (x (Fin.last n)))
        rw [hc]
        rfl
      refine ⟨hs, ?_⟩
      unfold VectorProp
      intro M _ _ Y _ _ a b h
      by_cases ha : ∀ x, a x = 0
      · refine ⟨0, ?_⟩
        ext x
        obtain ⟨c, hc⟩ := h x
        simp only [ha x, smul_zero] at hc
        simp only [hc, zero_smul, zero_apply]
      · push Not at ha
        obtain ⟨x₀, hx₀⟩ := ha
        obtain ⟨c₀, hc₀⟩ := h x₀
        refine ⟨c₀, ?_⟩
        ext x
        by_cases hax : a x = 0
        · obtain ⟨c, hc⟩ := h x
          simp only [hax, smul_zero] at hc
          simp only [hc, smul_apply, hax, smul_zero]
        · obtain ⟨φ, hφx, hφ₀⟩ :=
            exists_dual_ne_zero_and_ne_zero (F := F) hax hx₀
          have hz : ∀ z, (φ.compMultilinearMap a) z = 0 →
              (φ.compMultilinearMap b) z = 0 := by
            intro z hz
            obtain ⟨c, hc⟩ := h z
            simp only [LinearMap.compMultilinearMap_apply] at hz ⊢
            rw [hc, map_smul, hz, smul_zero]
          obtain ⟨cφ, hcφ⟩ := hs (φ.compMultilinearMap a)
            (φ.compMultilinearMap b) hz
          have hφEq (z : ∀ i, M i) : φ (b z) = cφ * φ (a z) := by
            have he := congrArg (fun k : (∀ i, M i) →ₘₗ[F] F => k z) hcφ
            simpa only [LinearMap.compMultilinearMap_apply,
              smul_apply, smul_eq_mul] using he
          have hcφ₀ : cφ = c₀ := by
            have he := hφEq x₀
            rw [hc₀, map_smul, smul_eq_mul] at he
            apply mul_right_cancel₀ hφ₀
            exact he.symm
          obtain ⟨cx, hcx⟩ := h x
          have heq : cx * φ (a x) = c₀ * φ (a x) := by
            calc
              cx * φ (a x) = φ (b x) := by rw [hcx, map_smul, smul_eq_mul]
              _ = cφ * φ (a x) := hφEq x
              _ = c₀ * φ (a x) := by rw [hcφ₀]
          have hcx₀ : cx = c₀ := mul_right_cancel₀ hφx heq
          rw [hcx₀] at hcx
          simpa only [smul_apply] using hcx

/-- Scalar multilinear zero-locus inclusion implies proportionality. -/
theorem multilinearMap_exists_smul_of_zeroLocus {n : ℕ} {M : Fin n → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (a b : (∀ i, M i) →ₘₗ[F] F) (h : ∀ x, a x = 0 → b x = 0) :
    ∃ c : F, b = c • a :=
  by
  have H : @ScalarProp.{u,v} F _ n := (scalarProp_and_vectorProp.{u,v} (F := F) n).1
  unfold ScalarProp at H
  exact H a b h

/-- Pointwise-proportional vector-valued multilinear maps are globally
proportional. -/
theorem multilinearMap_exists_smul_of_pointwise {n : ℕ} {M : Fin n → Type v}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    {Y : Type (max u v)} [AddCommGroup Y] [Module F Y]
    (a b : (∀ i, M i) →ₘₗ[F] Y) (h : ∀ x, ∃ c : F, b x = c • a x) :
    ∃ c : F, b = c • a :=
  by
  have H : @VectorProp.{u,v} F _ n := (scalarProp_and_vectorProp.{u,v} (F := F) n).2
  unfold VectorProp at H
  exact H a b h

end Zpd.PaperM2.MultilinearZeroLocus
