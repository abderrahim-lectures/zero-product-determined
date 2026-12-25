import Research.Zpd.Dim8SplitSimple
import Research.Zpd.Dim8Hochschild

/-!
# Transitivity of finite separability idempotents

If `A/K` and `K/F` carry finite separability idempotents, then so does `A/F`.
The descended tensor is obtained by applying the map
`(u,v) ↦ ∑ j, (u*r_j) ⊗ (s_j*v)` to the idempotent over `K`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace SeparableTower

universe u v w x y

/-- Reindex a finite separability idempotent on an arbitrary finite index type
as one on `Fin n`, matching `ZpdHoch.HasSeparabilityIdempotent`. -/
theorem hasSeparabilityIdempotent_of_finite
    {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A]
    {ι : Type x} [Fintype ι] (p q : ι → A)
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ a : A, (∑ i, (a * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * a)) :
    ZpdHoch.HasSeparabilityIdempotent F A := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let p' : Fin (Fintype.card ι) → A := fun i => p (e i)
  let q' : Fin (Fintype.card ι) → A := fun i => q (e i)
  refine ⟨Fintype.card ι, p', q', ?_, ?_⟩
  · exact Equiv.sum_comp e (fun i => p i * q i) |>.trans hmul
  · intro a
    calc
      (∑ i, (a * p' i) ⊗ₜ[F] q' i) = ∑ i, (a * p i) ⊗ₜ[F] q i :=
        Equiv.sum_comp e (fun i => (a * p i) ⊗ₜ[F] q i)
      _ = ∑ i, p i ⊗ₜ[F] (q i * a) := htwist a
      _ = ∑ i, p' i ⊗ₜ[F] (q' i * a) :=
        (Equiv.sum_comp e (fun i => p i ⊗ₜ[F] (q i * a))).symm

section Tower

variable {F : Type u} {K : Type v} {A : Type w}
  [Field F] [Field K] [Ring A] [Algebra F K] [Algebra K A] [Algebra F A]
  [IsScalarTower F K A]
  {κ : Type y} [Fintype κ] (r s : κ → K)

/-- The bilinear map whose value is `∑ j, (u*r_j) ⊗ (s_j*v)`.
Its second scalar law uses the twist identity of the base idempotent. -/
noncomputable def towerDescendBilin
    (htwistK : ∀ c : K, (∑ j, (c * r j) ⊗ₜ[F] s j) = ∑ j, r j ⊗ₜ[F] (s j * c)) :
    A →ₗ[K] A →ₗ[K] (A ⊗[F] A) := by
  let T : A → A → A ⊗[F] A := fun a b =>
    ∑ j, (a * algebraMap K A (r j)) ⊗ₜ[F] (algebraMap K A (s j) * b)
  have hbalance : ∀ (c : K) (a b : A), T (c • a) b = T a (c • b) := by
    intro c a b
    let L : K →ₗ[F] A :=
      (LinearMap.mulLeft F a).comp ((Algebra.linearMap K A).restrictScalars F)
    let R : K →ₗ[F] A :=
      (LinearMap.mulRight F b).comp ((Algebra.linearMap K A).restrictScalars F)
    have h := congrArg (TensorProduct.map L R) (htwistK c)
    simp only [map_sum, TensorProduct.map_tmul] at h
    have hleft : ∀ j : κ, (c • a) * algebraMap K A (r j) =
        a * algebraMap K A (c * r j) := by
      intro j
      rw [map_mul, Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc]
    have hright : ∀ j : κ, algebraMap K A (s j) * (c • b) =
        algebraMap K A (s j * c) * b := by
      intro j
      rw [map_mul, Algebra.smul_def, mul_assoc]
    change (∑ j, ((c • a) * algebraMap K A (r j)) ⊗ₜ[F]
      (algebraMap K A (s j) * b)) = ∑ j,
        (a * algebraMap K A (r j)) ⊗ₜ[F] (algebraMap K A (s j) * (c • b))
    calc
      (∑ j, ((c • a) * algebraMap K A (r j)) ⊗ₜ[F]
        (algebraMap K A (s j) * b)) = ∑ j,
          (a * algebraMap K A (c * r j)) ⊗ₜ[F] (algebraMap K A (s j) * b) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hleft j]
      _ = ∑ j, (a * algebraMap K A (r j)) ⊗ₜ[F]
          (algebraMap K A (s j * c) * b) := by
        simpa only [L, R, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          Algebra.linearMap_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using h
      _ = ∑ j, (a * algebraMap K A (r j)) ⊗ₜ[F]
          (algebraMap K A (s j) * (c • b)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hright j]
  have hsmul_left : ∀ (c : K) (a b : A), T (c • a) b = c • T a b := by
    intro c a b
    change (∑ j, ((c • a) * algebraMap K A (r j)) ⊗ₜ[F]
      (algebraMap K A (s j) * b)) = c • ∑ j,
        (a * algebraMap K A (r j)) ⊗ₜ[F] (algebraMap K A (s j) * b)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.smul_tmul']
    simp only [Algebra.smul_def, mul_assoc]
  refine LinearMap.mk₂ K T ?_ hsmul_left ?_ ?_
  · intro a₁ a₂ b
    simp only [T, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  · intro a b₁ b₂
    simp only [T, mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  · intro c a b
    rw [← hbalance c a b]
    exact hsmul_left c a b

/-- The descended map `A ⊗[K] A → A ⊗[F] A`. -/
noncomputable def towerDescend
    (htwistK : ∀ c : K, (∑ j, (c * r j) ⊗ₜ[F] s j) = ∑ j, r j ⊗ₜ[F] (s j * c)) :
    A ⊗[K] A →ₗ[F] (A ⊗[F] A) :=
  (TensorProduct.lift (towerDescendBilin r s htwistK)).restrictScalars F

/-- Evaluation of the descended map on a pure tensor. -/
lemma towerDescend_tmul
    (htwistK : ∀ c : K, (∑ j, (c * r j) ⊗ₜ[F] s j) = ∑ j, r j ⊗ₜ[F] (s j * c))
    (a b : A) :
    towerDescend r s htwistK (a ⊗ₜ[K] b) =
      ∑ j, (a * algebraMap K A (r j)) ⊗ₜ[F] (algebraMap K A (s j) * b) := by
  rfl

/-- Explicit tensor form of transitivity for finite separability idempotents. -/
theorem separabilityIdempotent_tower
    {ι : Type x} [Fintype ι] (p q : ι → A)
    (hmulA : ∑ i, p i * q i = 1)
    (htwistA : ∀ a : A, (∑ i, (a * p i) ⊗ₜ[K] q i) = ∑ i, p i ⊗ₜ[K] (q i * a))
    (hmulK : ∑ j, r j * s j = 1)
    (htwistK : ∀ c : K, (∑ j, (c * r j) ⊗ₜ[F] s j) = ∑ j, r j ⊗ₜ[F] (s j * c)) :
    ∃ (P Q : ι × κ → A),
      (∑ z, P z * Q z = 1) ∧
      (∀ a : A, (∑ z, (a * P z) ⊗ₜ[F] Q z) = ∑ z, P z ⊗ₜ[F] (Q z * a)) := by
  let P : ι × κ → A := fun z => p z.1 * algebraMap K A (r z.2)
  let Q : ι × κ → A := fun z => algebraMap K A (s z.2) * q z.1
  refine ⟨P, Q, ?_, ?_⟩
  · -- First sum the base idempotent, then the idempotent over `K`.
    calc
      (∑ z, P z * Q z) = ∑ i : ι, ∑ j : κ,
          p i * (algebraMap K A (r j) * algebraMap K A (s j)) * q i := by
        simp only [P, Q, Fintype.sum_prod_type, mul_assoc]
      _ = ∑ i : ι, p i * q i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp only [← map_mul]
        rw [← map_sum, hmulK, map_one, mul_one]
      _ = 1 := hmulA
  · intro a
    -- Apply the descended map to the twist identity over `K`.
    have h := congrArg (towerDescend r s htwistK) (htwistA a)
    simp only [map_sum, towerDescend_tmul] at h
    simpa only [P, Q, Fintype.sum_prod_type, mul_assoc] using h

/-- Transitivity of `ZpdHoch.HasSeparabilityIdempotent` in an algebra tower. -/
theorem hasSeparabilityIdempotent_tower
    (hK : ZpdHoch.HasSeparabilityIdempotent F K)
    (hA : ZpdHoch.HasSeparabilityIdempotent K A) :
    ZpdHoch.HasSeparabilityIdempotent F A := by
  obtain ⟨m, r, s, hmulK, htwistK⟩ := hK
  obtain ⟨n, p, q, hmulA, htwistA⟩ := hA
  obtain ⟨P, Q, hmul, htwist⟩ := separabilityIdempotent_tower r s p q
    hmulA htwistA hmulK htwistK
  exact hasSeparabilityIdempotent_of_finite P Q hmul htwist

end Tower

/-- A finite separable field extension has the trace-dual separability
idempotent constructed in `Dim8SplitSimple`. -/
theorem hasSeparabilityIdempotent_of_isSeparable
    (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    ZpdHoch.HasSeparabilityIdempotent F K := by
  classical
  let b : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  exact hasSeparabilityIdempotent_of_finite b b.traceDual
    (Zpd.SplitSimpleAux.sum_mul_traceDual_eq_one b)
    (Zpd.SplitSimpleAux.traceDual_twist_sum b)

/-- A zpd algebra with a separability idempotent over `K` is two-sided zpd
over `F` whenever `K/F` is finite separable. -/
theorem isTwoSidedZPDAlgebra_of_tower
    {F : Type u} {K : Type v} {A : Type w}
    [Field F] [Field K] [Ring A] [Algebra F K] [Algebra K A] [Algebra F A]
    [IsScalarTower F K A] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (hzpd : Zpd.IsZPDAlgebra (K := F) (A := A))
    (hA : ZpdHoch.HasSeparabilityIdempotent K A) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  have hF : ZpdHoch.HasSeparabilityIdempotent F A :=
    hasSeparabilityIdempotent_tower (hasSeparabilityIdempotent_of_isSeparable F K) hA
  exact ZpdHoch.isTwoSidedZPDAlgebra_of_isZPD_of_hasSeparabilityIdempotent hzpd hF

end SeparableTower
end Zpd
