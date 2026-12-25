import Research.Zpd.Dim8SplitSimple
import TauCeti.Algebra.CentralSimple.Degree
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Separability idempotents from the Azumaya isomorphism

This module supplies the noncommutative central-simple input needed for the
simple-separable theorem. The construction works in every characteristic:
it uses a linear functional sending `1` to `1`, not a normalized trace.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace AzumayaSep

universe u v

/-- The Azumaya map of a central simple algebra is injective. This is the
injectivity half of TauCeti's `IsSimpleRing.mulLeftRight_injective`, inlined
so that the candidate needs only the existing `CentralSimple.Degree` target. -/
theorem mulLeftRight_injective (K : Type u) (A : Type v)
    [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] :
    Function.Injective (AlgHom.mulLeftRight K A) :=
  RingHom.injective (AlgHom.mulLeftRight K A : (A ⊗[K] Aᵐᵒᵖ) →+* Module.End K A)

/-- The Azumaya map of a finite-dimensional central simple algebra is
bijective, by injectivity and equality of the two finite dimensions. -/
theorem mulLeftRight_bijective (K : Type u) (A : Type v)
    [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    Function.Bijective (AlgHom.mulLeftRight K A) := by
  -- Both sides have dimension `(finrank K A)^2`.
  have hdim : Module.finrank K (A ⊗[K] Aᵐᵒᵖ) = Module.finrank K (Module.End K A) := by
    rw [TauCeti.Algebra.finrank_tensorProduct_mulOpposite, Module.finrank_linearMap, sq]
  exact ⟨mulLeftRight_injective K A,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (AlgHom.mulLeftRight K A).toLinearMap)).mp (mulLeftRight_injective K A)⟩

/-- A finite-dimensional central simple algebra is Azumaya. This packages the
preceding bijectivity as the `IsAzumaya` structure. -/
theorem isAzumaya_of_centralSimple (K : Type u) (A : Type v)
    [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] : IsAzumaya K A where
  bij := mulLeftRight_bijective K A

/-- The linear equivalence `A ⊗[K] A → End_K(A)` obtained by unopposing the
second factor and applying the Azumaya map. -/
noncomputable def azumayaLinearEquiv (K : Type u) (A : Type v)
    [Field K] [Ring A] [Algebra K A] [IsAzumaya K A] :
    A ⊗[K] A ≃ₗ[K] Module.End K A :=
  (TensorProduct.congr (LinearEquiv.refl K A)
    (MulOpposite.opLinearEquiv K)).trans
    (LinearEquiv.ofBijective (AlgHom.mulLeftRight K A).toLinearMap IsAzumaya.bij)

/-- On a pure tensor, the Azumaya linear equivalence is `(p,q) ↦ (x ↦ p*x*q)`. -/
lemma azumayaLinearEquiv_tmul_apply {K : Type u} {A : Type v}
    [Field K] [Ring A] [Algebra K A] [IsAzumaya K A]
    (p q x : A) :
    azumayaLinearEquiv K A (p ⊗ₜ[K] q) x = p * x * q := by
  change AlgHom.mulLeftRight K A (p ⊗ₜ[K] (MulOpposite.op q)) x = p * x * q
  rw [AlgHom.mulLeftRight_apply]
  rfl

/-- Evaluation at `1` turns the Azumaya linear equivalence into multiplication
of the two tensor factors. -/
lemma azumayaLinearEquiv_apply_one {K : Type u} {A : Type v}
    [Field K] [Ring A] [Algebra K A] [IsAzumaya K A]
    (z : A ⊗[K] A) :
    azumayaLinearEquiv K A z 1 = LinearMap.mul' K A z := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
      rw [azumayaLinearEquiv_tmul_apply, LinearMap.mul'_apply, mul_one]
  | add z w hz hw =>
      rw [map_add, LinearMap.add_apply, hz, hw, map_add]

/-- Multiplying a tensor by `a ⊗ 1` on the left acts on its associated
endomorphism by left multiplication by `a`. -/
lemma azumayaLinearEquiv_tmul_one_mul {K : Type u} {A : Type v}
    [Field K] [Ring A] [Algebra K A] [IsAzumaya K A]
    (a : A) (z : A ⊗[K] A) (x : A) :
    azumayaLinearEquiv K A ((a ⊗ₜ[K] (1 : A)) * z) x =
      a * azumayaLinearEquiv K A z x := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        azumayaLinearEquiv_tmul_apply, azumayaLinearEquiv_tmul_apply]
      simp only [mul_assoc]
  | add z w hz hw =>
      rw [mul_add, map_add, map_add, LinearMap.add_apply, hz, hw]
      rw [LinearMap.add_apply, mul_add]

/-- Multiplying a tensor by `1 ⊗ a` on the right acts on its associated
endomorphism by right multiplication by `a`. -/
lemma azumayaLinearEquiv_mul_one_tmul {K : Type u} {A : Type v}
    [Field K] [Ring A] [Algebra K A] [IsAzumaya K A]
    (a : A) (z : A ⊗[K] A) (x : A) :
    azumayaLinearEquiv K A (z * ((1 : A) ⊗ₜ[K] a)) x =
      azumayaLinearEquiv K A z x * a := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        azumayaLinearEquiv_tmul_apply, azumayaLinearEquiv_tmul_apply]
      simp only [mul_assoc]
  | add z w hz hw =>
      rw [add_mul, map_add, map_add, LinearMap.add_apply, hz, hw]
      rw [LinearMap.add_apply, add_mul]

/-- Every Azumaya algebra over a field has a finite separability idempotent.
The inverse image of `x ↦ ℓ(x) • 1`, where `ℓ(1)=1`, is such an idempotent. -/
theorem exists_separabilityIdempotent_of_isAzumaya
    (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] [IsAzumaya K A] :
    ∃ (ι : Type v) (_ : Fintype ι) (p q : ι → A),
      (∑ i, p i * q i = 1) ∧
      (∀ a : A, (∑ i, (a * p i) ⊗ₜ[K] q i) = ∑ i, p i ⊗ₜ[K] (q i * a)) := by
  classical
  -- Faithfulness makes the unit nonzero, so projectivity supplies `ℓ` with `ℓ(1)=1`.
  have h10 : (1 : A) ≠ 0 := by
    intro h
    have hi := FaithfulSMul.algebraMap_injective K A
    have heq : algebraMap K A (0 : K) = algebraMap K A (1 : K) := by
      rw [map_zero, map_one, h]
    exact zero_ne_one (hi heq)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K h10
  -- Pull the scalar-valued endomorphism back through the Azumaya equivalence.
  let f : Module.End K A := LinearMap.smulRight ℓ (1 : A)
  let e : A ⊗[K] A := (azumayaLinearEquiv K A).symm f
  have he : azumayaLinearEquiv K A e = f := (azumayaLinearEquiv K A).apply_symm_apply f
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset e
  -- Index the finite tensor representation by the subtype of members of `S`.
  let ι : Type v := {x // x ∈ S}
  letI : Fintype ι := Finset.Subtype.fintype S
  let p : ι → A := fun i => i.1.1
  let q : ι → A := fun i => i.1.2
  have he_sum : e = ∑ i : ι, p i ⊗ₜ[K] q i := by
    rw [hS, ← Finset.sum_attach, Finset.attach_eq_univ]
  refine ⟨ι, inferInstance, p, q, ?_, ?_⟩
  · -- Evaluate `he` at `1`; the left side is the required product sum.
    have h := congrArg (fun g : Module.End K A => g 1) he
    rw [azumayaLinearEquiv_apply_one, he_sum, map_sum] at h
    change (∑ i, p i * q i) = f 1 at h
    rw [show f 1 = 1 from by
      change ℓ 1 • (1 : A) = 1
      rw [hℓ, one_smul]] at h
    exact h
  · intro a
    -- Identify the two sums with multiplication of `e` by `a ⊗ 1` and `1 ⊗ a`.
    have hL : (∑ i, (a * p i) ⊗ₜ[K] q i) = (a ⊗ₜ[K] (1 : A)) * e := by
      rw [he_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have hR : (∑ i, p i ⊗ₜ[K] (q i * a)) = e * ((1 : A) ⊗ₜ[K] a) := by
      rw [he_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hL, hR]
    -- Apply the injective Azumaya equivalence and compare both endomorphisms.
    apply (azumayaLinearEquiv K A).injective
    apply LinearMap.ext
    intro x
    rw [azumayaLinearEquiv_tmul_one_mul, azumayaLinearEquiv_mul_one_tmul, he]
    -- The endomorphism `f` takes central scalar values, so its values commute with `a`.
    change a * (ℓ x • (1 : A)) = (ℓ x • (1 : A)) * a
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Every finite-dimensional central simple algebra has a finite
separability idempotent over its base field. -/
theorem exists_separabilityIdempotent_of_centralSimple
    (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ (ι : Type v) (_ : Fintype ι) (p q : ι → A),
      (∑ i, p i * q i = 1) ∧
      (∀ a : A, (∑ i, (a * p i) ⊗ₜ[K] q i) = ∑ i, p i ⊗ₜ[K] (q i * a)) := by
  -- Install the Azumaya structure proved above for this central simple algebra.
  letI : IsAzumaya K A := isAzumaya_of_centralSimple K A
  exact exists_separabilityIdempotent_of_isAzumaya K A

/-- A zpd Azumaya algebra over a field is two-sided zpd. -/
theorem isTwoSidedZPDAlgebra_of_isAzumaya
    {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A] [IsAzumaya K A]
    (hzpd : Zpd.IsZPDAlgebra (K := K) (A := A)) :
    Zpd.IsTwoSidedZPDAlgebra (K := K) (A := A) := by
  -- Use the finite idempotent just constructed in the existing general criterion.
  obtain ⟨ι, hι, p, q, hmul, htwist⟩ := exists_separabilityIdempotent_of_isAzumaya K A
  letI : Fintype ι := hι
  exact Zpd.SplitSimpleAux.isTwoSidedZPDAlgebra_of_separabilityIdempotent
    hzpd p q hmul htwist

end AzumayaSep
end Zpd
