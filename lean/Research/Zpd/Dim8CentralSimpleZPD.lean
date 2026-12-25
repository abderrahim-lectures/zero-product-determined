import Research.Zpd.Dim8AzumayaSeparable
import Research.Zpd.Dim8SeparableTower
import Research.Zpd.Dim8DerivationExtension
import TauCeti.Algebra.CentralSimple.ReducedTrace

/-!
# The simple-separable theorem for matrix algebras over division algebras

For `n ≥ 2`, `M_n(D)` is two-sided zpd over `F` exactly when the center of `D`
is separable over `F`. More generally, a zpd central simple `K`-algebra in a
tower `A/K/F` is two-sided zpd over `F` exactly when `K/F` is separable.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace CentralSimpleZPD

universe u v w

/-- A square-zero element of a finite-dimensional central simple algebra has
reduced trace zero. Split over a separable closure and use matrix trace. -/
theorem reducedTrace_eq_zero_of_sq_eq_zero
    {K : Type v} {A : Type w} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    {a : A} (ha : a * a = 0) :
    TauCeti.Algebra.reducedTrace K A a = 0 := by
  classical
  let L := SeparableClosure K
  let e := (TauCeti.Algebra.isSplittingField_of_isSepClosed K A L).nonempty_algEquiv_matrix_deg.some
  apply (algebraMap K L).injective
  rw [TauCeti.Algebra.algebraMap_reducedTrace e, map_zero]
  have hs : (e (1 ⊗ₜ[K] a)) * (e (1 ⊗ₜ[K] a)) = 0 := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ha,
      TensorProduct.tmul_zero, map_zero]
  exact Zpd.SplitBB22.matrix_trace_eq_zero_of_sq_eq_zero _ hs

/-- A zpd central simple algebra over `K` is two-sided zpd over `F` exactly
when the intermediate field `K/F` is separable. -/
theorem isTwoSidedZPDAlgebra_iff_isSeparable
    {F : Type u} {K : Type v} {A : Type w}
    [Field F] [Field K] [Ring A]
    [Algebra F K] [Algebra K A] [Algebra F A] [IsScalarTower F K A]
    [FiniteDimensional F K] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A]
    (hzpd : Zpd.IsZPDAlgebra (K := F) (A := A)) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) ↔ Algebra.IsSeparable F K := by
  classical
  constructor
  · intro h2
    by_contra hns
    obtain ⟨d, hd, x, hx⟩ := Zpd.SplitBB22.exists_nonzero_derivation_of_not_isSeparable
      (F := F) hns
    have hsep : ZpdHoch.HasSeparabilityIdempotent K A := by
      obtain ⟨ι, hι, p, q, hmul, htwist⟩ :=
        Zpd.AzumayaSep.exists_separabilityIdempotent_of_centralSimple K A
      letI : Fintype ι := hι
      exact Zpd.SeparableTower.hasSeparabilityIdempotent_of_finite p q hmul htwist
    obtain ⟨δ, hδ, hcenter⟩ :=
      Zpd.SeparableDeriv.exists_derivation_extension_of_hasSeparabilityIdempotent hsep d hd
    let t : A →ₗ[K] K := TauCeti.Algebra.reducedTrace K A
    have hle : Zpd.SplitBB22.squareZeroSpan F A ≤ LinearMap.ker (t.restrictScalars F) := by
      rw [Zpd.SplitBB22.squareZeroSpan, Submodule.span_le]
      intro a ha
      change t a = 0
      exact reducedTrace_eq_zero_of_sq_eq_zero ha
    have hzero (a : A) : t (δ a) = 0 := by
      have hm := Zpd.SplitBB22.derivation_mem_squareZeroSpan_of_isTwoSidedZPD h2 hδ a
      exact hle hm
    obtain ⟨z, hz⟩ : ∃ z : A, t z ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : (1 : A) = 0 := by
        apply TauCeti.Algebra.eq_zero_of_forall_reducedTrace_mul_eq_zero (K := K) (A := A)
        intro b
        change t (1 * b) = 0
        rw [one_mul]
        exact h b
      exact one_ne_zero h1
    let c : A := algebraMap K A x
    have hprod : t (δ (c * z)) = d x * t z + x * t (δ z) := by
      rw [hδ, map_add, hcenter, ← Algebra.smul_def, ← Algebra.smul_def,
        map_smul, map_smul]
      simp only [smul_eq_mul]
    rw [hzero (c * z), hzero z, mul_zero, add_zero] at hprod
    exact (mul_ne_zero hx hz) hprod.symm
  · intro hsepK
    letI : Algebra.IsSeparable F K := hsepK
    have hsep : ZpdHoch.HasSeparabilityIdempotent K A := by
      obtain ⟨ι, hι, p, q, hmul, htwist⟩ :=
        Zpd.AzumayaSep.exists_separabilityIdempotent_of_centralSimple K A
      letI : Fintype ι := hι
      exact Zpd.SeparableTower.hasSeparabilityIdempotent_of_finite p q hmul htwist
    exact Zpd.SeparableTower.isTwoSidedZPDAlgebra_of_tower hzpd hsep

/-- **Simple-separable theorem for `M_n(D)`:** for `n ≥ 2`, the matrix algebra
is two-sided zpd over `F` exactly when the center of `D` is separable over `F`. -/
theorem matrix_isTwoSidedZPDAlgebra_iff_center_isSeparable
    {F : Type u} {D : Type v} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] {n : ℕ} (hn : 2 ≤ n) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := Matrix (Fin n) (Fin n) D) ↔
      Algebra.IsSeparable F (Subalgebra.center F D) := by
  classical
  let K : Type v := Subalgebra.center F D
  let A : Type _ := Matrix (Fin n) (Fin n) D
  letI : Algebra K D :=
    { smul := fun z x => (z : D) * x
      algebraMap := (Subalgebra.center F D).val.toRingHom
      commutes' := by
        intro z x
        exact (Subalgebra.mem_center_iff.mp z.2 x).symm
      smul_def' := by
        intro z x
        rfl }
  letI : IsScalarTower F K D := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rfl
  letI : FiniteDimensional K D := Module.Finite.of_restrictScalars_finite F K D
  have hcentral : Algebra.IsCentral K D := by
    refine ⟨fun x hx => ?_⟩
    rw [Algebra.mem_bot]
    have hx' : x ∈ Subalgebra.center F D := by
      rw [Subalgebra.mem_center_iff]
      intro b
      exact (Subalgebra.mem_center_iff.mp hx) b
    exact ⟨⟨x, hx'⟩, rfl⟩
  letI : Algebra.IsCentral K D := hcentral
  letI : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩⟩
  letI : Algebra.IsCentral K A := Algebra.IsCentral.matrix K D (Fin n)
  letI : IsScalarTower F K A := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rfl
  have hzpd : Zpd.IsZPDAlgebra (K := F) (A := A) :=
    Zpd.isZPD_of_generatedByIdempotents
      (Zpd.Zad.matrix_generatedByIdempotents_division (K := F) (D := D) hn)
  exact isTwoSidedZPDAlgebra_iff_isSeparable hzpd

end CentralSimpleZPD
end Zpd
