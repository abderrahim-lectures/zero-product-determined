import Research.Zpd.Dim8WedderburnMalcev
import Research.Zpd.Dim8SplitSimple

/-!
# Extending derivations through a separable algebra tower

The trivial square-zero extension of `A` is given the `K`-algebra structure
`k ↦ (k,d k)`. A section of its first projection, supplied by square-zero
lifting for a separability idempotent, has as second component an `F`-linear
derivation of `A` extending `d`.
-/

open scoped TensorProduct RightActions
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace SeparableDeriv

universe u v w

/-- A derivation of `K` extends to any nontrivial algebra `A` carrying a
separability idempotent over `K`. -/
theorem exists_derivation_extension_of_hasSeparabilityIdempotent
    {F : Type u} {K : Type v} {A : Type w}
    [Field F] [Field K] [Ring A] [Nontrivial A]
    [Algebra F K] [Algebra K A] [Algebra F A] [IsScalarTower F K A]
    (hsep : ZpdHoch.HasSeparabilityIdempotent K A)
    (d : K →ₗ[F] K) (hd : Zpd.SplitBB22.IsDerivation d) :
    ∃ δ : A →ₗ[F] A, Zpd.SplitBB22.IsDerivation δ ∧
      ∀ c : K, δ (algebraMap K A c) = algebraMap K A (d c) := by
  classical
  obtain ⟨n, p, q, hmul, htwist⟩ := hsep
  let B := TrivSqZeroExt A A
  -- The scalar pair `(k,d k)` in the trivial square-zero extension.
  let θ : K → B := fun c => (algebraMap K A c, algebraMap K A (d c))
  have hdF (c : F) : d (algebraMap F K c) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd.map_one_eq_zero, smul_zero]
  have hθ_one : θ 1 = 1 := by
    apply TrivSqZeroExt.ext
    · change algebraMap K A (1 : K) = 1
      exact map_one (algebraMap K A)
    · change algebraMap K A (d 1) = 0
      rw [hd.map_one_eq_zero, map_zero]
  have hθ_mul (a b : K) : θ (a * b) = θ a * θ b := by
    apply TrivSqZeroExt.ext
    · change algebraMap K A (a * b) = algebraMap K A a * algebraMap K A b
      exact map_mul (algebraMap K A) a b
    · change algebraMap K A (d (a * b)) =
        algebraMap K A a * algebraMap K A (d b) + algebraMap K A (d a) * algebraMap K A b
      rw [hd, map_add, map_mul, map_mul, add_comm]
  let θhom : K →+* B :=
    { toFun := θ
      map_one' := hθ_one
      map_mul' := hθ_mul
      map_zero' := by
        apply TrivSqZeroExt.ext
        · change algebraMap K A (0 : K) = 0
          exact map_zero (algebraMap K A)
        · change algebraMap K A (d 0) = 0
          rw [map_zero, map_zero]
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · change algebraMap K A (a + b) = algebraMap K A a + algebraMap K A b
          exact map_add (algebraMap K A) a b
        · change algebraMap K A (d (a + b)) = algebraMap K A (d a) + algebraMap K A (d b)
          rw [map_add, map_add] }
  -- Twist the `K`-algebra structure on `B` by `θhom`.
  letI : Algebra K B :=
    { smul := fun c x => θhom c * x
      algebraMap := θhom
      commutes' := by
        intro c x
        apply TrivSqZeroExt.ext
        · change algebraMap K A c * x.1 = x.1 * algebraMap K A c
          rw [Algebra.commutes]
        · change algebraMap K A c * x.2 + algebraMap K A (d c) * x.1 =
            x.1 * algebraMap K A (d c) + x.2 * algebraMap K A c
          rw [Algebra.commutes (d c) x.1, Algebra.commutes c x.2, add_comm]
      smul_def' := by
        intro c x
        rfl }
  -- The first projection is a `K`-algebra map for the twisted structure.
  let π : B →ₐ[K] A :=
    { toFun := fun x => x.1
      map_one' := rfl
      map_mul' := by intro x y; rfl
      map_zero' := rfl
      map_add' := by intro x y; rfl
      commutes' := by intro c; rfl }
  have hsurj : Function.Surjective π := by
    intro a
    exact ⟨(a, 0), rfl⟩
  have hsq : ∀ {x y : B}, x ∈ ZpdWM.kernel π → y ∈ ZpdWM.kernel π → x * y = 0 := by
    intro x y hx hy
    rw [TwoSidedIdeal.mem_ker] at hx hy
    change x.1 = 0 at hx
    change y.1 = 0 at hy
    apply TrivSqZeroExt.ext
    · change x.1 * y.1 = 0
      rw [hx, zero_mul]
    · change x.1 * y.2 + x.2 * y.1 = 0
      rw [hx, hy, zero_mul, mul_zero, add_zero]
  -- Square-zero lifting gives a section of the first projection.
  obtain ⟨σ, hσ⟩ := ZpdWM.exists_lift_of_squareZero π (AlgHom.id K A)
    hsurj hsq hmul htwist
  have hfst (a : A) : (σ a).1 = a := by
    have h := congrArg (fun g : A →ₐ[K] A => g a) hσ
    exact h
  -- Its second component is `F`-linear; the twist disappears on `F`-scalars.
  let δ : A →ₗ[F] A :=
    { toFun := fun a => (σ a).2
      map_add' := by
        intro a b
        rw [map_add]
        rfl
      map_smul' := by
        intro c a
        have hcomm := σ.commutes (algebraMap F K c)
        have h : σ (c • a) = θhom (algebraMap F K c) * σ a := by
          calc
            σ (c • a) = σ (algebraMap F A c * a) := by rw [Algebra.smul_def]
            _ = σ (algebraMap F A c) * σ a := map_mul σ (algebraMap F A c) a
            _ = θhom (algebraMap F K c) * σ a := by
              rw [IsScalarTower.algebraMap_apply F K A c, hcomm]
              rfl
        have hsnd := congrArg (fun z : B => z.2) h
        change (σ (c • a)).2 = c • (σ a).2
        rw [hsnd]
        change algebraMap K A (algebraMap F K c) * (σ a).2 +
          algebraMap K A (d (algebraMap F K c)) * (σ a).1 = c • (σ a).2
        rw [hdF, map_zero, zero_mul, add_zero, ← IsScalarTower.algebraMap_apply F K A,
          Algebra.smul_def] }
  have hδ : Zpd.SplitBB22.IsDerivation δ := by
    intro x y
    change (σ (x * y)).2 = (σ x).2 * y + x * (σ y).2
    rw [map_mul]
    change (σ x).1 * (σ y).2 + (σ x).2 * (σ y).1 =
      (σ x).2 * y + x * (σ y).2
    rw [hfst, hfst, add_comm]
  refine ⟨δ, hδ, ?_⟩
  intro c
  have h := σ.commutes c
  change (σ (algebraMap K A c)).2 = algebraMap K A (d c)
  rw [h]
  rfl

end SeparableDeriv
end Zpd
