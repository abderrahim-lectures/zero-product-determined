import Research.Zpd.Dim8BlocksMain
import Research.Zpd.Dim8BlockInvariants

/-!
# Semisimple branches of Proposition `prop:blocks`

For an eight-dimensional unital algebra `A` whose semisimple quotient is
`M₂(F) × F⁴` (the `t = 4` stratum) or `M₂(F) × M₂(F)`, the Jacobson radical
vanishes, so the quotient map is an isomorphism and `A` is isomorphic to the
corresponding split semisimple model.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

namespace Zpd
namespace Dim8BlocksSemisimple

noncomputable section

open Zpd.Dim8BlocksFwd
open Zpd.Dim8BlocksMain

variable {F : Type u} [Field F]

/-- If the quotient by the Jacobson radical has the same dimension as the
algebra, the radical is zero. -/
lemma jacobson_eq_bot_of_quotient_finrank_eight
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hSdim : Module.finrank F (A ⧸ Ring.jacobson A) = 8) :
    Ring.jacobson A = ⊥ := by
  have h := finrank_jacobson_add_finrank_quotient (F := F) (A := A)
  rw [hSdim, hdim] at h
  have hJ0 : Module.finrank F (idealSubmoduleF (F := F) (Ring.jacobson A)) = 0 := by
    exact Nat.add_right_cancel (h.trans (Nat.zero_add 8).symm)
  apply eq_bot_iff.mpr
  intro z hz
  rw [Ideal.mem_bot]
  by_contra hz0
  have h1 := one_le_finrank_of_mem_ne_zero
    (W := idealSubmoduleF (F := F) (Ring.jacobson A)) hz hz0
  rw [hJ0] at h1
  norm_num at h1

/-- When the Jacobson radical is zero, `A` is isomorphic to its quotient. -/
lemma algEquiv_quotient_jacobson_of_eq_bot
    {A : Type u} [Ring A] [Algebra F A]
    (hJ : Ring.jacobson A = ⊥) :
    Nonempty (A ≃ₐ[F] (A ⧸ Ring.jacobson A)) := by
  classical
  let J : Ideal A := Ring.jacobson A
  have hJ' : J = ⊥ := hJ
  let q : A →ₐ[F] (A ⧸ J) := Ideal.Quotient.mkₐ F J
  have hqsurj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective F J
  have hqinj : Function.Injective q := by
    intro a b hab
    have hmem : a - b ∈ J := by
      have h0 : q (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      have hk : a - b ∈ RingHom.ker (q : A →+* (A ⧸ J)) := by
        rw [RingHom.mem_ker]
        exact h0
      rwa [Ideal.Quotient.mkₐ_ker F J] at hk
    rw [hJ'] at hmem
    have hsub : a - b = 0 := Ideal.mem_bot.mp hmem
    exact sub_eq_zero.mp hsub
  exact ⟨AlgEquiv.ofBijective q ⟨hqinj, hqsurj⟩⟩

/-- `t = 4` stratum from the quotient: if `A` has dimension `8` and
`A/J ≅ M₂(F) × F⁴` then `J = 0` and `A ≅ M₂(F) × F⁴`. -/
theorem t4_blockQuot_of_quotient
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hS : Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F] BlockQuot F 4)) :
    Nonempty (A ≃ₐ[F] BlockQuot F 4) := by
  obtain ⟨eS⟩ := hS
  have hSdim : Module.finrank F (A ⧸ Ring.jacobson A) = 8 := by
    rw [eS.toLinearEquiv.finrank_eq, finrank_blockQuot]
  have hJ : Ring.jacobson A = ⊥ :=
    jacobson_eq_bot_of_quotient_finrank_eight hdim hSdim
  obtain ⟨eAS⟩ := algEquiv_quotient_jacobson_of_eq_bot (F := F) (A := A) hJ
  exact ⟨eAS.trans eS⟩

/-- `t = 4` stratum from a split section of the quotient map. -/
theorem t4_blockQuot_of_section
    {A : Type u} [Ring A] [Algebra F A]
    (σ : BlockQuot F 4 →ₐ[F] A) (π : A →ₐ[F] BlockQuot F 4)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+* BlockQuot F 4) = Ring.jacobson A)
    (hdim : Module.finrank F A = 8) :
    Nonempty (A ≃ₐ[F] BlockQuot F 4) := by
  haveI : FiniteDimensional F A :=
    Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hπsurj : Function.Surjective π := fun b => ⟨σ b, hπσ b⟩
  let e1 : (A ⧸ RingHom.ker (π : A →+* BlockQuot F 4)) ≃ₐ[F] BlockQuot F 4 :=
    Ideal.quotientKerAlgEquivOfSurjective (f := π) hπsurj
  let e2 : (A ⧸ Ring.jacobson A) ≃ₐ[F]
      (A ⧸ RingHom.ker (π : A →+* BlockQuot F 4)) :=
    Ideal.quotientEquivAlgOfEq F hker.symm
  exact t4_blockQuot_of_quotient hdim ⟨e2.trans e1⟩

/-- `S ≅ M₂(F) × M₂(F)` stratum: `J = 0` and `A ≅ M₂(F) × M₂(F)`. -/
theorem matrix2_prod_matrix2_of_quotient
    {A : Type u} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 8)
    (hS : Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) :
    Nonempty (A ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨eS⟩ := hS
  have hSdim : Module.finrank F (A ⧸ Ring.jacobson A) = 8 := by
    rw [eS.toLinearEquiv.finrank_eq,
      Dim8BlockModels.finrank_matrix2_prod_matrix2]
  have hJ : Ring.jacobson A = ⊥ :=
    jacobson_eq_bot_of_quotient_finrank_eight hdim hSdim
  obtain ⟨eAS⟩ := algEquiv_quotient_jacobson_of_eq_bot (F := F) (A := A) hJ
  exact ⟨eAS.trans eS⟩

/-- `S ≅ M₂(F) × M₂(F)` stratum from a split section of the quotient map. -/
theorem matrix2_prod_matrix2_of_section
    {A : Type u} [Ring A] [Algebra F A]
    (σ : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F →ₐ[F] A)
    (π : A →ₐ[F] Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)
    (hπσ : ∀ b, π (σ b) = b)
    (hker : RingHom.ker (π : A →+*
        Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) =
      Ring.jacobson A)
    (hdim : Module.finrank F A = 8) :
    Nonempty (A ≃ₐ[F]
      Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) := by
  haveI : FiniteDimensional F A :=
    Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hπsurj : Function.Surjective π := fun b => ⟨σ b, hπσ b⟩
  let e1 : (A ⧸ RingHom.ker (π : A →+*
        Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) ≃ₐ[F]
      (Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) :=
    Ideal.quotientKerAlgEquivOfSurjective (f := π) hπsurj
  let e2 : (A ⧸ Ring.jacobson A) ≃ₐ[F]
      (A ⧸ RingHom.ker (π : A →+*
        Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F)) :=
    Ideal.quotientEquivAlgOfEq F hker.symm
  exact matrix2_prod_matrix2_of_quotient hdim ⟨e2.trans e1⟩

end

end Dim8BlocksSemisimple
end Zpd
