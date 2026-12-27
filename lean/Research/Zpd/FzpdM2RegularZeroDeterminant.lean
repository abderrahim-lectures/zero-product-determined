import Research.Zpd.FzpdM2Statements
import Research.Zpd.FzpdBaseChange

/-!
# The contraction determinant at a regular zero

This module proves that the four contractions have nonzero determinant at a regular zero.
-/
namespace Zpd.FzpdM2.RegularZero

open scoped BigOperators

/-- The matrix whose columns are the row-major coordinates of the four single
contractions at a candidate regular zero. -/
noncomputable def contractionMatrix {K : Type*} [Field K] (α : P4c K)
    (a : Fin 4 → M2 K) : Matrix (Fin 4) (Fin 4) K :=
  fun r s => coord4 (eval4 α (Function.update a s (I2 K))) r

/-- A regular zero has nonsingular contraction matrix. Regularity makes the
coordinate map of the four contractions bijective because `M₂` has dimension
four; the determinant is the determinant of that coordinate map. -/
theorem det_contractionMatrix_ne_zero {K : Type*} [Field K] (α : P4c K)
    (a : Fin 4 → M2 K) (ha : IsRegularZero4 α a) :
    (contractionMatrix α a).det ≠ 0 := by
  let v : Fin 4 → M2 K := fun s => eval4 α (Function.update a s (I2 K))
  let L₀ : (Fin 4 → K) →ₗ[K] M2 K := (Pi.basisFun K (Fin 4)).constr K v
  let L : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    (Zpd.M2Paper.matEquiv4 K).toLinearMap.comp L₀
  have hv : LinearIndependent K v := ha.2
  have hL₀ (s : Fin 4) : L₀ ((Pi.basisFun K (Fin 4)) s) = v s :=
    (Pi.basisFun K (Fin 4)).constr_basis K v s
  have hL₀single (s : Fin 4) : L₀ (Pi.single s 1) = v s := by
    rw [← Pi.basisFun_apply K (Fin 4) s]
    exact hL₀ s
  have hsp : Submodule.span K (Set.range v) = ⊤ := by
    apply hv.span_eq_top_of_card_eq_finrank
    rw [Fintype.card_fin, finrank_M2]
  have hfun : (L₀ ∘ (Pi.basisFun K (Fin 4) : Fin 4 → (Fin 4 → K))) = v := by
    funext s
    exact hL₀ s
  have hbij₀ : Function.Bijective L₀ := by
    apply LinearMap.bijective_of_linearIndependent_of_span_eq_top
      (Pi.basisFun K (Fin 4)).span_eq
    · rw [hfun]
      exact hv
    · rw [hfun]
      exact hsp
  have hbij : Function.Bijective L := by
    have hcomp := (Zpd.M2Paper.matEquiv4 K).bijective.comp hbij₀
    change Function.Bijective (fun x => (Zpd.M2Paper.matEquiv4 K) (L₀ x))
    exact hcomp
  have hmat : LinearMap.toMatrix' L = contractionMatrix α a := by
    apply Matrix.ext
    intro r s
    rw [LinearMap.toMatrix'_apply]
    change (Zpd.M2Paper.matEquiv4 K) (L₀ (Pi.single s 1)) r = coord4 (v s) r
    rw [hL₀single]
    fin_cases r <;> rfl
  have hdet : @IsUnit K CommRing.toCommSemiring.toMonoid
      (LinearMap.toMatrix' L).det := by
    have h := LinearEquiv.isUnit_det (LinearEquiv.ofBijective L hbij)
      (Pi.basisFun K (Fin 4)) (Pi.basisFun K (Fin 4))
    have hmat' : LinearMap.toMatrix' (LinearEquiv.ofBijective L hbij) =
        LinearMap.toMatrix' L := by
      apply Matrix.ext
      intro r s
      rfl
    rw [← hmat']
    simpa only [LinearMap.toMatrix_eq_toMatrix'] using h
  rw [hmat] at hdet
  exact hdet.ne_zero

universe u

/-- The positivity corollary, with its two precise inputs: the regular-zero
core theorem and the core reduction. No unproved hypothesis is hidden in the
statement of this implication. -/
theorem regular_zero_positive_of_main_and_core
    (hregular : Statement_deg4_regular_zero.{u})
    (hcore : Statement_core_reduction.{u}) :
    Statement_deg4_regular_zero_positive.{u} := by
  intro K _ _ α hsum hzero
  obtain ⟨a, ha⟩ := hzero
  exact (hcore K α hsum).mpr (hregular K α ⟨a, ha⟩)

#print axioms contractionMatrix
#print axioms det_contractionMatrix_ne_zero
#print axioms regular_zero_positive_of_main_and_core

end Zpd.FzpdM2.RegularZero
