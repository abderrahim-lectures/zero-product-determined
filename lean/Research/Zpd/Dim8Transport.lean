import Research.Zpd.Dim8NonSplit

/-!
# Transport, duality and closure properties for zpd notions

This file proves foundational closure/transport facts for the zpd predicates
of `Research.Zpd.Foundation` and the paper-specific two-sided notions of
`Research.Zpd.Dim8NonSplit`:

* `isZPD_congr_linearEquiv`, `isZPDAlgebra_congr_algEquiv`,
  `isTwoSidedZPDAlgebra_congr_algEquiv`: zpd (resp. two-sided zpd) is invariant
  under a linear equivalence intertwining the multiplications (resp. under an
  `F`-algebra equivalence).
* `isZPD_flip_iff`, `isZPDAlgebra_opp`, `isTwoSidedZPDAlgebra_opp`: zpd and
  two-sided zpd are invariant under passing to the opposite algebra.
* `isZPDAlgebra_of_isTwoSidedZPDAlgebra`: a unital two-sided zpd algebra is
  zpd (Bajuk--Bresar, Proposition 2.1), and
  `isZLPDAlgebra_of_isTwoSidedZPDAlgebra` (same proposition, zLpd half).
* `isTwoSidedZPDAlgebra_iff_sub_mul_one`: the equivalent formulation (2.2) of
  Bajuk--Bresar: `φ(x,y) - φ(xy,1) = τ([x,y])`.
* `isZPDAlgebra_prod_iff`: `A × B` is zpd iff both `A` and `B` are zpd.
* `finrank_W0_algEquiv`, `finrank_ker_TA_algEquiv`, `delta_algEquiv`: the
  defect `δ(A) = dim ker T_A - dim W_0(A)` depends only on the isomorphism
  class of the `F`-algebra; `delta_opp` shows `δ(Aᵐᵒᵖ) = δ(A)`;
  `isTwoSidedZPDAlgebra_iff_delta_eq_zero` identifies two-sided zpd with
  `δ(A) = 0` in finite dimension; `isZeroProductBalanced_of_isTwoSidedZPDAlgebra`
  derives zero-product balancedness.

All proofs are self-contained and use only `propext`, `Classical.choice` and
`Quot.sound`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace Dim8Aux

universe u v

/-! ## Transport of `IsZPD` along linear equivalences -/

section LinearEquivTransport

variable {K : Type u} [Field K]
variable {M N : Type v}
  [NonUnitalNonAssocRing M] [Module K M] [IsScalarTower K M M] [SMulCommClass K M M]
  [NonUnitalNonAssocRing N] [Module K N] [IsScalarTower K N N] [SMulCommClass K N N]

/-- A linear equivalence `e : M ≃ₗ[K] N` intertwining two bilinear multiplications
`μ` and `ν` transports zero product determination. -/
theorem isZPD_of_linearEquiv_intertwine (e : M ≃ₗ[K] N)
    {μ : M →ₗ[K] M →ₗ[K] M} {ν : N →ₗ[K] N →ₗ[K] N}
    (he : ∀ x y : M, e (μ x y) = ν (e x) (e y))
    (h : IsZPD μ) : IsZPD ν := by
  -- Pull a bilinear form on `N` back to `M` along `e`.
  intro φ' hφ'
  let φ : M →ₗ[K] M →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y => φ' (e x) (e y))
      (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro x y₁ y₂; simp only [map_add])
      (by intro c x y; simp only [map_smul, smul_eq_mul])
  -- The pulled-back form vanishes on zero products because `e` intertwines `μ`.
  have hφzero : ∀ x y : M, μ x y = 0 → φ x y = 0 := by
    intro x y hxy
    have h1 : ν (e x) (e y) = 0 := by
      rw [← he x y, hxy, map_zero]
    exact hφ' (e x) (e y) h1
  -- Apply zpd of `μ` to obtain a functional on the image of `μ`.
  obtain ⟨τ, hτ⟩ := h φ hφzero
  refine ⟨τ.comp e.symm.toLinearMap, ?_⟩
  intro x' y'
  have hx : e (e.symm x') = x' := e.apply_symm_apply x'
  have hy : e (e.symm y') = y' := e.apply_symm_apply y'
  have hval : φ (e.symm x') (e.symm y') = φ' x' y' := by
    simp only [φ, LinearMap.mk₂_apply, hx, hy]
  have heq : e.symm (ν x' y') = μ (e.symm x') (e.symm y') := by
    have h := he (e.symm x') (e.symm y')
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    rw [← h, e.symm_apply_apply]
  change φ' x' y' = τ (e.symm (ν x' y'))
  calc φ' x' y' = φ (e.symm x') (e.symm y') := hval.symm
    _ = τ (μ (e.symm x') (e.symm y')) := hτ (e.symm x') (e.symm y')
    _ = τ (e.symm (ν x' y')) := by rw [heq]

/-- Equivalence version of `isZPD_of_linearEquiv_intertwine`. -/
theorem isZPD_congr_linearEquiv (e : M ≃ₗ[K] N)
    {μ : M →ₗ[K] M →ₗ[K] M} {ν : N →ₗ[K] N →ₗ[K] N}
    (he : ∀ x y : M, e (μ x y) = ν (e x) (e y)) :
    IsZPD μ ↔ IsZPD ν := by
  constructor
  · exact isZPD_of_linearEquiv_intertwine e he
  · -- The inverse equivalence intertwines the multiplications in the other direction.
    apply isZPD_of_linearEquiv_intertwine e.symm
    intro x' y'
    have h := he (e.symm x') (e.symm y')
    simp only [e.apply_symm_apply] at h
    rw [← h, e.symm_apply_apply]

end LinearEquivTransport

/-! ## Transport along algebra equivalences -/

section AlgEquivTransport

variable {F : Type u} [Field F] {A B : Type v} [Ring A] [Algebra F A]
  [Ring B] [Algebra F B]

/-- Zero product determination of a unital algebra is invariant under an
`F`-algebra equivalence. -/
theorem isZPDAlgebra_congr_algEquiv_core (e : A ≃ₐ[F] B)
    (h : IsZPDAlgebra (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := B) := by
  -- The algebra equivalence detects the multiplication bilinear maps.
  exact isZPD_of_linearEquiv_intertwine e.toLinearEquiv
    (fun x y => map_mul e x y) h

/-- Zero product determination of a unital algebra is invariant under an
`F`-algebra equivalence (equivalence form). -/
theorem isZPDAlgebra_congr_algEquiv (e : A ≃ₐ[F] B) :
    IsZPDAlgebra (K := F) (A := A) ↔ IsZPDAlgebra (K := F) (A := B) :=
  ⟨isZPDAlgebra_congr_algEquiv_core e, fun h => isZPDAlgebra_congr_algEquiv_core e.symm h⟩

/-- Two-sided zero product determination is invariant under an `F`-algebra
equivalence. -/
theorem isTwoSidedZPDAlgebra_of_algEquiv (e : A ≃ₐ[F] B)
    (h : IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    IsTwoSidedZPDAlgebra (K := F) (A := B) := by
  intro φ hφ
  -- Pull the bilinear form `φ` on `B` back to `A` along `e`.
  let φA : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φ (e x) (e y))
      (by intro x₁ x₂ y; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (by intro x y₁ y₂; simp only [map_add])
      (by intro c x y; simp only [map_smul, smul_eq_mul])
  -- It vanishes on two-sided zero pairs because `e` preserves products.
  have hφA : ∀ x y : A, x * y = 0 → y * x = 0 → φA x y = 0 := by
    intro x y hxy hyx
    refine hφ (e x) (e y) ?_ ?_
    · rw [← map_mul, hxy, map_zero]
    · rw [← map_mul, hyx, map_zero]
  obtain ⟨τ1, τ2, hτ⟩ := h φA hφA
  -- Transport the two functionals back along `e.symm`.
  refine ⟨τ1.comp e.symm.toLinearMap, τ2.comp e.symm.toLinearMap, ?_⟩
  intro x' y'
  have hx : e (e.symm x') = x' := e.apply_symm_apply x'
  have hy : e (e.symm y') = y' := e.apply_symm_apply y'
  have hval : φA (e.symm x') (e.symm y') = φ x' y' := by
    simp only [φA, LinearMap.mk₂_apply, hx, hy]
  have hmul1 : e.symm (x' * y') = e.symm x' * e.symm y' := map_mul e.symm x' y'
  have hmul2 : e.symm (y' * x') = e.symm y' * e.symm x' := map_mul e.symm y' x'
  have hstep := hτ (e.symm x') (e.symm y')
  rw [hval] at hstep
  change φ x' y' = τ1 (e.symm (x' * y')) + τ2 (e.symm (y' * x'))
  rw [hmul1, hmul2]
  exact hstep

/-- Two-sided zero product determination is invariant under an `F`-algebra
equivalence (equivalence form). -/
theorem isTwoSidedZPDAlgebra_congr_algEquiv (e : A ≃ₐ[F] B) :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔
      IsTwoSidedZPDAlgebra (K := F) (A := B) :=
  ⟨isTwoSidedZPDAlgebra_of_algEquiv e,
    fun h => isTwoSidedZPDAlgebra_of_algEquiv e.symm h⟩

end AlgEquivTransport

/-! ## Flipping the arguments of a bilinear multiplication -/

section Flip

variable {K : Type u} [Field K] {A : Type v} [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- If the flipped multiplication of `μ` is zpd, then `μ` is zpd. -/
theorem isZPD_of_isZPD_flip (μ : A →ₗ[K] A →ₗ[K] A) (h : IsZPD μ.flip) : IsZPD μ := by
  intro φ hφ
  -- Exchange the two arguments of `φ`.
  let ψ : A →ₗ[K] A →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y => φ y x)
      (by intro x₁ x₂ y; simp only [map_add])
      (by intro c x y; simp only [map_smul, smul_eq_mul])
      (by intro x y₁ y₂; simp only [map_add, LinearMap.add_apply])
      (by intro c x y; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
  have hψ : ∀ x y : A, μ.flip x y = 0 → ψ x y = 0 := by
    intro x y hxy
    exact hφ y x hxy
  obtain ⟨τ, hτ⟩ := h ψ hψ
  refine ⟨τ, ?_⟩
  intro x y
  have hxy := hτ y x
  have hflip : μ.flip y x = μ x y := by
    simp only [LinearMap.flip_apply]
  rw [hflip] at hxy
  calc φ x y = ψ y x := rfl
    _ = τ (μ x y) := hxy

/-- `IsZPD μ` is invariant under flipping the arguments. -/
theorem isZPD_flip_iff (μ : A →ₗ[K] A →ₗ[K] A) : IsZPD μ.flip ↔ IsZPD μ := by
  constructor
  · exact isZPD_of_isZPD_flip μ
  · intro h
    -- Apply the previous direction to `μ.flip`, whose flip is `μ`.
    have hflip : μ.flip.flip = μ := by
      ext x y
      simp only [LinearMap.flip_apply]
    rw [← hflip]
    exact isZPD_of_isZPD_flip μ.flip h

end Flip

/-! ## The opposite algebra -/

section Opposite

variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]

/-- The linear equivalence `A ≃ Aᵐᵒᵖ` given by `a ↦ op a`. -/
def opEquivLinear : A ≃ₗ[K] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop

@[simp]
lemma opEquivLinear_apply (a : A) : opEquivLinear (K := K) a = MulOpposite.op a := rfl

@[simp]
lemma opEquivLinear_symm_apply (a : Aᵐᵒᵖ) :
    (opEquivLinear (K := K)).symm a = MulOpposite.unop a := rfl

/-- On `Aᵐᵒᵖ` the multiplication is the flipped multiplication of `A` under
`opEquivLinear`. -/
lemma opEquivLinear_symm_mul (x y : Aᵐᵒᵖ) :
    (opEquivLinear (K := K)).symm (x * y) =
      (opEquivLinear (K := K)).symm y * (opEquivLinear (K := K)).symm x := by
  obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
  exact MulOpposite.unop_mul (MulOpposite.op a) (MulOpposite.op b)

/-- Zero product determination is invariant under passing to the opposite
algebra. -/
theorem isZPDAlgebra_opp :
    IsZPDAlgebra (K := K) (A := Aᵐᵒᵖ) ↔ IsZPDAlgebra (K := K) (A := A) := by
  -- First identify zpd on `Aᵐᵒᵖ` with zpd for the flipped multiplication on `A`.
  have h1 : IsZPDAlgebra (K := K) (A := Aᵐᵒᵖ) ↔
      IsZPD ((mulBilin (K := K) (A := A)).flip) := by
    refine isZPD_congr_linearEquiv (K := K) (M := Aᵐᵒᵖ) (N := A)
      (opEquivLinear (K := K)).symm (μ := mulBilin (K := K) (A := Aᵐᵒᵖ))
      (ν := (mulBilin (K := K) (A := A)).flip) ?_
    intro x y
    -- `e (x * y) = e y * e x` by `opEquivLinear_symm_mul`.
    have h := opEquivLinear_symm_mul (K := K) x y
    rw [show (mulBilin (K := K) (A := Aᵐᵒᵖ)) x y = x * y from rfl, h]
    simp only [LinearMap.flip_apply]
    rfl
  -- Then flip the arguments.
  have h2 : IsZPD ((mulBilin (K := K) (A := A)).flip) ↔
      IsZPD (mulBilin (K := K) (A := A)) :=
    isZPD_flip_iff (mulBilin (K := K) (A := A))
  exact h1.trans h2

/-- Pull a bilinear form on `Aᵐᵒᵖ` back to `A` (without exchanging arguments):
`(x,y) ↦ φ (op x) (op y)`. -/
def formOppToAlg (φ : Aᵐᵒᵖ →ₗ[K] Aᵐᵒᵖ →ₗ[K] K) : A →ₗ[K] A →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => φ (MulOpposite.op x) (MulOpposite.op y))
    (by intro x₁ x₂ y
        simp only [MulOpposite.op_add, map_add, LinearMap.add_apply])
    (by intro c x y
        simp only [MulOpposite.op_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
    (by intro x y₁ y₂
        simp only [MulOpposite.op_add, map_add])
    (by intro c x y
        simp only [MulOpposite.op_smul, map_smul, smul_eq_mul])

@[simp]
lemma formOppToAlg_apply (φ : Aᵐᵒᵖ →ₗ[K] Aᵐᵒᵖ →ₗ[K] K) (a b : A) :
    formOppToAlg φ a b = φ (MulOpposite.op a) (MulOpposite.op b) := by
  simp only [formOppToAlg, LinearMap.mk₂_apply]

/-- Transport a bilinear form on `A` to `Aᵐᵒᵖ`, exchanging the arguments:
`(x,y) ↦ φ (unop y) (unop x)`. -/
def formAlgToOppSwap (φ : A →ₗ[K] A →ₗ[K] K) : Aᵐᵒᵖ →ₗ[K] Aᵐᵒᵖ →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => φ (MulOpposite.unop y) (MulOpposite.unop x))
    (by intro x₁ x₂ y
        simp only [MulOpposite.unop_add, map_add])
    (by intro c x y
        simp only [MulOpposite.unop_smul, map_smul, smul_eq_mul])
    (by intro x y₁ y₂
        simp only [MulOpposite.unop_add, map_add, LinearMap.add_apply])
    (by intro c x y
        simp only [MulOpposite.unop_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])

@[simp]
lemma formAlgToOppSwap_apply (φ : A →ₗ[K] A →ₗ[K] K) (x y : Aᵐᵒᵖ) :
    formAlgToOppSwap φ x y = φ (MulOpposite.unop y) (MulOpposite.unop x) := by
  simp only [formAlgToOppSwap, LinearMap.mk₂_apply]

/-- Two-sided zero product determination is invariant under passing to the
opposite algebra. -/
theorem isTwoSidedZPDAlgebra_opp :
    IsTwoSidedZPDAlgebra (K := K) (A := Aᵐᵒᵖ) ↔
      IsTwoSidedZPDAlgebra (K := K) (A := A) := by
  constructor
  · intro h φ hφ
    -- Exchange the two arguments and view the form on `Aᵐᵒᵖ`.
    let φ' : Aᵐᵒᵖ →ₗ[K] Aᵐᵒᵖ →ₗ[K] K := formAlgToOppSwap φ
    have hφ' : ∀ x y : Aᵐᵒᵖ, x * y = 0 → y * x = 0 → φ' x y = 0 := by
      intro x y hxy hyx
      -- Write `x = op a`, `y = op b`; then `x * y = op (b * a)` and `y * x = op (a * b)`.
      have hunop : ∀ w : Aᵐᵒᵖ, w = 0 → MulOpposite.unop w = 0 := by
        intro w hw
        rw [hw, MulOpposite.unop_zero]
      have hba : MulOpposite.unop y * MulOpposite.unop x = 0 := by
        have h := congrArg MulOpposite.unop hxy
        rwa [MulOpposite.unop_mul, MulOpposite.unop_zero] at h
      have hab : MulOpposite.unop x * MulOpposite.unop y = 0 := by
        have h := congrArg MulOpposite.unop hyx
        rwa [MulOpposite.unop_mul, MulOpposite.unop_zero] at h
      have hgoal : φ (MulOpposite.unop y) (MulOpposite.unop x) = 0 :=
        hφ (MulOpposite.unop y) (MulOpposite.unop x) hba hab
      have hval : φ' x y = φ (MulOpposite.unop y) (MulOpposite.unop x) :=
        formAlgToOppSwap_apply φ x y
      rw [hval]
      exact hgoal
    obtain ⟨τ1, τ2, hτ⟩ := h φ' hφ'
    refine ⟨τ1.comp (opEquivLinear (K := K)).toLinearMap,
      τ2.comp (opEquivLinear (K := K)).toLinearMap, ?_⟩
    intro a b
    -- Evaluate `hτ` at `op b` and `op a`.
    have hstep := hτ (MulOpposite.op b) (MulOpposite.op a)
    have hmul1 : (MulOpposite.op b) * (MulOpposite.op a) = MulOpposite.op (a * b) :=
      MulOpposite.op_mul a b
    have hmul2 : (MulOpposite.op a) * (MulOpposite.op b) = MulOpposite.op (b * a) :=
      MulOpposite.op_mul b a
    rw [hmul1, hmul2] at hstep
    have hval : φ' (MulOpposite.op b) (MulOpposite.op a) = φ a b := by
      simp only [φ', formAlgToOppSwap_apply, MulOpposite.unop_op]
    rw [hval] at hstep
    exact hstep
  · intro h φ hφ
    -- Transport the form on `Aᵐᵒᵖ` to `A` by applying `op` to both arguments.
    let φ' : A →ₗ[K] A →ₗ[K] K := formOppToAlg φ
    have hφ' : ∀ x y : A, x * y = 0 → y * x = 0 → φ' x y = 0 := by
      intro x y hxy hyx
      -- `op x * op y = op (y * x)` and `op y * op x = op (x * y)`.
      have h1 : MulOpposite.op x * MulOpposite.op y = 0 := by
        rw [← MulOpposite.op_mul y x, hyx, MulOpposite.op_zero]
      have h2 : MulOpposite.op y * MulOpposite.op x = 0 := by
        rw [← MulOpposite.op_mul x y, hxy, MulOpposite.op_zero]
      have hgoal : φ (MulOpposite.op x) (MulOpposite.op y) = 0 :=
        hφ (MulOpposite.op x) (MulOpposite.op y) h1 h2
      simpa only [φ', formOppToAlg_apply] using hgoal
    obtain ⟨τ1, τ2, hτ⟩ := h φ' hφ'
    refine ⟨τ2.comp (opEquivLinear (K := K)).symm.toLinearMap,
      τ1.comp (opEquivLinear (K := K)).symm.toLinearMap, ?_⟩
    intro x y
    -- Write `x = op a`, `y = op b` and evaluate `hτ` at `a` and `b`.
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective y
    have hstep := hτ a b
    have hval : φ' a b = φ (MulOpposite.op a) (MulOpposite.op b) := rfl
    rw [hval] at hstep
    have hone : MulOpposite.unop (MulOpposite.op a * MulOpposite.op b) = b * a := by
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]
    have htwo : MulOpposite.unop (MulOpposite.op b * MulOpposite.op a) = a * b := by
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]
    change φ (MulOpposite.op a) (MulOpposite.op b) =
      τ2 (MulOpposite.unop (MulOpposite.op a * MulOpposite.op b)) +
        τ1 (MulOpposite.unop (MulOpposite.op b * MulOpposite.op a))
    rw [hone, htwo]
    rw [hstep]
    exact add_comm (τ1 (a * b)) (τ2 (b * a))

end Opposite


/-! ## A two-sided zpd algebra is zpd (Bajuk--Bresar, Proposition 2.1) -/

section TwoSidedImpliesZPD

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- `W_0(A)` is contained in `Z_2(A)`, because two-sided zero pairs are zero
products. -/
lemma W0_le_Z2Algebra : ZpdPaper.W0 F A ≤ Z2Algebra (K := F) (A := A) := by
  rw [ZpdPaper.W0, Z2TwoSided, Submodule.span_le]
  rintro t ⟨x, y, hxy, -, rfl⟩
  have hxy' : x * y = 0 := hxy
  exact tmul_mem_Z2 (μ := mulBilin (K := F) (A := A)) hxy'

/-- Right multiplication of the second tensor factor by a fixed element. -/
def tensorMulRight (z : A) : A ⊗[F] A →ₗ[F] A ⊗[F] A :=
  TensorProduct.map LinearMap.id (LinearMap.mulRight F z)

@[simp]
lemma tensorMulRight_tmul (z x y : A) :
    tensorMulRight (F := F) z (x ⊗ₜ[F] y) = x ⊗ₜ[F] (y * z) := by
  simp only [tensorMulRight, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.mulRight_apply]

/-- `Z_2(A)` is stable under right multiplication of the second tensor factor. -/
lemma tensorMulRight_mem_Z2Algebra {z : A} {t : A ⊗[F] A}
    (ht : t ∈ Z2Algebra (K := F) (A := A)) :
    tensorMulRight (F := F) z t ∈ Z2Algebra (K := F) (A := A) := by
  have hle : Z2Algebra (K := F) (A := A) ≤
      Submodule.comap (tensorMulRight (F := F) z) (Z2Algebra (K := F) (A := A)) := by
    rw [Z2Algebra, Z2, Submodule.span_le]
    rintro t ⟨x, y, hxy, rfl⟩
    change tensorMulRight (F := F) z (x ⊗ₜ[F] y) ∈ Z2Algebra (K := F) (A := A)
    rw [tensorMulRight_tmul]
    have hxy' : x * y = 0 := hxy
    have hx : x * (y * z) = 0 := by
      rw [← mul_assoc, hxy', zero_mul]
    exact tmul_mem_Z2 (μ := mulBilin (K := F) (A := A)) hx
  exact hle ht

/-- For a two-sided zpd algebra, `1 ⊗ y - y ⊗ 1 ∈ Z_2(A)`. -/
lemma one_tmul_sub_tmul_one_mem (h2 : IsTwoSidedZPDAlgebra (K := F) (A := A)) (y : A) :
    (1 : A) ⊗ₜ[F] y - y ⊗ₜ[F] (1 : A) ∈ Z2Algebra (K := F) (A := A) := by
  -- `T_A (1 ⊗ y - y ⊗ 1) = 0`.
  have hker : (1 : A) ⊗ₜ[F] y - y ⊗ₜ[F] (1 : A) ∈
      LinearMap.ker (ZpdPaper.TA F A) := by
    rw [LinearMap.mem_ker, map_sub, ZpdPaper.TA_tmul, ZpdPaper.TA_tmul]
    simp only [one_mul, mul_one, sub_self]
  -- The two-sided criterion identifies `ker T_A` with `W_0(A)`.
  have hW0 : LinearMap.ker (ZpdPaper.TA F A) = ZpdPaper.W0 F A :=
    ((ZpdPaper.lem_two_sided_criterion (F := F) (A := A)).mp h2).symm
  rw [hW0] at hker
  exact W0_le_Z2Algebra hker

/-- Key tensor identity: `x ⊗ (y*z) - x*y*z ⊗ 1` is the sum of a right multiple
of `x ⊗ y - x*y ⊗ 1` and `x*y ⊗ z - x*y*z ⊗ 1`. -/
lemma tmul_mul_sub_decomp (x y z : A) :
    x ⊗ₜ[F] (y * z) - (x * (y * z)) ⊗ₜ[F] (1 : A) =
      tensorMulRight (F := F) z (x ⊗ₜ[F] y - (x * y) ⊗ₜ[F] (1 : A)) +
        ((x * y) ⊗ₜ[F] z - ((x * y) * z) ⊗ₜ[F] (1 : A)) := by
  simp only [map_sub, tensorMulRight_tmul, one_mul, ← mul_assoc]
  abel

/-- For a two-sided zpd algebra, `x ⊗ y - x*y ⊗ 1 ∈ Z_2(A)` for all `x`, `y`. -/
lemma tmul_sub_mul_tmul_one_mem (h2 : IsTwoSidedZPDAlgebra (K := F) (A := A))
    (x y : A) :
    x ⊗ₜ[F] y - (x * y) ⊗ₜ[F] (1 : A) ∈ Z2Algebra (K := F) (A := A) := by
  -- Apply the key identity with first factor `1`, middle factor `x`, last factor `y`.
  have hid := tmul_mul_sub_decomp (F := F) (1 : A) x y
  rw [one_mul] at hid
  -- The two outer terms lie in `Z_2(A)`.
  have hL : (1 : A) ⊗ₜ[F] (x * y) - (x * y) ⊗ₜ[F] (1 : A) ∈ Z2Algebra (K := F) (A := A) :=
    one_tmul_sub_tmul_one_mem h2 (x * y)
  have hR : tensorMulRight (F := F) y
      (1 ⊗ₜ[F] x - x ⊗ₜ[F] (1 : A)) ∈ Z2Algebra (K := F) (A := A) :=
    tensorMulRight_mem_Z2Algebra (one_tmul_sub_tmul_one_mem h2 x)
  -- Solve the identity for `x ⊗ y - x*y ⊗ 1`.
  have hsub : x ⊗ₜ[F] y - (x * y) ⊗ₜ[F] (1 : A) =
      ((1 : A) ⊗ₜ[F] (x * y) - (x * y) ⊗ₜ[F] (1 : A)) -
        tensorMulRight (F := F) y (1 ⊗ₜ[F] x - x ⊗ₜ[F] (1 : A)) := by
    rw [hid]
    simp only [one_mul]
    abel
  rw [hsub]
  exact Submodule.sub_mem _ hL hR

/-- Bajuk--Bresar, Proposition 2.1 (first half): a unital two-sided zero
product determined algebra is zero product determined. -/
theorem isZPDAlgebra_of_isTwoSidedZPDAlgebra
    (h2 : IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    IsZPDAlgebra (K := F) (A := A) := by
  -- By the tensor criterion it suffices to show `ker (mul A) ⊆ Z_2(A)`.
  change IsZPD (mulBilin (K := F) (A := A))
  rw [isZPD_iff_ker_eq (mulBilin (K := F) (A := A))]
  change LinearMap.ker (Zpd.mulMap (K := F) (A := A)) = Z2Algebra (K := F) (A := A)
  apply le_antisymm
  · -- Main inclusion: use the linear map `E t = t - (mul t) ⊗ 1`.
    intro t ht
    let tmulOne : A →ₗ[F] A ⊗[F] A := (TensorProduct.mk F A A).flip (1 : A)
    have htmulOne : ∀ y : A, tmulOne y = y ⊗ₜ[F] (1 : A) := by
      intro y
      simp only [tmulOne, LinearMap.flip_apply, TensorProduct.mk_apply]
    let E : A ⊗[F] A →ₗ[F] A ⊗[F] A := LinearMap.id - tmulOne.comp (Zpd.mulMap (K := F) (A := A))
    have hE : ∀ u : A ⊗[F] A, E u = u - Zpd.mulMap u ⊗ₜ[F] (1 : A) := by
      intro u
      simp only [E, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        htmulOne]
    have hEall : ∀ u : A ⊗[F] A, E u ∈ Z2Algebra (K := F) (A := A) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
          rw [hE]
          simp only [Zpd.mulMap_tmul]
          exact tmul_sub_mul_tmul_one_mem h2 x y
      | add u v hu hv =>
          rw [map_add]
          exact Submodule.add_mem _ hu hv
    have hmult : Zpd.mulMap (K := F) (A := A) t = 0 := by
      have hmem := ht
      rw [LinearMap.mem_ker] at hmem
      exact hmem
    have hEt : E t = t := by
      rw [hE, hmult]
      simp only [TensorProduct.zero_tmul, sub_zero]
    rw [← hEt]
    exact hEall t
  · -- `Z_2(A)` is always contained in the kernel of multiplication.
    intro t ht
    rw [LinearMap.mem_ker]
    exact (Z2_le_ker_tensorMul (mulBilin (K := F) (A := A))) ht

/-- Bajuk--Bresar, Proposition 2.1 (second half): a unital two-sided zero
product determined algebra is zero Lie product determined. -/
theorem isZLPDAlgebra_of_isTwoSidedZPDAlgebra
    (h2 : IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    IsZLPDAlgebra (K := F) (A := A) := by
  intro φ hφ
  -- `φ` vanishes on two-sided zero pairs, since those are Lie-zero pairs.
  have hφ' : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0 := by
    intro x y hxy hyx
    refine hφ x y ?_
    rw [lieBilin_apply, hxy, hyx, sub_self]
  obtain ⟨τ1, τ2, hτ⟩ := h2 φ hφ'
  -- Evaluating at `y = 1` gives `τ1 x + τ2 x = 0`, so `τ2 = -τ1`.
  have hsym : ∀ x : A, τ2 x = - τ1 x := by
    intro x
    have h0 : φ x 1 = 0 := by
      refine hφ x 1 ?_
      rw [lieBilin_apply, mul_one, one_mul, sub_self]
    have hstep := hτ x 1
    rw [h0, mul_one, one_mul] at hstep
    exact eq_neg_of_add_eq_zero_right hstep.symm
  refine ⟨τ1, ?_⟩
  intro x y
  rw [hτ x y, hsym (y * x), lieBilin_apply, map_sub]
  exact (sub_eq_add_neg (τ1 (x * y)) (τ1 (y * x))).symm

/-- Bajuk--Bresar (2.2): `A` is two-sided zpd iff every bilinear form vanishing
on two-sided zero pairs satisfies `φ(x,y) - φ(xy,1) = τ([x,y])`. -/
theorem isTwoSidedZPDAlgebra_iff_sub_mul_one :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔
      ∀ φ : A →ₗ[F] A →ₗ[F] F, (∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0) →
        ∃ τ : A →ₗ[F] F, ∀ x y : A,
          φ x y - φ (x * y) 1 = τ (x * y - y * x) := by
  constructor
  · intro h2 φ hφ
    obtain ⟨τ1, τ2, hτ⟩ := h2 φ hφ
    refine ⟨-τ2, ?_⟩
    intro x y
    rw [hτ x y, hτ (x * y) 1, mul_one, one_mul, LinearMap.neg_apply, map_sub]
    -- Both sides equal `τ2 (y*x) - τ2 (x*y)`.
    have hL : τ1 (x * y) + τ2 (y * x) - (τ1 (x * y) + τ2 (x * y))
        = τ2 (y * x) - τ2 (x * y) := by abel
    have hR : -(τ2 (x * y) - τ2 (y * x)) = τ2 (y * x) - τ2 (x * y) := by abel
    rw [hL, hR]
  · intro h φ hφ
    obtain ⟨τ, hτ⟩ := h φ hφ
    -- The functional `z ↦ φ z 1`.
    let ev1 : A →ₗ[F] F :=
      { toFun := fun z => φ z 1
        map_add' := by intro a b; simp only [map_add, LinearMap.add_apply]
        map_smul' := by
          intro c a
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
    refine ⟨ev1 + τ, -τ, ?_⟩
    intro x y
    have h := hτ x y
    have h' : φ x y = φ (x * y) 1 + τ (x * y - y * x) := by
      rw [eq_add_of_sub_eq h, add_comm]
    rw [h', map_sub]
    change φ (x * y) 1 + (τ (x * y) - τ (y * x))
      = φ (x * y) 1 + τ (x * y) + -τ (y * x)
    abel

end TwoSidedImpliesZPD

/-! ## Products of zpd algebras -/

section Product

variable {F : Type u} [Field F] {A B : Type v} [Ring A] [Algebra F A]
  [Ring B] [Algebra F B]

/-- `A × B` is zero product determined iff both `A` and `B` are. -/
theorem isZPDAlgebra_prod_iff :
    IsZPDAlgebra (K := F) (A := A × B) ↔
      IsZPDAlgebra (K := F) (A := A) ∧ IsZPDAlgebra (K := F) (A := B) := by
  constructor
  · intro h
    constructor
    · -- Restrict to the first factor.
      intro φ hφ
      let φP : A × B →ₗ[F] A × B →ₗ[F] F :=
        LinearMap.compl₂ (φ.comp (LinearMap.fst F A B)) (LinearMap.fst F A B)
      have hφP : ∀ x y : A × B, mulBilin (K := F) x y = 0 → φP x y = 0 := by
        intro x y hxy
        rcases x with ⟨a₁, b₁⟩
        rcases y with ⟨a₂, b₂⟩
        -- `(a₁, b₁) * (a₂, b₂) = 0` forces `a₁ * a₂ = 0`.
        have h1 : a₁ * a₂ = 0 := by
          have hxy' : ((a₁, b₁) : A × B) * (a₂, b₂) = 0 := hxy
          rw [Prod.mk_mul_mk] at hxy'
          exact (Prod.mk_eq_zero.mp hxy').1
        exact hφ a₁ a₂ h1
      obtain ⟨τ, hτ⟩ := h φP hφP
      refine ⟨τ.comp (LinearMap.inl F A B), ?_⟩
      intro a b
      have hstep := hτ (a, 0) (b, 0)
      have hval : φP (a, 0) (b, 0) = φ a b := rfl
      rw [hval] at hstep
      have hmul : mulBilin (K := F) ((a, 0) : A × B) (b, 0) = (a * b, 0) := by
        change ((a, 0) : A × B) * (b, 0) = (a * b, 0)
        simp only [Prod.mk_mul_mk, mul_zero]
      rw [hmul] at hstep
      have hfin : (τ.comp (LinearMap.inl F A B)) (mulBilin (K := F) (a : A) b) =
          τ (a * b, 0) := rfl
      rw [hfin]
      exact hstep
    · -- Restrict to the second factor.
      intro φ hφ
      let φP : A × B →ₗ[F] A × B →ₗ[F] F :=
        LinearMap.compl₂ (φ.comp (LinearMap.snd F A B)) (LinearMap.snd F A B)
      have hφP : ∀ x y : A × B, mulBilin (K := F) x y = 0 → φP x y = 0 := by
        intro x y hxy
        rcases x with ⟨a₁, b₁⟩
        rcases y with ⟨a₂, b₂⟩
        have h1 : b₁ * b₂ = 0 := by
          have hxy' : ((a₁, b₁) : A × B) * (a₂, b₂) = 0 := hxy
          rw [Prod.mk_mul_mk] at hxy'
          exact (Prod.mk_eq_zero.mp hxy').2
        exact hφ b₁ b₂ h1
      obtain ⟨τ, hτ⟩ := h φP hφP
      refine ⟨τ.comp (LinearMap.inr F A B), ?_⟩
      intro a b
      have hstep := hτ (0, a) (0, b)
      have hval : φP (0, a) (0, b) = φ a b := rfl
      rw [hval] at hstep
      have hmul : mulBilin (K := F) ((0, a) : A × B) (0, b) = (0, a * b) := by
        change ((0, a) : A × B) * (0, b) = (0, a * b)
        simp only [Prod.mk_mul_mk, zero_mul]
      rw [hmul] at hstep
      have hfin : (τ.comp (LinearMap.inr F A B)) (mulBilin (K := F) (a : B) b) =
          τ (0, a * b) := rfl
      rw [hfin]
      exact hstep
  · rintro ⟨hA, hB⟩ φ hφ
    -- Restrict `φ` to both factors.
    let φA : A →ₗ[F] A →ₗ[F] F :=
      LinearMap.compl₂ (φ.comp (LinearMap.inl F A B)) (LinearMap.inl F A B)
    let φB : B →ₗ[F] B →ₗ[F] F :=
      LinearMap.compl₂ (φ.comp (LinearMap.inr F A B)) (LinearMap.inr F A B)
    have hφA : ∀ x y : A, mulBilin (K := F) x y = 0 → φA x y = 0 := by
      intro x y hxy
      have hxy' : x * y = 0 := hxy
      refine hφ (x, 0) (y, 0) ?_
      change ((x, 0) : A × B) * (y, 0) = 0
      rw [Prod.mk_mul_mk, mul_zero, Prod.mk_eq_zero]
      exact ⟨hxy', rfl⟩
    have hφB : ∀ x y : B, mulBilin (K := F) x y = 0 → φB x y = 0 := by
      intro x y hxy
      have hxy' : x * y = 0 := hxy
      refine hφ (0, x) (0, y) ?_
      change ((0, x) : A × B) * (0, y) = 0
      rw [Prod.mk_mul_mk, zero_mul, Prod.mk_eq_zero]
      exact ⟨rfl, hxy'⟩
    obtain ⟨τA, hτA⟩ := hA φA hφA
    obtain ⟨τB, hτB⟩ := hB φB hφB
    refine ⟨τA.comp (LinearMap.fst F A B) + τB.comp (LinearMap.snd F A B), ?_⟩
    intro x y
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    -- Split `(a,b) = (a,0) + (0,b)` and `(a',b') = (a',0) + (0,b')`.
    have hx : ((a, b) : A × B) = (a, 0) + (0, b) := by
      rw [Prod.mk_add_mk]
      simp only [add_zero, zero_add]
    have hy : ((a', b') : A × B) = (a', 0) + (0, b') := by
      rw [Prod.mk_add_mk]
      simp only [add_zero, zero_add]
    have hmix1 : φ (a, 0) (0, b') = 0 := by
      refine hφ (a, 0) (0, b') ?_
      change ((a, 0) : A × B) * (0, b') = 0
      rw [Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_eq_zero]
      exact ⟨rfl, rfl⟩
    have hmix2 : φ (0, b) (a', 0) = 0 := by
      refine hφ (0, b) (a', 0) ?_
      change ((0, b) : A × B) * (a', 0) = 0
      rw [Prod.mk_mul_mk, mul_zero, zero_mul, Prod.mk_eq_zero]
      exact ⟨rfl, rfl⟩
    have hsplit : φ (a, b) (a', b') = φA a a' + φB b b' := by
      rw [hx, hy]
      simp only [map_add, LinearMap.add_apply]
      rw [hmix1, hmix2]
      have hA' : φA a a' = φ (a, 0) (a', 0) := rfl
      have hB' : φB b b' = φ (0, b) (0, b') := rfl
      rw [hA', hB']
      abel
    rw [hsplit, hτA a a', hτB b b']
    change τA (a * a') + τB (b * b') =
      τA (((a, b) : A × B) * (a', b')).1 + τB (((a, b) : A × B) * (a', b')).2
    rw [Prod.mk_mul_mk]

end Product


/-! ## Isomorphism invariance of the defect `δ(A)` -/

section DeltaTransport

variable {F : Type u} [Field F] {A B : Type v} [Ring A] [Algebra F A] [Ring B] [Algebra F B]

/-- The tensor-square equivalence induced by an `F`-algebra equivalence. -/
def tensorAlgEquiv (e : A ≃ₐ[F] B) : A ⊗[F] A ≃ₗ[F] B ⊗[F] B :=
  TensorProduct.congr e.toLinearEquiv e.toLinearEquiv

@[simp]
lemma tensorAlgEquiv_tmul (e : A ≃ₐ[F] B) (x y : A) :
    tensorAlgEquiv e (x ⊗ₜ[F] y) = e x ⊗ₜ[F] e y := by
  rw [tensorAlgEquiv, TensorProduct.congr_tmul]
  rfl

/-- Finrank of a submodule is invariant under a linear equivalence. -/
lemma finrank_map_linearEquiv {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (e : M ≃ₗ[F] N) (S : Submodule F M) :
    Module.finrank F ↥(Submodule.map e.toLinearMap S) = Module.finrank F ↥S :=
  (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq.symm

/-- An algebra equivalence maps `W_0(A)` onto `W_0(B)`. -/
lemma map_W0_algEquiv (e : A ≃ₐ[F] B) :
    Submodule.map (tensorAlgEquiv e).toLinearMap (ZpdPaper.W0 F A) = ZpdPaper.W0 F B := by
  apply le_antisymm
  · rw [ZpdPaper.W0, Z2TwoSided, Submodule.map_span, Submodule.span_le]
    rintro t ⟨s, ⟨x, y, hxy, hyx, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨e x, e y, ?_, ?_, ?_⟩
    · rw [← map_mul, hxy, map_zero]
    · rw [← map_mul, hyx, map_zero]
    · exact tensorAlgEquiv_tmul e x y
  · rw [ZpdPaper.W0, Z2TwoSided, Submodule.span_le]
    rintro t ⟨x', y', hxy', hyx', rfl⟩
    refine ⟨(tensorAlgEquiv e).symm (x' ⊗ₜ[F] y'), ?_, ?_⟩
    · apply Submodule.subset_span
      refine ⟨e.symm x', e.symm y', ?_, ?_, ?_⟩
      · rw [← map_mul e.symm x' y', hxy', map_zero]
      · rw [← map_mul e.symm y' x', hyx', map_zero]
      · apply (tensorAlgEquiv e).injective
        rw [LinearEquiv.apply_symm_apply, tensorAlgEquiv_tmul, e.apply_symm_apply,
          e.apply_symm_apply]
    · exact (tensorAlgEquiv e).apply_symm_apply (x' ⊗ₜ[F] y')

/-- Finrank of `W_0` is invariant under an algebra equivalence. -/
lemma finrank_W0_algEquiv (e : A ≃ₐ[F] B) :
    Module.finrank F (ZpdPaper.W0 F A) = Module.finrank F (ZpdPaper.W0 F B) := by
  rw [← map_W0_algEquiv e]
  exact (finrank_map_linearEquiv (tensorAlgEquiv e) (ZpdPaper.W0 F A)).symm

/-- Compatibility of `T_A` with the tensor-square equivalence. -/
lemma TA_tensorAlgEquiv (e : A ≃ₐ[F] B) (t : A ⊗[F] A) :
    ZpdPaper.TA F B (tensorAlgEquiv e t) =
      (e (ZpdPaper.TA F A t).1, e (ZpdPaper.TA F A t).2) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      simp only [tensorAlgEquiv_tmul, ZpdPaper.TA_tmul, map_mul]
  | add u v hu hv =>
      have hTA : ZpdPaper.TA F A (u + v) =
          ZpdPaper.TA F A u + ZpdPaper.TA F A v := map_add (ZpdPaper.TA F A) u v
      rw [map_add (tensorAlgEquiv e) u v, map_add (ZpdPaper.TA F B)]
      rw [hu, hv, hTA, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, map_add, map_add]

/-- An algebra equivalence maps `ker T_A` onto `ker T_B`. -/
lemma map_ker_TA_algEquiv (e : A ≃ₐ[F] B) :
    Submodule.map (tensorAlgEquiv e).toLinearMap (LinearMap.ker (ZpdPaper.TA F A)) =
      LinearMap.ker (ZpdPaper.TA F B) := by
  apply le_antisymm
  · rintro s ⟨t, ht, rfl⟩
    change ZpdPaper.TA F A t = 0 at ht
    change ZpdPaper.TA F B (tensorAlgEquiv e t) = 0
    rw [TA_tensorAlgEquiv e t, ht]
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
    rfl
  · intro s hs
    change ZpdPaper.TA F B s = 0 at hs
    refine ⟨(tensorAlgEquiv e).symm s, ?_, ?_⟩
    · change ZpdPaper.TA F A ((tensorAlgEquiv e).symm s) = 0
      have h := TA_tensorAlgEquiv e ((tensorAlgEquiv e).symm s)
      rw [(tensorAlgEquiv e).apply_symm_apply s, hs] at h
      -- `h : (0,0) = (e p, e q)` with `(p,q) = T_A ((tensorAlgEquiv e).symm s)`.
      have hzero : (e (ZpdPaper.TA F A ((tensorAlgEquiv e).symm s)).1,
          e (ZpdPaper.TA F A ((tensorAlgEquiv e).symm s)).2) = 0 := h.symm
      have h1 : e (ZpdPaper.TA F A ((tensorAlgEquiv e).symm s)).1 = 0 :=
        (Prod.mk_eq_zero.mp hzero).1
      have h2 : e (ZpdPaper.TA F A ((tensorAlgEquiv e).symm s)).2 = 0 :=
        (Prod.mk_eq_zero.mp hzero).2
      have hzero1 : (ZpdPaper.TA F A ((tensorAlgEquiv e).symm s)).1 = 0 := by
        apply e.injective
        rw [h1, map_zero]
      have hzero2 : (ZpdPaper.TA F A ((tensorAlgEquiv e).symm s)).2 = 0 := by
        apply e.injective
        rw [h2, map_zero]
      exact Prod.ext hzero1 hzero2
    · exact (tensorAlgEquiv e).apply_symm_apply s

/-- Finrank of `ker T_A` is invariant under an algebra equivalence. -/
lemma finrank_ker_TA_algEquiv (e : A ≃ₐ[F] B) :
    Module.finrank F (LinearMap.ker (ZpdPaper.TA F A)) =
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F B)) := by
  rw [← map_ker_TA_algEquiv e]
  exact (finrank_map_linearEquiv (tensorAlgEquiv e)
    (LinearMap.ker (ZpdPaper.TA F A))).symm

/-- The defect `δ(A) = dim ker T_A - dim W_0(A)` is an isomorphism invariant. -/
theorem delta_algEquiv (e : A ≃ₐ[F] B) :
    ZpdPaper.delta F A = ZpdPaper.delta F B := by
  unfold ZpdPaper.delta
  rw [finrank_ker_TA_algEquiv e, finrank_W0_algEquiv e]

/-- An algebra equivalence maps the commutator subspace onto the commutator
subspace. -/
lemma map_commutatorSubspace_algEquiv (e : A ≃ₐ[F] B) :
    Submodule.map e.toLinearMap (ZpdPaper.commutatorSubspace F A) =
      ZpdPaper.commutatorSubspace F B := by
  apply le_antisymm
  · rw [ZpdPaper.commutatorSubspace, Submodule.map_span, Submodule.span_le]
    rintro t ⟨s, ⟨x, y, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨e x, e y, ?_⟩
    change e (x * y - y * x) = e x * e y - e y * e x
    rw [map_sub, map_mul, map_mul]
  · rw [ZpdPaper.commutatorSubspace, Submodule.span_le]
    rintro t ⟨x, y, rfl⟩
    refine ⟨e.symm (x * y - y * x), ?_, ?_⟩
    · refine Submodule.subset_span ⟨e.symm x, e.symm y, ?_⟩
      rw [map_sub, map_mul, map_mul]
    · exact e.apply_symm_apply (x * y - y * x)

/-- Finrank of the commutator subspace is invariant under an algebra equivalence. -/
lemma finrank_commutatorSubspace_algEquiv (e : A ≃ₐ[F] B) :
    Module.finrank F (ZpdPaper.commutatorSubspace F A) =
      Module.finrank F (ZpdPaper.commutatorSubspace F B) := by
  rw [← map_commutatorSubspace_algEquiv e]
  exact (finrank_map_linearEquiv e.toLinearEquiv
    (ZpdPaper.commutatorSubspace F A)).symm

end DeltaTransport


/-! ## The defect vanishes exactly for two-sided zpd algebras -/

section DeltaCriterion

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- In finite dimension, two-sided zpd is equivalent to vanishing of the defect
`δ(A) = dim ker T_A - dim W_0(A)`, as stated after the definition of `δ` in the
paper. -/
theorem isTwoSidedZPDAlgebra_iff_delta_eq_zero [FiniteDimensional F A] :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔ ZpdPaper.delta F A = 0 := by
  rw [ZpdPaper.lem_two_sided_criterion]
  -- `W_0(A)` is always contained in `ker T_A`.
  have hle : ZpdPaper.W0 F A ≤ LinearMap.ker (ZpdPaper.TA F A) :=
    Z2TwoSided_le_ker_twoSidedMulMap (K := F) (A := A)
  have hmono : Module.finrank F (ZpdPaper.W0 F A) ≤
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F A)) :=
    Submodule.finrank_mono hle
  constructor
  · intro h
    unfold ZpdPaper.delta
    rw [← h]
    exact Nat.sub_self _
  · intro h
    unfold ZpdPaper.delta at h
    have hle' : Module.finrank F (LinearMap.ker (ZpdPaper.TA F A)) ≤
        Module.finrank F (ZpdPaper.W0 F A) := Nat.sub_eq_zero_iff_le.mp h
    have heq : Module.finrank F (ZpdPaper.W0 F A) =
        Module.finrank F (LinearMap.ker (ZpdPaper.TA F A)) := le_antisymm hmono hle'
    exact Submodule.eq_of_le_of_finrank_eq hle heq

/-- A two-sided zpd algebra is zero-product balanced. -/
theorem isZeroProductBalanced_of_isTwoSidedZPDAlgebra
    (h2 : IsTwoSidedZPDAlgebra (K := F) (A := A)) :
    IsZeroProductBalanced (K := F) (A := A) :=
  isZeroProductBalanced_of_isZPD (K := F) (A := A)
    (isZPDAlgebra_of_isTwoSidedZPDAlgebra h2)

end DeltaCriterion

/-! ## The defect is invariant under the opposite algebra -/

section OppositeDelta

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- The tensor-square equivalence `A ⊗ A ≃ Aᵐᵒᵖ ⊗ Aᵐᵒᵖ` induced by `a ↦ op a`. -/
def tensorOppEquiv : A ⊗[F] A ≃ₗ[F] Aᵐᵒᵖ ⊗[F] Aᵐᵒᵖ :=
  TensorProduct.congr (opEquivLinear (K := F)) (opEquivLinear (K := F))

@[simp]
lemma tensorOppEquiv_tmul (x y : A) :
    tensorOppEquiv (F := F) (x ⊗ₜ[F] y) =
      MulOpposite.op x ⊗ₜ[F] MulOpposite.op y := by
  rw [tensorOppEquiv, TensorProduct.congr_tmul]
  rfl

/-- The opposite-algebra tensor equivalence maps `W_0(A)` onto `W_0(Aᵐᵒᵖ)`. -/
lemma map_W0_opp :
    Submodule.map (tensorOppEquiv (F := F)).toLinearMap (ZpdPaper.W0 F A) =
      ZpdPaper.W0 F Aᵐᵒᵖ := by
  apply le_antisymm
  · rw [ZpdPaper.W0, Z2TwoSided, Submodule.map_span, Submodule.span_le]
    rintro t ⟨s, ⟨x, y, hxy, hyx, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨MulOpposite.op x, MulOpposite.op y, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul y x, hyx, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul x y, hxy, MulOpposite.op_zero]
    · exact tensorOppEquiv_tmul x y
  · rw [ZpdPaper.W0, Z2TwoSided, Submodule.span_le]
    rintro t ⟨x', y', hxy', hyx', rfl⟩
    refine ⟨(tensorOppEquiv (F := F)).symm (x' ⊗ₜ[F] y'), ?_, ?_⟩
    · apply Submodule.subset_span
      refine ⟨MulOpposite.unop x', MulOpposite.unop y', ?_, ?_, ?_⟩
      · have h := congrArg MulOpposite.unop hyx'
        simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero] using h
      · have h := congrArg MulOpposite.unop hxy'
        simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero] using h
      · apply (tensorOppEquiv (F := F)).injective
        rw [LinearEquiv.apply_symm_apply, tensorOppEquiv_tmul]
        simp only [MulOpposite.op_unop]
    · exact (tensorOppEquiv (F := F)).apply_symm_apply (x' ⊗ₜ[F] y')

/-- Compatibility of `T_A` with the opposite-algebra tensor equivalence: the two
components are swapped and mapped through `op`. -/
lemma TA_tensorOppEquiv (t : A ⊗[F] A) :
    ZpdPaper.TA F Aᵐᵒᵖ (tensorOppEquiv (F := F) t) =
      (MulOpposite.op (ZpdPaper.TA F A t).2, MulOpposite.op (ZpdPaper.TA F A t).1) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      simp only [tensorOppEquiv_tmul, ZpdPaper.TA_tmul, MulOpposite.op_mul]
  | add u v hu hv =>
      have hTA : ZpdPaper.TA F A (u + v) =
          ZpdPaper.TA F A u + ZpdPaper.TA F A v := map_add (ZpdPaper.TA F A) u v
      have hop : ZpdPaper.TA F Aᵐᵒᵖ (tensorOppEquiv (F := F) u + tensorOppEquiv (F := F) v) =
          ZpdPaper.TA F Aᵐᵒᵖ (tensorOppEquiv (F := F) u) +
            ZpdPaper.TA F Aᵐᵒᵖ (tensorOppEquiv (F := F) v) :=
        map_add (ZpdPaper.TA F Aᵐᵒᵖ) _ _
      rw [map_add (tensorOppEquiv (F := F)) u v, hop]
      rw [hu, hv, hTA, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      rw [MulOpposite.op_add, MulOpposite.op_add]

/-- The opposite-algebra tensor equivalence maps `ker T_A` onto `ker T_{Aᵐᵒᵖ}`. -/
lemma map_ker_TA_opp :
    Submodule.map (tensorOppEquiv (F := F)).toLinearMap
        (LinearMap.ker (ZpdPaper.TA F A)) =
      LinearMap.ker (ZpdPaper.TA F Aᵐᵒᵖ) := by
  apply le_antisymm
  · rintro s ⟨t, ht, rfl⟩
    change ZpdPaper.TA F A t = 0 at ht
    change ZpdPaper.TA F Aᵐᵒᵖ (tensorOppEquiv (F := F) t) = 0
    rw [TA_tensorOppEquiv, ht]
    simp only [Prod.fst_zero, Prod.snd_zero, MulOpposite.op_zero]
    rfl
  · intro s hs
    change ZpdPaper.TA F Aᵐᵒᵖ s = 0 at hs
    refine ⟨(tensorOppEquiv (F := F)).symm s, ?_, ?_⟩
    · change ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s) = 0
      have h := TA_tensorOppEquiv ((tensorOppEquiv (F := F)).symm s)
      rw [(tensorOppEquiv (F := F)).apply_symm_apply s, hs] at h
      have hzero : (MulOpposite.op
            (ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s)).2,
          MulOpposite.op
            (ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s)).1) = 0 := h.symm
      have h1 : MulOpposite.op
          (ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s)).2 = 0 :=
        (Prod.mk_eq_zero.mp hzero).1
      have h2 : MulOpposite.op
          (ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s)).1 = 0 :=
        (Prod.mk_eq_zero.mp hzero).2
      have hzero2 : (ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s)).2 = 0 := by
        have hu := congrArg MulOpposite.unop h1
        simpa only [MulOpposite.unop_op, MulOpposite.unop_zero] using hu
      have hzero1 : (ZpdPaper.TA F A ((tensorOppEquiv (F := F)).symm s)).1 = 0 := by
        have hu := congrArg MulOpposite.unop h2
        simpa only [MulOpposite.unop_op, MulOpposite.unop_zero] using hu
      exact Prod.ext hzero1 hzero2
    · exact (tensorOppEquiv (F := F)).apply_symm_apply s

/-- The defect is invariant under passing to the opposite algebra. -/
theorem delta_opp : ZpdPaper.delta F Aᵐᵒᵖ = ZpdPaper.delta F A := by
  unfold ZpdPaper.delta
  rw [← map_W0_opp (F := F), ← map_ker_TA_opp (F := F)]
  rw [finrank_map_linearEquiv (tensorOppEquiv (F := F)) (LinearMap.ker (ZpdPaper.TA F A)),
    finrank_map_linearEquiv (tensorOppEquiv (F := F)) (ZpdPaper.W0 F A)]

end OppositeDelta

end Dim8Aux
end Zpd
