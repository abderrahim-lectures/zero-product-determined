import Mathlib
import Research.Zpd.Foundation

/-!
# Hochschild degree one, derivations into the dual, and two-sided zpd

This file combines the low-degree Hochschild toolkit (`ZpdHoch`) with the
Bajuk--Brešar (2022) derivation criteria for two-sided zero product determined
algebras:

* the dual `A* = Hom_F(A,F)` is equipped with its `A`-bimodule structure
  `(a · f)(x) = f(xa)`, `(f · a)(x) = f(ax)`;
* **Theorem 3.1** (`isTwoSidedZPDAlgebra_of_isZPD_of_dual_derivations_inner`):
  if `A` is zpd and every derivation `A → A*` is inner, then `A` is 2-zpd;
* **Theorem 3.3** (`derivation_mem_derivImageSpan_of_isTwoSidedZPD`): in a
  2-zpd algebra, every derivation `A → M` into any bimodule has image in the
  span of the elements `a·m` with `a·m·a = 0`;
* **Corollary 3.4** (`derivation_mem_squareZeroSpan_of_isTwoSidedZPD`): every
  derivation `A → A` has image in the span of square-zero elements;
* **HH¹ vanishing** (`derivation_isInner_of_separabilityIdempotent`): a
  separability idempotent forces every derivation into every bimodule to be
  inner; combined with Theorem 3.1 this yields
  `isTwoSidedZPDAlgebra_of_isZPD_of_separabilityIdempotent`.

All results are characteristic-free.
-/

open scoped TensorProduct MulOpposite
open Zpd

set_option linter.unusedSectionVars false

namespace ZpdHoch

universe u v w

section Bimodule

variable {F A M : Type*} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- Right action of `A` on an `A`-bimodule `M`, written through `Aᵐᵒᵖ`. -/
abbrev rAct (a : A) (m : M) : M := MulOpposite.op a • m

@[simp]
lemma rAct_apply (a : A) (m : M) : rAct a m = MulOpposite.op a • m := rfl

lemma rAct_rAct (a b : A) (m : M) : rAct a (rAct b m) = rAct (b * a) m := by
  simp only [rAct, ← mul_smul, MulOpposite.op_mul]

lemma smul_rAct (a b : A) (m : M) : a • rAct b m = rAct b (a • m) := by
  simp only [rAct, SMulCommClass.smul_comm a (MulOpposite.op b) m]

lemma smul_rAct_F (c : F) (a : A) (m : M) : c • rAct a m = rAct a (c • m) := by
  exact SMulCommClass.smul_comm c (MulOpposite.op a) m

lemma rAct_smul_F (c : F) (a : A) (m : M) : rAct (c • a) m = c • rAct a m := by
  rw [rAct, MulOpposite.op_smul, smul_assoc]

lemma rAct_one (m : M) : rAct (1 : A) m = m := by
  simp only [rAct, MulOpposite.op_one, one_smul]

lemma rAct_zero (m : M) : rAct (0 : A) m = 0 := by
  simp only [rAct, MulOpposite.op_zero, zero_smul]

lemma rAct_add (a b : A) (m : M) : rAct (a + b) m = rAct a m + rAct b m := by
  simp only [rAct, MulOpposite.op_add, add_smul]

lemma rAct_sub (a b : A) (m : M) : rAct (a - b) m = rAct a m - rAct b m := by
  simp only [rAct, MulOpposite.op_sub, sub_smul]

lemma rAct_sub_arg (a : A) (m₁ m₂ : M) :
    rAct a (m₁ - m₂) = rAct a m₁ - rAct a m₂ := by
  simp only [rAct, smul_sub]

lemma rAct_add_arg (a : A) (m₁ m₂ : M) :
    rAct a (m₁ + m₂) = rAct a m₁ + rAct a m₂ := by
  simp only [rAct, smul_add]

/-- A derivation `A → M` for the bimodule structure: `δ(xy) = x·δ(y) + δ(x)·y`. -/
def IsBimodDerivation (δ : A →ₗ[F] M) : Prop :=
  ∀ x y : A, δ (x * y) = x • δ y + rAct y (δ x)

/-- A derivation sends `1` to `0`. -/
lemma IsBimodDerivation.map_one_eq_zero {δ : A →ₗ[F] M}
    (hδ : IsBimodDerivation δ) : δ 1 = 0 := by
  have h := hδ 1 1
  rw [mul_one, one_smul, rAct_one] at h
  have h' : δ 1 + 0 = δ 1 + δ 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

/-- The inner derivation `a ↦ a·m - m·a` associated with `m ∈ M`. -/
def innerDeriv (F : Type*) {A M : Type*} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    (m : M) : A →ₗ[F] M where
  toFun a := a • m - rAct a m
  map_add' a b := by
    rw [rAct_add, add_smul]
    abel
  map_smul' c a := by
    simp only [rAct, RingHom.id_apply, smul_sub, smul_assoc, MulOpposite.op_smul]

@[simp]
lemma innerDeriv_apply (m : M) (a : A) :
    innerDeriv F (A := A) m a = a • m - rAct a m := rfl

/-- An inner derivation is a derivation. -/
lemma innerDeriv_isBimodDerivation (m : M) :
    IsBimodDerivation (innerDeriv F (A := A) m) := by
  intro x y
  calc innerDeriv F (A := A) m (x * y) = (x * y) • m - rAct (x * y) m := rfl
    _ = x • (y • m) - rAct y (rAct x m) := by
        rw [mul_smul, rAct_rAct]
    _ = (x • (y • m) - x • rAct y m) + (x • rAct y m - rAct y (rAct x m)) := by
        abel
    _ = x • (y • m - rAct y m) + rAct y (x • m - rAct x m) := by
        rw [smul_sub, smul_rAct, rAct_sub_arg y (x • m) (rAct x m)]
    _ = x • (innerDeriv F (A := A) m y) +
          rAct y (innerDeriv F (A := A) m x) := by
        rw [innerDeriv_apply, innerDeriv_apply]

/-- A derivation which is inner. -/
def IsInnerDeriv (δ : A →ₗ[F] M) : Prop :=
  ∃ m : M, δ = innerDeriv F (A := A) m

/-- The linear map `m ↦ (a ↦ a·m - m·a)` (Hochschild coboundary `δ⁰`). -/
noncomputable def innerDerivLM : M →ₗ[F] (A →ₗ[F] M) where
  toFun := innerDeriv F (A := A)
  map_add' m₁ m₂ := by
    ext a
    simp only [innerDeriv_apply, smul_add, LinearMap.add_apply]
    abel
  map_smul' c m := by
    ext a
    calc innerDeriv F (A := A) (c • m) a = a • (c • m) - rAct a (c • m) := rfl
      _ = c • (a • m) - c • rAct a m := by
            rw [SMulCommClass.smul_comm a c m, ← smul_rAct_F c a m]
      _ = c • (innerDeriv F (A := A) m a) := by
            rw [innerDeriv_apply, smul_sub]

@[simp]
lemma innerDerivLM_apply (m : M) :
    innerDerivLM (F := F) (A := A) m = innerDeriv F (A := A) m := rfl

lemma innerDerivLM_isBimodDerivation (m : M) :
    IsBimodDerivation (innerDerivLM (F := F) (A := A) m) :=
  innerDeriv_isBimodDerivation m

/-- The Hochschild differential `δ¹` on `1`-cochains:
`(δ¹ f)(a,b) = a·f(b) - f(ab) + f(a)·b`. -/
noncomputable def d1 : (A →ₗ[F] M) →ₗ[F] (A →ₗ[F] A →ₗ[F] M) where
  toFun f :=
    LinearMap.mk₂ F (fun a b => a • f b - f (a * b) + rAct b (f a))
      (by
        intro a₁ a₂ b
        simp only [add_smul, add_mul, map_add, smul_add]
        abel)
      (by
        intro c a b
        calc (c • a) • f b - f ((c • a) * b) + rAct b (f (c • a))
            = c • (a • f b) - c • f (a * b) + c • rAct b (f a) := by
              rw [smul_assoc, smul_mul_assoc, map_smul, map_smul, ← smul_rAct_F c b (f a)]
          _ = c • (a • f b - f (a * b) + rAct b (f a)) := by
              rw [smul_add, smul_sub])
      (by
        intro a b₁ b₂
        rw [map_add, smul_add, mul_add, map_add, rAct_add]
        abel)
      (by
        intro c a b
        calc a • f (c • b) - f (a * (c • b)) + rAct (c • b) (f a)
            = a • (c • f b) - f (c • (a * b)) + rAct (c • b) (f a) := by
              rw [map_smul, mul_smul_comm]
          _ = a • (c • f b) - c • f (a * b) + c • rAct b (f a) := by
              rw [map_smul, rAct_smul_F]
          _ = c • (a • f b) - c • f (a * b) + c • rAct b (f a) := by
              rw [SMulCommClass.smul_comm a c (f b)]
          _ = c • (a • f b - f (a * b) + rAct b (f a)) := by
              rw [smul_add, smul_sub])
  map_add' f g := by
    ext a b
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply, smul_add]
    abel
  map_smul' c f := by
    ext a b
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.mk₂_apply]
    calc a • (c • f b) - (c • f) (a * b) + rAct b ((c • f) a)
        = a • (c • f b) - c • f (a * b) + rAct b (c • f a) := by
            simp only [LinearMap.smul_apply]
      _ = c • (a • f b) - c • f (a * b) + c • rAct b (f a) := by
            rw [SMulCommClass.smul_comm a c (f b), ← smul_rAct_F c b (f a)]
      _ = c • (a • f b - f (a * b) + rAct b (f a)) := by
            rw [smul_add, smul_sub]

@[simp]
lemma d1_apply (f : A →ₗ[F] M) (a b : A) :
    d1 f a b = a • f b - f (a * b) + rAct b (f a) := rfl

/-- `d1 ∘ d0 = 0`. -/
theorem d1_comp_innerDerivLM :
    d1.comp (innerDerivLM (F := F) (A := A) (M := M)) = 0 := by
  ext m a b
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, innerDerivLM_apply, d1_apply,
    innerDeriv_apply]
  rw [smul_sub, smul_smul, smul_rAct]
  rw [rAct_sub_arg b (a • m) (rAct a m), rAct_rAct]
  abel

/-- The degree-one cocycles of the Hochschild complex: `ker δ¹`. -/
noncomputable def hochschildZ1 (F : Type*) (A : Type*) [Field F] [Ring A] [Algebra F A]
    (M : Type*) [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    Submodule F (A →ₗ[F] M) :=
  LinearMap.ker (d1 (F := F) (A := A) (M := M))

/-- The degree-one coboundaries: `range δ⁰`, the inner derivations. -/
noncomputable def hochschildB1 (F : Type*) (A : Type*) [Field F] [Ring A] [Algebra F A]
    (M : Type*) [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    Submodule F (A →ₗ[F] M) :=
  LinearMap.range (innerDerivLM (F := F) (A := A) (M := M))

lemma hochschildB1_le_hochschildZ1 :
    hochschildB1 F A M ≤ hochschildZ1 F A M := by
  rintro _ ⟨m, rfl⟩
  rw [hochschildZ1, LinearMap.mem_ker]
  have h := congrArg (fun L => L m) (d1_comp_innerDerivLM (F := F) (A := A) (M := M))
  simpa [innerDerivLM_apply] using h

lemma mem_hochschildZ1_iff (f : A →ₗ[F] M) :
    f ∈ hochschildZ1 F A M ↔ ∀ a b : A, a • f b - f (a * b) + rAct b (f a) = 0 := by
  rw [hochschildZ1, LinearMap.mem_ker]
  constructor
  · intro h a b
    have h0 : d1 f a b = 0 := congrArg (fun L => L a b) h
    rw [d1_apply] at h0
    exact h0
  · intro h
    refine LinearMap.ext (fun a => LinearMap.ext (fun b => ?_))
    rw [d1_apply, h a b]
    simp only [LinearMap.zero_apply]

lemma mem_hochschildB1_iff (f : A →ₗ[F] M) :
    f ∈ hochschildB1 F A M ↔ IsInnerDeriv (F := F) (A := A) (M := M) f := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, rfl⟩

/-- A `1`-cochain `f` is a Hochschild cocycle iff it is a derivation. -/
theorem d1_eq_zero_iff_isBimodDerivation (f : A →ₗ[F] M) :
    d1 f = 0 ↔ IsBimodDerivation f := by
  constructor
  · intro h x y
    have h0 : x • f y - f (x * y) + rAct y (f x) = 0 := by
      have h' := congrArg (fun L : A →ₗ[F] A →ₗ[F] M => L x y) h
      rwa [d1_apply] at h'
    have h1 : x • f y + rAct y (f x) - f (x * y) = 0 := by
      calc x • f y + rAct y (f x) - f (x * y)
          = x • f y - f (x * y) + rAct y (f x) := by abel
        _ = 0 := h0
    exact (sub_eq_zero.mp h1).symm
  · intro hf
    refine LinearMap.ext (fun x => LinearMap.ext (fun y => ?_))
    rw [d1_apply, hf x y]
    simp only [LinearMap.zero_apply]
    abel

lemma mem_hochschildZ1_iff_isBimodDerivation (f : A →ₗ[F] M) :
    f ∈ hochschildZ1 F A M ↔ IsBimodDerivation f := by
  rw [hochschildZ1, LinearMap.mem_ker, d1_eq_zero_iff_isBimodDerivation]

/-- The bilinear tensor map `x ⊗ y ↦ x·δ(y)` attached to `δ : A → M`. -/
noncomputable def derivTensorMap (δ : A →ₗ[F] M) : A ⊗[F] A →ₗ[F] M :=
  TensorProduct.lift
    (LinearMap.mk₂ F (fun x y : A => x • δ y)
      (by intro x₁ x₂ y; rw [add_smul])
      (by intro c x y; exact smul_assoc c x (δ y))
      (by intro x y₁ y₂; rw [map_add, smul_add])
      (by intro c x y; rw [map_smul]; exact SMulCommClass.smul_comm x c (δ y)))

@[simp]
lemma derivTensorMap_tmul (δ : A →ₗ[F] M) (x y : A) :
    derivTensorMap δ (x ⊗ₜ[F] y) = x • δ y := by
  simp [derivTensorMap]

end Bimodule

/-! ## Separability idempotents and HH¹ vanishing -/

section Separability

variable {F A M : Type*} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- A finite separability idempotent `∑ i, p i ⊗ q i ∈ A ⊗[F] A`:
`∑ i, p i * q i = 1` and `∑ i, (x * p i) ⊗ q i = ∑ i, p i ⊗ (q i * x)` for all `x`. -/
def HasSeparabilityIdempotent (F A : Type*) [Field F] [Ring A] [Algebra F A] : Prop :=
  ∃ (n : ℕ) (p q : Fin n → A),
    (∑ i, p i * q i = 1) ∧
    (∀ x : A, (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))

/-- **Every derivation into any bimodule is inner when `A` has a separability
idempotent** (Hochschild `HH¹(A, M) = 0`).  The inner element is
`m = ∑ i, p i • δ(q i)`. -/
theorem derivation_isInner_of_separabilityIdempotent
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))
    (δ : A →ₗ[F] M) (hδ : IsBimodDerivation δ) :
    IsInnerDeriv (F := F) (A := A) (M := M) δ := by
  refine ⟨∑ i, p i • δ (q i), ?_⟩
  ext y
  -- Step 1: `y • m₀ = ∑ i, (y * p i) • δ (q i)`.
  have hY : y • (∑ i, p i • δ (q i)) = ∑ i, (y * p i) • δ (q i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
  -- Step 2: twist the separability idempotent using `(u,v) ↦ u • δ v`.
  have hTw : (∑ i, (y * p i) • δ (q i)) = ∑ i, p i • δ (q i * y) := by
    have h := congrArg (derivTensorMap (F := F) (A := A) (M := M) δ) (htwist y)
    simpa only [map_sum, derivTensorMap_tmul] using h
  -- Step 3: expand `δ(q i * y)`.
  have hExp : (∑ i, p i • δ (q i * y)) =
      (∑ i, p i * q i) • δ y + ∑ i, p i • rAct y (δ (q i)) := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [hδ (q i) y])]
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · calc (∑ i, p i • q i • δ y) = ∑ i, (p i * q i) • δ y := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← mul_smul]
        _ = (∑ i, p i * q i) • δ y := by rw [Finset.sum_smul]
  -- Step 4: identify the two terms.
  have hFinal : y • (∑ i, p i • δ (q i)) = δ y + rAct y (∑ i, p i • δ (q i)) := by
    rw [hY, hTw, hExp, hmul, one_smul]
    have hR : (∑ i, p i • rAct y (δ (q i))) = rAct y (∑ i, p i • δ (q i)) := by
      rw [rAct, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => smul_rAct (p i) y (δ (q i)))
    rw [hR]
  -- Step 5: solve for `δ y`.
  rw [innerDeriv_apply, hFinal]
  abel

/-- `HH¹(A, M) = 0` in the form `Z¹ = B¹` for an algebra with a separability
idempotent. -/
theorem hochschildZ1_eq_hochschildB1_of_separabilityIdempotent
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    hochschildZ1 F A M = hochschildB1 F A M := by
  apply le_antisymm
  · intro f hf
    have hf' : IsBimodDerivation f := (mem_hochschildZ1_iff_isBimodDerivation f).mp hf
    exact (mem_hochschildB1_iff f).mpr
      (derivation_isInner_of_separabilityIdempotent hmul htwist f hf')
  · exact hochschildB1_le_hochschildZ1

/-- The same vanishing stated as: every derivation `A → M` is inner. -/
theorem isBimodDerivation_iff_inner_of_separabilityIdempotent
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))
    (δ : A →ₗ[F] M) :
    IsBimodDerivation δ ↔ IsInnerDeriv (F := F) (A := A) (M := M) δ := by
  constructor
  · exact derivation_isInner_of_separabilityIdempotent hmul htwist δ
  · rintro ⟨m, rfl⟩
    exact innerDeriv_isBimodDerivation m

end Separability



/-! ## The dual bimodule `A* = Hom_F(A, F)` -/

section Dual

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The dual space `A* = Hom_F(A, F)`. -/
abbrev Dual (F A : Type*) [Field F] [Ring A] [Algebra F A] := A →ₗ[F] F

/-- Left action `(a · f)(x) = f(x a)` of `A` on the dual `A*`. -/
def dualLeft (a : A) (f : Dual F A) : Dual F A := f.comp (LinearMap.mulRight F a)

/-- Right action `(f · a)(x) = f(a x)` of `A` on the dual `A*`. -/
def dualRight (a : A) (f : Dual F A) : Dual F A := f.comp (LinearMap.mulLeft F a)

@[simp]
lemma dualLeft_apply (a : A) (f : Dual F A) (x : A) :
    dualLeft a f x = f (x * a) := rfl

@[simp]
lemma dualRight_apply (a : A) (f : Dual F A) (x : A) :
    dualRight a f x = f (a * x) := rfl

instance : SMul A (Dual F A) := ⟨dualLeft⟩
instance : SMul Aᵐᵒᵖ (Dual F A) :=
  ⟨fun o f => dualRight (MulOpposite.unop o) f⟩

@[simp]
lemma dual_smul_apply (a : A) (f : Dual F A) (x : A) :
    (a • f) x = f (x * a) := rfl

@[simp]
lemma dual_op_smul_apply (a : A) (f : Dual F A) (x : A) :
    (MulOpposite.op a • f) x = f (a * x) := rfl

instance : Module A (Dual F A) := Module.ofMinimalAxioms
  (fun a f g => by
    ext x
    simp only [LinearMap.add_apply, dual_smul_apply, map_add])
  (fun a b f => by
    ext x
    simp only [LinearMap.add_apply, dual_smul_apply, mul_add, map_add])
  (fun a b f => by
    ext x
    simp only [dual_smul_apply, mul_assoc])
  (fun f => by
    ext x
    simp only [dual_smul_apply, mul_one])

instance : Module Aᵐᵒᵖ (Dual F A) := Module.ofMinimalAxioms
  (fun o f g => by
    induction o using MulOpposite.rec' with
    | _ a =>
      ext x
      simp only [LinearMap.add_apply, dual_op_smul_apply, map_add])
  (fun o₁ o₂ f => by
    induction o₁ using MulOpposite.rec' with
    | _ a =>
      induction o₂ using MulOpposite.rec' with
      | _ b =>
        ext x
        change f ((a + b) * x) = f (a * x) + f (b * x)
        rw [add_mul, map_add])
  (fun o₁ o₂ f => by
    induction o₁ using MulOpposite.rec' with
    | _ a =>
      induction o₂ using MulOpposite.rec' with
      | _ b =>
        ext x
        change f ((b * a) * x) = f (b * (a * x))
        rw [mul_assoc])
  (fun f => by
    ext x
    change f ((1 : A) * x) = f x
    rw [one_mul])

instance : SMulCommClass A Aᵐᵒᵖ (Dual F A) where
  smul_comm a o f := by
    induction o using MulOpposite.rec' with
    | _ b =>
      ext x
      change f (b * (x * a)) = f ((b * x) * a)
      rw [mul_assoc]

instance : IsScalarTower F A (Dual F A) where
  smul_assoc c a f := by
    ext x
    simp only [LinearMap.smul_apply, dual_smul_apply, smul_eq_mul]
    have h : x * (c • a) = c • (x * a) := by
      rw [Algebra.smul_def c a, Algebra.smul_def c (x * a)]
      calc x * ((algebraMap F A) c * a) = (x * (algebraMap F A) c) * a := by
            rw [mul_assoc]
        _ = (((algebraMap F A) c) * x) * a := by rw [Algebra.commutes c x]
        _ = ((algebraMap F A) c) * (x * a) := by rw [mul_assoc]
    rw [h, map_smul, smul_eq_mul]

instance : IsScalarTower F Aᵐᵒᵖ (Dual F A) where
  smul_assoc c o f := by
    induction o using MulOpposite.rec' with
    | _ a =>
      ext x
      have hsmul : c • MulOpposite.op a = MulOpposite.op (c • a) :=
        (MulOpposite.op_smul c a).symm
      rw [hsmul]
      simp only [LinearMap.smul_apply, dual_op_smul_apply, smul_eq_mul]
      have h : (c • a) * x = c • (a * x) := by
        rw [Algebra.smul_def c a, mul_assoc, Algebra.smul_def c (a * x)]
      rw [h, map_smul, smul_eq_mul]

/-- A derivation `A → A*` for the dual bimodule structure:
`δ(yw) = y·δ(w) + δ(y)·w`. -/
def IsDualDerivation (δ : A →ₗ[F] Dual F A) : Prop :=
  ∀ y w : A, δ (y * w) = dualLeft y (δ w) + dualRight w (δ y)

/-- An inner derivation `A → A*`: `δ(y) = y·τ - τ·y`. -/
def IsInnerDualDerivation (δ : A →ₗ[F] Dual F A) : Prop :=
  ∃ τ : Dual F A, ∀ y : A, δ y = dualLeft y τ - dualRight y τ

lemma IsDualDerivation.map_one_eq_zero {δ : A →ₗ[F] Dual F A}
    (hδ : IsDualDerivation δ) : δ 1 = 0 := by
  have h := hδ 1 1
  have h1 : dualLeft (1 : A) (δ 1) = δ 1 := by
    ext x; simp only [dualLeft_apply, mul_one]
  have h2 : dualRight (1 : A) (δ 1) = δ 1 := by
    ext x; simp only [dualRight_apply, one_mul]
  rw [mul_one, h1, h2] at h
  have h' : δ 1 + 0 = δ 1 + δ 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

lemma isBimodDerivation_iff_isDualDerivation (δ : A →ₗ[F] Dual F A) :
    IsBimodDerivation (F := F) (A := A) (M := Dual F A) δ ↔ IsDualDerivation δ := by
  constructor
  · intro h y w
    exact h y w
  · intro h y w
    exact h y w

lemma isInnerDeriv_iff_isInnerDualDerivation (δ : A →ₗ[F] Dual F A) :
    IsInnerDeriv (F := F) (A := A) (M := Dual F A) δ ↔ IsInnerDualDerivation δ := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, fun y => ?_⟩
    have h := congrArg (fun L : A →ₗ[F] Dual F A => L y) hτ
    exact h
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, ?_⟩
    ext y x
    have h := congrArg (fun f : Dual F A => f x) (hτ y)
    exact h

end Dual

/-! ## Bajuk--Brešar Theorem 3.1: inner dual derivations imply 2-zpd -/

section DualCriterion

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Identity (2.1) of Bajuk--Brešar for a zpd algebra `A`: if `A` is zpd and
`φ` vanishes on two-sided zero products, then
`φ(xy,zw) + φ(wx,yz) = φ(x,yzw) + φ(wxy,z)`. -/
theorem zpd_twoSided_identity
    (hA : Zpd.IsZPDAlgebra (K := F) (A := A))
    (φ : A →ₗ[F] A →ₗ[F] F)
    (hφ : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0)
    (x y z w : A) :
    φ (x * y) (z * w) + φ (w * x) (y * z) = φ x (y * z * w) + φ (w * x * y) z := by
  have hstep : ∀ z w : A, z * w = 0 → ∀ x y : A,
      φ (w * x) (y * z) = φ (w * x * y) z := by
    intro z w hzw x y
    let ψ : A →ₗ[F] A →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y => φ (w * x) (y * z))
        (by intro x₁ x₂ y; simp only [mul_add, map_add, LinearMap.add_apply])
        (by intro c x y; simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul])
        (by intro x y₁ y₂; simp only [add_mul, map_add])
        (by intro c x y; simp only [smul_mul_assoc, map_smul])
    have hψ0 : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
      intro x y hxy
      change φ (w * x) (y * z) = 0
      apply hφ
      · rw [mul_assoc w x (y * z), ← mul_assoc x y z, hxy, zero_mul, mul_zero]
      · rw [mul_assoc y z (w * x), ← mul_assoc z w x, hzw, zero_mul, mul_zero]
    have hψ : ∀ x y : A, (Zpd.mulBilin (K := F) (A := A) x) y = 0 → ψ x y = 0 := by
      intro x y hxy
      exact hψ0 x y (by simpa [Zpd.mulBilin] using hxy)
    obtain ⟨τ, hτ⟩ := hA ψ hψ
    have hτ' : ∀ x y : A, ψ x y = τ (x * y) := by
      intro x y
      simpa [Zpd.mulBilin] using hτ x y
    have h1 : φ (w * x) (y * z) = τ (x * y) := hτ' x y
    have h2 : φ (w * x * y) z = τ (x * y) := by
      have h := hτ' (x * y) 1
      rw [mul_one] at h
      have hval : ψ (x * y) 1 = φ (w * x * y) z := by
        change φ (w * (x * y)) (1 * z) = φ (w * x * y) z
        rw [one_mul, ← mul_assoc]
      rw [hval] at h
      exact h
    rw [h1, h2]
  let H : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun z w => φ (w * x) (y * z) - φ (w * x * y) z)
      (by
        intro z₁ z₂ w
        simp only [mul_add, map_add, LinearMap.add_apply]
        abel)
      (by
        intro c z w
        simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, smul_sub, smul_eq_mul]
        ring)
      (by
        intro z w₁ w₂
        simp only [add_mul, map_add, LinearMap.add_apply]
        abel)
      (by
        intro c z w
        simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_sub, smul_eq_mul]
        ring)
  have hH0 : ∀ z w : A, z * w = 0 → H z w = 0 := by
    intro z w hzw
    change φ (w * x) (y * z) - φ (w * x * y) z = 0
    rw [hstep z w hzw x y, sub_self]
  have hH : ∀ z w : A, (Zpd.mulBilin (K := F) (A := A) z) w = 0 → H z w = 0 := by
    intro z w hzw
    exact hH0 z w (by simpa [Zpd.mulBilin] using hzw)
  obtain ⟨τH, hτH⟩ := hA H hH
  have hτH' : ∀ z w : A, H z w = τH (z * w) := by
    intro z w
    simpa [Zpd.mulBilin] using hτH z w
  have hH1 : H z w = τH (z * w) := hτH' z w
  have hH2 : H (z * w) 1 = τH (z * w) := by
    have h := hτH' (z * w) 1
    rwa [mul_one] at h
  have heq : H z w = H (z * w) 1 := by rw [hH1, ← hH2]
  dsimp only [H] at heq
  simp only [LinearMap.mk₂_apply, one_mul] at heq
  simp only [mul_assoc] at heq ⊢
  have h := sub_eq_sub_iff_add_eq_add.mp heq
  rw [add_comm (φ (w * x) (y * z)) (φ (x * y) (z * w))] at h
  exact h

/-- **Bajuk--Brešar Theorem 3.1.** If `A` is zpd and every derivation from `A`
to its dual `A*` is inner, then `A` is two-sided zero product determined. -/
theorem isTwoSidedZPDAlgebra_of_isZPD_of_dual_derivations_inner
    (hzpd : Zpd.IsZPDAlgebra (K := F) (A := A))
    (hinner : ∀ δ : A →ₗ[F] Dual F A,
      IsDualDerivation δ → IsInnerDualDerivation δ) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  intro φ hφ
  let τ₀ : A →ₗ[F] F :=
    { toFun := fun z => φ z 1
      map_add' := by
        intro z₁ z₂
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c z
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let ψ : A →ₗ[F] A →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => φ x y - φ (x * y) 1)
      (by
        intro x₁ x₂ y
        simp only [map_add, LinearMap.add_apply, add_mul]
        abel)
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_eq_mul]
        rw [mul_sub])
      (by
        intro x y₁ y₂
        simp only [map_add, LinearMap.add_apply, mul_add]
        abel)
      (by
        intro c x y
        simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_eq_mul]
        rw [mul_sub])
  let δ : A →ₗ[F] Dual F A := ψ.flip
  have hδ : IsDualDerivation δ := by
    intro y w
    ext x
    change ψ x (y * w) = ψ (x * y) w + ψ (w * x) y
    have hid := zpd_twoSided_identity hzpd φ hφ x y 1 w
    simp only [mul_one, one_mul] at hid
    dsimp only [ψ]
    change φ x (y * w) - φ (x * (y * w)) 1 =
      (φ (x * y) w - φ (x * y * w) 1) + (φ (w * x) y - φ (w * x * y) 1)
    rw [← mul_assoc x y w]
    set A' := φ (x * y) w
    set B' := φ (w * x) y
    set C' := φ x (y * w)
    set D' := φ (w * x * y) 1
    set E' := φ (x * y * w) 1
    have key : A' + B' = C' + D' := hid
    calc C' - E' = (C' + D') - (E' + D') := by abel
      _ = (A' + B') - (E' + D') := by rw [← key]
      _ = (A' - E') + (B' - D') := by abel
  obtain ⟨τ, hτ⟩ := hinner δ hδ
  refine ⟨τ + τ₀, -τ, ?_⟩
  intro x y
  have hψ : ψ x y = τ (x * y) - τ (y * x) := by
    have h := hτ y
    have hxy := congrArg (fun f : Dual F A => f x) h
    simpa only [δ, LinearMap.flip_apply, dualLeft_apply, dualRight_apply,
      LinearMap.sub_apply] using hxy
  have hsplit : φ x y = ψ x y + φ (x * y) 1 := by
    dsimp only [ψ]
    change φ x y = (φ x y - φ (x * y) 1) + φ (x * y) 1
    abel
  rw [LinearMap.add_apply, LinearMap.neg_apply, hsplit, hψ]
  dsimp only [τ₀]
  change τ (x * y) - τ (y * x) + φ (x * y) 1 = τ (x * y) + φ (x * y) 1 + -τ (y * x)
  abel

end DualCriterion

/-! ## Bajuk--Brešar Theorem 3.3: derivation images lie in the span of `a·m` with `a·m·a = 0` -/

section Obstruction

variable {F A M : Type*} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The subspace `Θ = span { a·m : a ∈ A, m ∈ M, a·m·a = 0 }` of Bajuk--Brešar
Theorem 3.3. -/
noncomputable def derivImageSpan (F A M : Type*) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    Submodule F M :=
  Submodule.span F {u : M | ∃ (a : A) (m : M), rAct a (a • m) = 0 ∧ u = a • m}

lemma mem_derivImageSpan {a : A} {m : M} (h : rAct a (a • m) = 0) :
    a • m ∈ derivImageSpan F A M :=
  Submodule.subset_span ⟨a, m, h, rfl⟩

/-- **Bajuk--Brešar Theorem 3.3** (general bimodule form): if `A` is 2-zpd, then
every derivation `δ : A → M` has image in `Θ = span {a·m : a·m·a = 0}`. -/
theorem derivation_mem_derivImageSpan_of_isTwoSidedZPD
    (hA : Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A))
    {δ : A →ₗ[F] M} (hδ : IsBimodDerivation δ) (w : A) :
    δ w ∈ derivImageSpan F A M := by
  have hker : Zpd.Z2TwoSided (K := F) (A := A) =
      LinearMap.ker (Zpd.twoSidedMulMap (K := F) (A := A)) :=
    ((Zpd.isTwoSidedZPD_iff_ker_eq (K := F) (A := A)).mp hA).symm
  have hmem : (1 : A) ⊗ₜ[F] w - w ⊗ₜ[F] (1 : A) ∈ Zpd.Z2TwoSided (K := F) (A := A) := by
    rw [hker, LinearMap.mem_ker, map_sub, Zpd.twoSidedMulMap_tmul,
      Zpd.twoSidedMulMap_tmul]
    simp only [one_mul, mul_one]
    exact sub_self (w, w)
  have hmap : ∀ z ∈ Zpd.Z2TwoSided (K := F) (A := A),
      derivTensorMap δ z ∈ derivImageSpan F A M := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro t ⟨x, y, hxy, hyx, rfl⟩
      rw [derivTensorMap_tmul]
      refine mem_derivImageSpan (a := x) (m := δ y) ?_
      have h0 : x • δ y + rAct y (δ x) = 0 := by
        rw [← hδ x y, hxy, map_zero]
      have hx : x • δ y = -(rAct y (δ x)) := eq_neg_of_add_eq_zero_left h0
      calc rAct x (x • δ y) = rAct x (-(rAct y (δ x))) := by rw [hx]
        _ = -(rAct x (rAct y (δ x))) := by
              rw [show rAct x (-(rAct y (δ x))) =
                MulOpposite.op x • (-(MulOpposite.op y • δ x)) from rfl]
              rw [smul_neg]
        _ = -(rAct (y * x) (δ x)) := by rw [rAct_rAct]
        _ = 0 := by rw [hyx, rAct_zero, neg_zero]
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ c hu
  have hm := hmap _ hmem
  have hval : derivTensorMap δ ((1 : A) ⊗ₜ[F] w - w ⊗ₜ[F] (1 : A)) = δ w := by
    rw [map_sub, derivTensorMap_tmul, derivTensorMap_tmul, one_smul,
      hδ.map_one_eq_zero, smul_zero, sub_zero]
  rwa [hval] at hm

end Obstruction

/-! ## Separability idempotents plus zpd give 2-zpd (Theorem 3.1 + HH¹ vanishing) -/

section SeparabilityDual

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- **Theorem 3.1 with a separability idempotent.**  A zpd algebra `A` that has
a finite separability idempotent is 2-zpd: the idempotent makes every derivation
`A → A*` inner (`derivation_isInner_of_separabilityIdempotent`), and Theorem 3.1
then applies. -/
theorem isTwoSidedZPDAlgebra_of_isZPD_of_separabilityIdempotent
    (hzpd : Zpd.IsZPDAlgebra (K := F) (A := A))
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x)) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  refine isTwoSidedZPDAlgebra_of_isZPD_of_dual_derivations_inner hzpd ?_
  intro δ hδ
  have hδb : IsBimodDerivation (F := F) (A := A) (M := Dual F A) δ :=
    (isBimodDerivation_iff_isDualDerivation δ).mpr hδ
  have hInner : IsInnerDeriv (F := F) (A := A) (M := Dual F A) δ :=
    derivation_isInner_of_separabilityIdempotent (M := Dual F A) hmul htwist δ hδb
  exact (isInnerDeriv_iff_isInnerDualDerivation δ).mp hInner

/-- Packaged form: a zpd algebra with a separability idempotent is 2-zpd. -/
theorem isTwoSidedZPDAlgebra_of_isZPD_of_hasSeparabilityIdempotent
    (hzpd : Zpd.IsZPDAlgebra (K := F) (A := A))
    (h : HasSeparabilityIdempotent F A) :
    Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  obtain ⟨n, p, q, hmul, htwist⟩ := h
  exact isTwoSidedZPDAlgebra_of_isZPD_of_separabilityIdempotent hzpd hmul htwist

end SeparabilityDual

/-! ## Corollary 3.4: derivations `A → A` have image in the square-zero span -/

section RegularObstruction

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The linear span of the square-zero elements of `A`. -/
noncomputable def squareZeroSpan (F A : Type*) [Field F] [Ring A] [Algebra F A] :
    Submodule F A :=
  Submodule.span F {x : A | x * x = 0}

/-- **Bajuk--Brešar Corollary 3.4.** In a 2-zpd algebra every derivation
`A → A` has image in the linear span of the square-zero elements. -/
theorem derivation_mem_squareZeroSpan_of_isTwoSidedZPD
    (hA : Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A))
    (δ : A →ₗ[F] A) (hδ : ∀ x y : A, δ (x * y) = x * δ y + δ x * y) (w : A) :
    δ w ∈ squareZeroSpan F A := by
  have hδb : IsBimodDerivation (F := F) (A := A) (M := A) δ := by
    intro x y
    exact hδ x y
  have hm := derivation_mem_derivImageSpan_of_isTwoSidedZPD hA hδb w
  refine Submodule.span_le.mpr ?_ hm
  rintro u ⟨a, m, hama, rfl⟩
  change a • m ∈ squareZeroSpan F A
  have hmem : a • m ∈ Submodule.span F {x : A | x * x = 0} := by
    apply Submodule.subset_span
    show (a • m) * (a • m) = 0
    change (a * m) * (a * m) = 0
    have h0 : (a * m) * a = 0 := hama
    calc (a * m) * (a * m) = ((a * m) * a) * m := (mul_assoc (a * m) a m).symm
      _ = 0 := by rw [h0, zero_mul]
  exact hmem

end RegularObstruction


/-! ## Degree-two Hochschild cohomology: every 2-cocycle is a coboundary -/

section DegreeTwo

variable {F A M : Type*} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The degree-two Hochschild cocycle equation for `ψ : A → A → M`:
`a·ψ(b,c) - ψ(ab,c) + ψ(a,bc) - ψ(a,b)·c = 0` for all `a,b,c`. -/
def IsTwoCocycle (ψ : A →ₗ[F] A →ₗ[F] M) : Prop :=
  ∀ a b c : A,
    a • ψ b c - ψ (a * b) c + ψ a (b * c) - rAct c (ψ a b) = 0

/-- A `2`-cochain is a `2`-coboundary if it is `d1` of a `1`-cochain. -/
def IsCoboundary (ψ : A →ₗ[F] A →ₗ[F] M) : Prop :=
  ∃ φ : A →ₗ[F] M, d1 φ = ψ

/-- The contracting `1`-cochain `a ↦ ∑ i, p i • ψ(q i, a)` of a separability
idempotent. -/
noncomputable def contractCochain {n : ℕ} (p q : Fin n → A)
    (ψ : A →ₗ[F] A →ₗ[F] M) : A →ₗ[F] M where
  toFun a := ∑ i, p i • ψ (q i) a
  map_add' a b := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' k a := by
    simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [SMulCommClass.smul_comm (p i) k (ψ (q i) a)]

/-- **`HH²(A,M) = 0` for an algebra with a separability idempotent**: every
degree-two cocycle is the Hochschild coboundary `d1 φ` of the contracting
cochain `φ(a) = ∑ i, p i • ψ(q i, a)`. -/
theorem twoCocycle_eq_d1_contractCochain
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))
    (ψ : A →ₗ[F] A →ₗ[F] M) (hψ : IsTwoCocycle ψ) :
    d1 (contractCochain p q ψ) = ψ := by
  ext a b
  rw [d1_apply]
  have hA : a • (contractCochain p q ψ) b =
      ∑ i, (a * p i) • ψ (q i) b := by
    change a • (∑ i, p i • ψ (q i) b) = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul]
  have hTw : (∑ i, (a * p i) • ψ (q i) b) =
      ∑ i, p i • ψ (q i * a) b := by
    let T : A ⊗[F] A →ₗ[F] M :=
      TensorProduct.lift
        (LinearMap.mk₂ F (fun u v : A => u • ψ v b)
          (by intro u₁ u₂ v; rw [add_smul])
          (by intro k u v; exact smul_assoc k u (ψ v b))
          (by intro u v₁ v₂; simp only [map_add, LinearMap.add_apply, smul_add])
          (by intro k u v; rw [map_smul]; exact SMulCommClass.smul_comm u k (ψ v b)))
    have hT_tmul : ∀ u v : A, T (u ⊗ₜ[F] v) = u • ψ v b := by
      intro u v
      simp [T]
    have h := congrArg T (htwist a)
    simpa only [map_sum, hT_tmul] using h
  have hB : (contractCochain p q ψ) (a * b) =
      ∑ i, p i • ψ (q i) (a * b) := rfl
  have hC : rAct b ((contractCochain p q ψ) a) =
      ∑ i, p i • rAct b (ψ (q i) a) := by
    change rAct b (∑ i, p i • ψ (q i) a) = _
    rw [rAct, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (smul_rAct (p i) b (ψ (q i) a)).symm
  rw [hA, hTw, hB, hC, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      p i • ψ (q i * a) b - p i • ψ (q i) (a * b) +
        p i • rAct b (ψ (q i) a) = p i • (q i • ψ a b) := by
    intro i
    have h0 := hψ (q i) a b
    have hT : ψ (q i * a) b - ψ (q i) (a * b) + rAct b (ψ (q i) a) =
        q i • ψ a b := by
      have h0' : q i • ψ a b - ψ (q i * a) b + ψ (q i) (a * b) =
          rAct b (ψ (q i) a) := by
        have hplus := congrArg (fun t => t + rAct b (ψ (q i) a)) h0
        rw [zero_add, sub_add_cancel] at hplus
        exact hplus
      have h1 : q i • ψ a b - (ψ (q i * a) b - ψ (q i) (a * b) +
          rAct b (ψ (q i) a)) = 0 := by
        calc q i • ψ a b - (ψ (q i * a) b - ψ (q i) (a * b) +
              rAct b (ψ (q i) a))
            = (q i • ψ a b - ψ (q i * a) b + ψ (q i) (a * b)) -
                rAct b (ψ (q i) a) := by abel
          _ = 0 := by rw [h0', sub_self]
      exact (sub_eq_zero.mp h1).symm
    calc p i • ψ (q i * a) b - p i • ψ (q i) (a * b) +
          p i • rAct b (ψ (q i) a)
        = p i • (ψ (q i * a) b - ψ (q i) (a * b) + rAct b (ψ (q i) a)) := by
            rw [smul_add, smul_sub]
      _ = p i • (q i • ψ a b) := by rw [hT]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  calc (∑ i, p i • q i • ψ a b) = ∑ i, (p i * q i) • ψ a b := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← mul_smul]
    _ = (∑ i, p i * q i) • ψ a b := by rw [Finset.sum_smul]
    _ = ψ a b := by rw [hmul, one_smul]

/-- Packaged HH² vanishing: every `2`-cocycle is a coboundary when `A` has a
separability idempotent. -/
theorem isCoboundary_of_isTwoCocycle_of_separabilityIdempotent
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))
    (ψ : A →ₗ[F] A →ₗ[F] M) (hψ : IsTwoCocycle ψ) :
    IsCoboundary ψ :=
  ⟨contractCochain p q ψ, twoCocycle_eq_d1_contractCochain hmul htwist ψ hψ⟩

end DegreeTwo


/-! ## Square-zero extensions: derivations are splittings, inner derivations are conjugations -/

section SquareZeroExtension

variable {F A M : Type*} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup M] [Module F M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower F A M] [IsScalarTower F Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

/-- The multiplication of the trivial (square-zero) extension `A ⋉ M`:
`(x, m) * (x', m') = (x x', x · m' + m · x')`. -/
def trivMul (x y : A × M) : A × M :=
  (x.1 * y.1, x.1 • y.2 + rAct y.1 x.2)

/-- The graph `a ↦ (a, δ a)` of a linear map `δ : A → M` in `A ⋉ M`. -/
def derivGraph (δ : A →ₗ[F] M) (a : A) : A × M := (a, δ a)

/-- The graph of `δ` is multiplicative in `A ⋉ M` iff `δ` is a derivation. -/
lemma trivMul_derivGraph_iff (δ : A →ₗ[F] M) :
    (∀ a b : A, trivMul (derivGraph δ a) (derivGraph δ b) = derivGraph δ (a * b)) ↔
      IsBimodDerivation δ := by
  constructor
  · intro h a b
    have hh := congrArg Prod.snd (h a b)
    exact hh.symm
  · intro h a b
    apply Prod.ext
    · rfl
    · change a • δ b + rAct b (δ a) = δ (a * b)
      exact (h a b).symm

/-- Conjugation by the unit `(1, m)` in `A ⋉ M` subtracts the inner derivation
`a ↦ a·m - m·a`. -/
lemma conj_trivMul (m : M) (x : A × M) :
    trivMul (trivMul (1, m) x) (1, -m) =
      (x.1, x.2 - innerDeriv F (A := A) m x.1) := by
  rcases x with ⟨a, y⟩
  apply Prod.ext
  · simp only [trivMul, one_mul, mul_one]
  · simp only [trivMul, one_mul, one_smul, innerDeriv_apply, rAct_one]
    rw [smul_neg]
    abel

/-- Conjugating the graph of `δ` by `(1, m)` gives the graph of
`δ - innerDeriv m`. -/
lemma conj_derivGraph (m : M) (δ : A →ₗ[F] M) (a : A) :
    trivMul (trivMul (1, m) (derivGraph δ a)) (1, -m) =
      derivGraph (δ - innerDeriv F (A := A) m) a := by
  rw [conj_trivMul (F := F) (A := A) m (derivGraph δ a)]
  apply Prod.ext
  · rfl
  · change δ a - innerDeriv F (A := A) m a =
      (δ - innerDeriv F (A := A) m) a
    rw [LinearMap.sub_apply]

/-- A derivation `A → M` is inner iff its graph in `A ⋉ M` is conjugate to the
zero-derivation graph by a unit `1 + (0, m)`. -/
theorem isInnerDeriv_iff_conj_derivGraph_eq_zero (δ : A →ₗ[F] M) :
    IsInnerDeriv (F := F) (A := A) (M := M) δ ↔
      ∃ m : M, ∀ a : A,
        trivMul (trivMul (1, m) (derivGraph δ a)) (1, -m) =
          derivGraph (0 : A →ₗ[F] M) a := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun a => ?_⟩
    rw [conj_derivGraph (F := F) (A := A) m (innerDeriv F (A := A) m) a]
    have hzero : innerDeriv F (A := A) m - innerDeriv F (A := A) m = 0 :=
      sub_self (innerDeriv F (A := A) m)
    rw [hzero]
  · rintro ⟨m, h⟩
    refine ⟨m, ?_⟩
    ext a
    have ha := h a
    rw [conj_derivGraph (F := F) (A := A) m δ a] at ha
    have h2 := congrArg Prod.snd ha
    change (δ - innerDeriv F (A := A) m) a = 0 at h2
    exact sub_eq_zero.mp h2

/-- With a separability idempotent, every derivation splitting is conjugate to
the zero splitting (the square-zero-extension form of Wedderburn--Malcev /
HH¹ vanishing). -/
theorem exists_conj_derivGraph_eq_zero_of_separabilityIdempotent
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))
    (δ : A →ₗ[F] M) (hδ : IsBimodDerivation δ) :
    ∃ m : M, ∀ a : A,
      trivMul (trivMul (1, m) (derivGraph δ a)) (1, -m) =
        derivGraph (0 : A →ₗ[F] M) a := by
  have hi := derivation_isInner_of_separabilityIdempotent hmul htwist δ hδ
  exact (isInnerDeriv_iff_conj_derivGraph_eq_zero δ).mp hi

end SquareZeroExtension


/-! ## Commutators lie in the square-zero span of a 2-zpd algebra -/

section Commutator

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The inner derivation `x ↦ x * b - b * x` of `A`. -/
def commutatorDeriv (b : A) : A →ₗ[F] A where
  toFun x := x * b - b * x
  map_add' x y := by
    rw [add_mul, mul_add]
    abel
  map_smul' c x := by
    change (c • x) * b - b * (c • x) = c • (x * b - b * x)
    rw [smul_mul_assoc, mul_smul_comm c b x, smul_sub]

@[simp]
lemma commutatorDeriv_apply (b x : A) :
    commutatorDeriv (F := F) b x = x * b - b * x := rfl

lemma commutatorDeriv_isDerivation (b : A) :
    ∀ x y : A, commutatorDeriv (F := F) b (x * y) =
      x * commutatorDeriv (F := F) b y + commutatorDeriv (F := F) b x * y := by
  intro x y
  simp only [commutatorDeriv_apply]
  rw [mul_sub, sub_mul, ← mul_assoc x y b, ← mul_assoc x b y, mul_assoc b x y]
  abel

/-- **Corollary 3.4 for inner derivations**: in a 2-zpd algebra every
commutator `a * b - b * a` lies in the span of the square-zero elements. -/
theorem commutator_mem_squareZeroSpan_of_isTwoSidedZPD
    (hA : Zpd.IsTwoSidedZPDAlgebra (K := F) (A := A)) (a b : A) :
    a * b - b * a ∈ squareZeroSpan F A := by
  have h := derivation_mem_squareZeroSpan_of_isTwoSidedZPD hA
    (commutatorDeriv (F := F) b) (commutatorDeriv_isDerivation b) a
  simpa only [commutatorDeriv_apply] using h

/-- For a zpd algebra with a separability idempotent, every commutator lies in
the span of the square-zero elements. -/
theorem commutator_mem_squareZeroSpan_of_isZPD_of_hasSeparabilityIdempotent
    (hzpd : Zpd.IsZPDAlgebra (K := F) (A := A))
    (hsep : HasSeparabilityIdempotent F A) (a b : A) :
    a * b - b * a ∈ squareZeroSpan F A :=
  commutator_mem_squareZeroSpan_of_isTwoSidedZPD
    (isTwoSidedZPDAlgebra_of_isZPD_of_hasSeparabilityIdempotent hzpd hsep) a b

/-- Explicit regular-module form of HH¹ vanishing: with a separability
idempotent, every `F`-linear derivation `A → A` is inner. -/
theorem derivation_self_eq_innerDeriv_of_separabilityIdempotent
    {n : ℕ} {p q : Fin n → A}
    (hmul : ∑ i, p i * q i = 1)
    (htwist : ∀ x : A,
      (∑ i, (x * p i) ⊗ₜ[F] q i) = ∑ i, p i ⊗ₜ[F] (q i * x))
    (δ : A →ₗ[F] A)
    (hδ : ∀ x y : A, δ (x * y) = x * δ y + δ x * y) :
    ∃ m : A, δ = innerDeriv F (A := A) (M := A) m := by
  have hδb : IsBimodDerivation (F := F) (A := A) (M := A) δ := by
    intro x y
    exact hδ x y
  exact derivation_isInner_of_separabilityIdempotent (M := A) hmul htwist δ hδb

end Commutator

end ZpdHoch
