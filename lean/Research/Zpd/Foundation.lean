import Mathlib

/-!
# Algebraic zpd derived layer

Scratch formalization for the derived notions around zero-product determined
algebras over a field, over the Mathlib non-unital, non-associative algebra
typeclass idiom:
`[Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## Generic bilinear multiplication and Z₂ -/

/-- The set of pure tensors `x ⊗ y` with `μ x y = 0`. -/
def zeroProductSet (μ : A →ₗ[K] A →ₗ[K] A) : Set (A ⊗[K] A) :=
  {t | ∃ x y : A, μ x y = 0 ∧ t = x ⊗ₜ[K] y}

/-- The zero-product tensor span `Z₂(μ) = span {x ⊗ y | μ x y = 0}`. -/
noncomputable def Z2 (μ : A →ₗ[K] A →ₗ[K] A) : Submodule K (A ⊗[K] A) :=
  Submodule.span K (zeroProductSet μ)

@[simp]
lemma mem_zeroProductSet {μ : A →ₗ[K] A →ₗ[K] A} {t : A ⊗[K] A} :
    t ∈ zeroProductSet μ ↔ ∃ x y : A, μ x y = 0 ∧ t = x ⊗ₜ[K] y := Iff.rfl

lemma tmul_mem_Z2 {μ : A →ₗ[K] A →ₗ[K] A} {x y : A} (h : μ x y = 0) :
    x ⊗ₜ[K] y ∈ Z2 μ :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The multiplication map `A ⊗ A → A` induced by a bilinear multiplication `μ`. -/
noncomputable def tensorMul (μ : A →ₗ[K] A →ₗ[K] A) : A ⊗[K] A →ₗ[K] A :=
  TensorProduct.lift μ

@[simp]
lemma tensorMul_tmul (μ : A →ₗ[K] A →ₗ[K] A) (x y : A) :
    tensorMul μ (x ⊗ₜ[K] y) = μ x y :=
  rfl

lemma Z2_le_ker_tensorMul (μ : A →ₗ[K] A →ₗ[K] A) :
    Z2 μ ≤ LinearMap.ker (tensorMul μ) := by
  rw [Z2, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  simpa using hxy

/-- Brešar Definition 1.1 for a fixed bilinear multiplication. -/
def IsZPD (μ : A →ₗ[K] A →ₗ[K] A) : Prop :=
  ∀ φ : A →ₗ[K] A →ₗ[K] K,
    (∀ x y : A, μ x y = 0 → φ x y = 0) →
    ∃ τ : A →ₗ[K] K, ∀ x y : A, φ x y = τ (μ x y)

/-- The multiplication bilinear map of the ambient algebra. -/
abbrev mulBilin : A →ₗ[K] A →ₗ[K] A := LinearMap.mul K A

/-- The multiplication map `A ⊗[K] A → A`; defeq to `LinearMap.mul' K A`. -/
noncomputable abbrev mulMap : A ⊗[K] A →ₗ[K] A := LinearMap.mul' K A

@[simp]
lemma mulMap_tmul (x y : A) : mulMap (K := K) (A := A) (x ⊗ₜ[K] y) = x * y :=
  LinearMap.mul'_apply

/-- The ambient zpd predicate of the algebra. -/
def IsZPDAlgebra : Prop := IsZPD (mulBilin (K := K) (A := A))

/-- The ambient zero-product tensor span `Z₂(A)`. -/
noncomputable def Z2Algebra : Submodule K (A ⊗[K] A) := Z2 (mulBilin (K := K) (A := A))

lemma tensorMul_mulBilin_eq_mulMap :
    tensorMul (mulBilin (K := K) (A := A)) = mulMap (K := K) (A := A) := rfl

lemma Z2Algebra_eq_span :
    Z2Algebra (K := K) (A := A) =
      Submodule.span K {t : A ⊗[K] A | ∃ x y : A, x * y = 0 ∧ t = x ⊗ₜ[K] y} := rfl

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## Lie and Jordan products -/

/-- The Lie commutator product `[x, y] = x * y - y * x` as a bilinear map. -/
def lieBilin : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mul K A - (LinearMap.mul K A).flip

/-- The Jordan product `x ∘ y = x * y + y * x` as a bilinear map. -/
def jordanBilin : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mul K A + (LinearMap.mul K A).flip

@[simp]
lemma lieBilin_apply (x y : A) : lieBilin (K := K) x y = x * y - y * x := by
  simp [lieBilin]

@[simp]
lemma jordanBilin_apply (x y : A) : jordanBilin (K := K) x y = x * y + y * x := by
  simp [jordanBilin]

lemma tensorMul_lieBilin_tmul (x y : A) :
    tensorMul (lieBilin (K := K) (A := A)) (x ⊗ₜ[K] y) = x * y - y * x := by
  rw [tensorMul_tmul, lieBilin_apply]

lemma tensorMul_jordanBilin_tmul (x y : A) :
    tensorMul (jordanBilin (K := K) (A := A)) (x ⊗ₜ[K] y) = x * y + y * x := by
  rw [tensorMul_tmul, jordanBilin_apply]

/-- `A` is zero Lie product determined (Brešar Definition 3.6), expressed as zpd
for the commutator bilinear map. -/
def IsZLPDAlgebra : Prop := IsZPD (lieBilin (K := K) (A := A))

/-- `A` is zero Jordan product determined (Brešar Definition 3.14), expressed as zpd
for the Jordan bilinear map. -/
def IsZJPDAlgebra : Prop := IsZPD (jordanBilin (K := K) (A := A))

/-- The Lie zero-product tensor span. -/
noncomputable def Z2Lie : Submodule K (A ⊗[K] A) := Z2 (lieBilin (K := K) (A := A))

/-- The Jordan zero-product tensor span. -/
noncomputable def Z2Jordan : Submodule K (A ⊗[K] A) := Z2 (jordanBilin (K := K) (A := A))

/-! ## Two-sided zero products (2-zpd) -/

/-- Two-sided zero-product tensor span:
`span {x ⊗ y | x * y = 0 and y * x = 0}`. -/
noncomputable def Z2TwoSided : Submodule K (A ⊗[K] A) :=
  Submodule.span K {t : A ⊗[K] A | ∃ x y : A, x * y = 0 ∧ y * x = 0 ∧ t = x ⊗ₜ[K] y}

/-- The pair of multiplication maps `t ↦ (mul t, mul (comm t))`. -/
noncomputable def twoSidedMulMap : A ⊗[K] A →ₗ[K] A × A :=
  (tensorMul (mulBilin (K := K) (A := A))).prod
    ((tensorMul (mulBilin (K := K) (A := A))).comp (TensorProduct.comm K A A).toLinearMap)

@[simp]
lemma twoSidedMulMap_tmul (x y : A) :
    twoSidedMulMap (K := K) (A := A) (x ⊗ₜ[K] y) = (x * y, y * x) := by
  simp [twoSidedMulMap]

/-- Bajuk--Brešar Definition 1.1: two-sided zero product determined. -/
def IsTwoSidedZPDAlgebra : Prop :=
  ∀ φ : A →ₗ[K] A →ₗ[K] K,
    (∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0) →
    ∃ τ₁ τ₂ : A →ₗ[K] K, ∀ x y : A, φ x y = τ₁ (x * y) + τ₂ (y * x)

/-! ## Zero-product balancedness -/

/-- Gardella--Thiel Definition 2.6: `a*b ⊗ c - a ⊗ b*c ∈ Z₂(A)` for all `a,b,c`. -/
def IsZeroProductBalanced : Prop :=
  ∀ a b c : A, (a * b) ⊗ₜ[K] c - a ⊗ₜ[K] (b * c) ∈ Z2Algebra (K := K) (A := A)

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## f-zpd for multilinear polynomials -/

/-- `A` is `f`-zpd for a multilinear form `f : Aᵐ → A` (the evaluation of a
multilinear polynomial). This is Bajuk--Brešar--Fagundes--Ioppolo Definition 1.1. -/
def IsFZPD (m : ℕ) (f : MultilinearMap (RingHom.id K) (fun _ : Fin m => A) A) : Prop :=
  ∀ φ : MultilinearMap (RingHom.id K) (fun _ : Fin m => A) K,
    (∀ a : Fin m → A, f a = 0 → φ a = 0) →
    ∃ τ : A →ₗ[K] K, ∀ a : Fin m → A, φ a = τ (f a)

/-- Any multilinear polynomial identically zero on `A` makes `A` f-zpd. -/
lemma isFZPD_of_forall_apply_eq_zero {m : ℕ}
    {f : MultilinearMap (RingHom.id K) (fun _ : Fin m => A) A}
    (hf : ∀ a : Fin m → A, f a = 0) : IsFZPD m f := by
  intro φ hφ
  refine ⟨0, ?_⟩
  intro a
  have hzero : φ a = 0 := hφ a (hf a)
  simp [hzero]

/-- The multilinear form `(x, y) ↦ x * y` of multiplication. -/
def mulMultilinear : MultilinearMap (RingHom.id K) (fun _ : Fin 2 => A) A :=
  MultilinearMap.mk'
    (fun m : Fin 2 → A => m 0 * m 1)
    (fun m i x y => by
      fin_cases i <;> simp [add_mul, mul_add])
    (fun m i c x => by
      fin_cases i
      · simp [show (c • x) * m 1 = c • (x * m 1) from by
          simpa using (IsScalarTower.smul_assoc c x (m 1))]
      · simp [show m 0 * (c • x) = c • (m 0 * x) from by
          simpa using (SMulCommClass.smul_comm c (m 0) x).symm])

@[simp]
lemma mulMultilinear_apply (m : Fin 2 → A) :
    mulMultilinear (K := K) (A := A) m = m 0 * m 1 := rfl

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## Multiplication-map criterion -/

/-- For a bilinear multiplication `μ`, zpd is equivalent to
`ker (μ : A ⊗ A → A) = Z₂(μ)`. -/
theorem isZPD_iff_ker_eq (μ : A →ₗ[K] A →ₗ[K] A) :
    IsZPD μ ↔ LinearMap.ker (tensorMul μ) = Z2 μ := by
  constructor
  · intro h
    refine le_antisymm ?_ (Z2_le_ker_tensorMul μ)
    intro z hz
    by_contra hzZ
    obtain ⟨f, hfz, hfker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2 μ) hzZ
        (inferInstance : Module.Projective K ((A ⊗[K] A) ⧸ Z2 μ))
    have hfZ : ∀ y ∈ Z2 μ, f y = 0 := by
      intro y hy
      have hmem : f y ∈ (Z2 μ).map f := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [hfker] at hmem
      simpa using hmem
    let φ : A →ₗ[K] A →ₗ[K] K := TensorProduct.curry f
    have hφ : ∀ x y, φ x y = f (x ⊗ₜ[K] y) := by
      intro x y
      rfl
    have hφzero : ∀ x y, μ x y = 0 → φ x y = 0 := by
      intro x y hxy
      rw [hφ]
      exact hfZ _ (tmul_mem_Z2 hxy)
    obtain ⟨τ, hτ⟩ := h φ hφzero
    have hfeq : f = τ.comp (tensorMul μ) := by
      apply TensorProduct.ext'
      intro x y
      rw [← hφ, hτ]
      simp [LinearMap.comp_apply]
    have hfz0 : f z = 0 := by
      rw [hfeq, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
    exact hfz hfz0
  · intro hker φ hzero
    let Φ : A ⊗[K] A →ₗ[K] K := TensorProduct.lift φ
    have hΦt : ∀ x y, Φ (x ⊗ₜ[K] y) = φ x y := by
      intro x y
      simp [Φ]
    have hZ2ker : Z2 μ ≤ LinearMap.ker Φ := by
      rw [Z2, Submodule.span_le]
      rintro t ⟨x, y, hxy, rfl⟩
      simpa [hΦt] using hzero x y hxy
    have hkerΦ : LinearMap.ker (tensorMul μ) ≤ LinearMap.ker Φ := by
      simpa [hker] using hZ2ker
    let q := (LinearMap.ker (tensorMul μ)).liftQ Φ hkerΦ
    let e := (tensorMul μ).quotKerEquivRange
    let τrange : LinearMap.range (tensorMul μ) →ₗ[K] K := q.comp e.symm.toLinearMap
    obtain ⟨τ, hτ⟩ := LinearMap.exists_extend τrange
    refine ⟨τ, ?_⟩
    intro x y
    let r : LinearMap.range (tensorMul μ) :=
      ⟨μ x y, ⟨x ⊗ₜ[K] y, by simp [tensorMul]⟩⟩
    have hτr : τ (μ x y) = τrange r := by
      have h := congr($hτ r)
      simpa [LinearMap.comp_apply] using h
    have he_apply : e (Submodule.Quotient.mk (x ⊗ₜ[K] y)) = r := by
      ext
      simp [e, r]
    have he : e.symm r = Submodule.Quotient.mk (x ⊗ₜ[K] y) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he_apply]
    calc φ x y = q (e.symm r) := by
          rw [he]
          simp [q, hΦt]
      _ = τrange r := rfl
      _ = τ (μ x y) := hτr.symm

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The induced multiplication map `(A ⊗ A) / Z₂ → A`. -/
noncomputable def quotientMul (μ : A →ₗ[K] A →ₗ[K] A) :
    (A ⊗[K] A) ⧸ Z2 μ →ₗ[K] A :=
  (Z2 μ).liftQ (tensorMul μ) (Z2_le_ker_tensorMul μ)

@[simp]
lemma quotientMul_apply_mk (μ : A →ₗ[K] A →ₗ[K] A) (t : A ⊗[K] A) :
    quotientMul μ (Submodule.Quotient.mk t) = tensorMul μ t :=
  rfl

/-- Criterion: `μ` is zpd iff the induced quotient map is injective. -/
theorem isZPD_iff_injective_quotient (μ : A →ₗ[K] A →ₗ[K] A) :
    IsZPD μ ↔ Function.Injective (quotientMul μ) := by
  rw [isZPD_iff_ker_eq]
  constructor
  · intro h
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' (p := Z2 μ) (tensorMul μ) h.symm
  · intro hinj
    have hbot : (LinearMap.ker (tensorMul μ)).map (Submodule.mkQ (Z2 μ)) = ⊥ := by
      rw [← Submodule.ker_liftQ (p := Z2 μ) (f := tensorMul μ) (Z2_le_ker_tensorMul μ)]
      exact LinearMap.ker_eq_bot.mpr hinj
    have hle : LinearMap.ker (tensorMul μ) ≤ Z2 μ := by
      rw [← Submodule.ker_mkQ (p := Z2 μ)]
      exact Submodule.map_le_iff_le_comap.mp (le_of_eq hbot)
    exact le_antisymm hle (Z2_le_ker_tensorMul μ)

/-- Ambient zpd iff the induced map `(A ⊗ A) / Z₂(A) → A` is injective. -/
theorem isZPDAlgebra_iff_injective_quotientMul :
    IsZPDAlgebra (K := K) (A := A) ↔
      Function.Injective (quotientMul (mulBilin (K := K) (A := A))) :=
  isZPD_iff_injective_quotient _

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

theorem isZLPD_iff_ker_eq :
    IsZLPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (tensorMul (lieBilin (K := K) (A := A))) = Z2Lie (K := K) (A := A) :=
  isZPD_iff_ker_eq _

theorem isZJPD_iff_ker_eq :
    IsZJPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (tensorMul (jordanBilin (K := K) (A := A))) = Z2Jordan (K := K) (A := A) :=
  isZPD_iff_ker_eq _

/-! ## Two-sided tensor criterion -/

lemma Z2TwoSided_le_ker_twoSidedMulMap :
    Z2TwoSided (K := K) (A := A) ≤ LinearMap.ker (twoSidedMulMap (K := K) (A := A)) := by
  rw [Z2TwoSided, Submodule.span_le]
  rintro t ⟨x, y, hxy, hyx, rfl⟩
  simp [hxy, hyx]

theorem isTwoSidedZPD_iff_ker_eq :
    IsTwoSidedZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (twoSidedMulMap (K := K) (A := A)) = Z2TwoSided (K := K) (A := A) := by
  constructor
  · intro h
    refine le_antisymm ?_ Z2TwoSided_le_ker_twoSidedMulMap
    intro z hz
    by_contra hzZ
    obtain ⟨f, hfz, hfker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2TwoSided (K := K) (A := A)) hzZ
        (inferInstance : Module.Projective K ((A ⊗[K] A) ⧸ Z2TwoSided (K := K) (A := A)))
    have hfZ : ∀ y ∈ Z2TwoSided (K := K) (A := A), f y = 0 := by
      intro y hy
      have hmem : f y ∈ (Z2TwoSided (K := K) (A := A)).map f :=
        Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [hfker] at hmem
      simpa using hmem
    let φ : A →ₗ[K] A →ₗ[K] K := TensorProduct.curry f
    have hφ : ∀ x y, φ x y = f (x ⊗ₜ[K] y) := by
      intro x y; rfl
    have hφzero : ∀ x y, x * y = 0 → y * x = 0 → φ x y = 0 := by
      intro x y hxy hyx
      rw [hφ]
      apply hfZ
      exact Submodule.subset_span ⟨x, y, hxy, hyx, rfl⟩
    obtain ⟨τ₁, τ₂, hτ⟩ := h φ hφzero
    let g : A ⊗[K] A →ₗ[K] K :=
      τ₁.comp ((LinearMap.fst K A A).comp (twoSidedMulMap (K := K) (A := A))) +
      τ₂.comp ((LinearMap.snd K A A).comp (twoSidedMulMap (K := K) (A := A)))
    have hfg : f = g := by
      apply TensorProduct.ext'
      intro x y
      rw [← hφ, hτ]
      simp [g, LinearMap.comp_apply]
    have hfz0 : f z = 0 := by
      rw [hfg]
      have hz0 : twoSidedMulMap (K := K) (A := A) z = 0 := LinearMap.mem_ker.mp hz
      simp [g, LinearMap.comp_apply, hz0]
    exact hfz hfz0
  · intro hker φ hzero
    let Φ : A ⊗[K] A →ₗ[K] K := TensorProduct.lift φ
    have hΦt : ∀ x y, Φ (x ⊗ₜ[K] y) = φ x y := by
      intro x y
      simp [Φ]
    have hZ2ker : Z2TwoSided (K := K) (A := A) ≤ LinearMap.ker Φ := by
      rw [Z2TwoSided, Submodule.span_le]
      rintro t ⟨x, y, hxy, hyx, rfl⟩
      simpa [hΦt] using hzero x y hxy hyx
    have hkerΦ : LinearMap.ker (twoSidedMulMap (K := K) (A := A)) ≤ LinearMap.ker Φ := by
      simpa [hker] using hZ2ker
    let T := twoSidedMulMap (K := K) (A := A)
    let q := (LinearMap.ker T).liftQ Φ hkerΦ
    let e := T.quotKerEquivRange
    let Λrange : LinearMap.range T →ₗ[K] K := q.comp e.symm.toLinearMap
    obtain ⟨L, hL⟩ := LinearMap.exists_extend Λrange
    let τ₁ : A →ₗ[K] K := L.comp (LinearMap.inl K A A)
    let τ₂ : A →ₗ[K] K := L.comp (LinearMap.inr K A A)
    refine ⟨τ₁, τ₂, ?_⟩
    intro x y
    let r : LinearMap.range T :=
      ⟨(x * y, y * x), ⟨x ⊗ₜ[K] y, by simp [T]⟩⟩
    have hLr : L (x * y, y * x) = Λrange r := by
      have h := congr($hL r)
      simpa [LinearMap.comp_apply] using h
    have he_apply : e (Submodule.Quotient.mk (x ⊗ₜ[K] y)) = r := by
      apply Subtype.ext
      change T (x ⊗ₜ[K] y) = (x * y, y * x)
      simp [T]
    have he : e.symm r = Submodule.Quotient.mk (x ⊗ₜ[K] y) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he_apply]
    have hsplit : L (x * y, y * x) = τ₁ (x * y) + τ₂ (y * x) := by
      have hp : ((x * y, y * x) : A × A) = (x * y, 0) + (0, y * x) := by ext <;> simp
      rw [hp, map_add]
      simp [τ₁, τ₂, LinearMap.comp_apply]
    have hval : Λrange r = φ x y := by
      calc Λrange r = q (e.symm r) := rfl
        _ = q (Submodule.Quotient.mk (x ⊗ₜ[K] y)) := by rw [he]
        _ = φ x y := by simp [q, hΦt]
    calc φ x y = L (x * y, y * x) := hval.symm.trans hLr.symm
      _ = τ₁ (x * y) + τ₂ (y * x) := hsplit

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## Balancedness: functional form and elementary lemmas -/

/-- A zero-product balanced algebra satisfies `φ(a*b,c) = φ(a,b*c)` for every
zero-product preserving bilinear map into any vector space. -/
lemma balanced_apply_eq {V : Type*} [AddCommGroup V] [Module K V]
    (hbal : IsZeroProductBalanced (K := K) (A := A))
    (φ : A →ₗ[K] A →ₗ[K] V)
    (hzero : ∀ x y : A, x * y = 0 → φ x y = 0) (a b c : A) :
    φ (a * b) c = φ a (b * c) := by
  let Φ : A ⊗[K] A →ₗ[K] V := TensorProduct.lift φ
  have hΦt : ∀ x y : A, Φ (x ⊗ₜ[K] y) = φ x y := by
    intro x y
    simp [Φ]
  have hkill : ∀ t ∈ Z2Algebra (K := K) (A := A), Φ t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨x, y, hxy, rfl⟩
      simp [hΦt, hzero x y hxy]
    | zero => simp
    | add x y hx hy ihx ihy => simp [ihx, ihy]
    | smul c x hx ih => simp [ih]
  have h0 : Φ ((a * b) ⊗ₜ[K] c - a ⊗ₜ[K] (b * c)) = 0 := hkill _ (hbal a b c)
  rw [map_sub, sub_eq_zero] at h0
  simpa [hΦt] using h0

/-- If both triple products vanish, the algebra is zero-product balanced
(Gardella--Thiel Example 2.7). -/
theorem isZeroProductBalanced_of_triple_zero
    (hleft : ∀ a b c : A, (a * b) * c = 0)
    (hright : ∀ a b c : A, a * (b * c) = 0) :
    IsZeroProductBalanced (K := K) (A := A) := by
  intro a b c
  exact Submodule.sub_mem _ (tmul_mem_Z2 (μ := mulBilin) (hleft a b c))
    (tmul_mem_Z2 (μ := mulBilin) (hright a b c))

/-- Algebras with zero multiplication are zero-product balanced. -/
theorem isZeroProductBalanced_of_trivial_mul (h : ∀ x y : A, x * y = 0) :
    IsZeroProductBalanced (K := K) (A := A) :=
  isZeroProductBalanced_of_triple_zero (fun a b c => by simp [h])
    (fun a b c => by simp [h])

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- In an associative algebra, zpd implies zero-product balancedness. -/
theorem isZeroProductBalanced_of_isZPD (h : IsZPDAlgebra (K := K) (A := A)) :
    IsZeroProductBalanced (K := K) (A := A) := by
  intro a b c
  have hker : LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) =
      Z2Algebra (K := K) (A := A) :=
    (isZPD_iff_ker_eq (mulBilin (K := K) (A := A))).mp h
  rw [← hker]
  rw [LinearMap.mem_ker]
  simp [mul_assoc]

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- In a unital associative algebra, zero-product balancedness implies zpd. -/
theorem isZPD_of_isZeroProductBalanced_of_unital
    (hbal : IsZeroProductBalanced (K := K) (A := A)) :
    IsZPDAlgebra (K := K) (A := A) := by
  intro φ hzero
  let τ : A →ₗ[K] K :=
    { toFun := fun t => φ t 1
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  refine ⟨τ, ?_⟩
  intro a b
  have h := balanced_apply_eq (V := K) hbal φ hzero a b 1
  have h' : φ (a * b) 1 = φ a b := by simpa using h
  exact h'.symm

/-- For a unital associative algebra, zpd and zero-product balancedness agree. -/
theorem isZPD_iff_isZeroProductBalanced_of_unital :
    IsZPDAlgebra (K := K) (A := A) ↔ IsZeroProductBalanced (K := K) (A := A) :=
  ⟨isZeroProductBalanced_of_isZPD, isZPD_of_isZeroProductBalanced_of_unital⟩

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## Elementary test lemmas -/

/-- Trivial multiplication gives a zpd algebra (Brešar Example 2.21). -/
theorem isZPDAlgebra_of_trivial_mul (h : ∀ x y : A, x * y = 0) :
    IsZPDAlgebra (K := K) (A := A) := by
  intro φ hzero
  refine ⟨0, ?_⟩
  intro x y
  simp [hzero x y (h x y)]

/-- Every commutative algebra is zLpd (Brešar Example 3.7). -/
theorem isZLPD_of_commutative (hcomm : ∀ x y : A, x * y = y * x) :
    IsZLPDAlgebra (K := K) (A := A) := by
  intro φ hzero
  refine ⟨0, ?_⟩
  intro x y
  have hlie : lieBilin (K := K) x y = 0 := by simp [hcomm x y]
  have hφ : φ x y = 0 := hzero x y hlie
  simp [hφ]

/-- In a commutative algebra, 2-zpd and zpd agree (Bajuk--Brešar, Section 2). -/
theorem isTwoSidedZPD_iff_isZPD_of_commutative (hcomm : ∀ x y : A, x * y = y * x) :
    IsTwoSidedZPDAlgebra (K := K) (A := A) ↔ IsZPDAlgebra (K := K) (A := A) := by
  constructor
  · intro h φ hzero
    obtain ⟨τ₁, τ₂, hτ⟩ := h φ (by
      intro x y hxy _
      exact hzero x y hxy)
    refine ⟨τ₁ + τ₂, ?_⟩
    intro x y
    rw [hτ x y]
    simp [hcomm x y]
  · intro h φ hzero
    obtain ⟨τ, hτ⟩ := h φ (by
      intro x y hxy
      exact hzero x y hxy (by simpa [hcomm x y] using hxy))
    refine ⟨τ, 0, ?_⟩
    intro x y
    simp [hτ x y]

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A unital associative algebra is generated by its idempotents if its `K`-subalgebra
generated by the idempotents is the whole algebra. -/
def GeneratedByIdempotents : Prop :=
  Algebra.adjoin K {e : A | IsIdempotentElem e} = ⊤

/-- Brešar Theorem 2.15: a unital algebra generated by idempotents is zpd. -/
theorem isZPD_of_generatedByIdempotents
    (hgen : GeneratedByIdempotents (K := K) (A := A)) :
    IsZPDAlgebra (K := K) (A := A) := by
  intro φ hzero
  let R0 : Subalgebra K A :=
    { carrier := {r : A | ∀ x z : A, φ (x * r) z = φ x (r * z)}
      zero_mem' := by
        intro x z
        simp only [mul_zero, zero_mul, map_zero, LinearMap.zero_apply]
      one_mem' := by
        intro x z
        simp only [mul_one, one_mul]
      add_mem' := by
        intro a b ha hb x z
        simp [mul_add, add_mul, map_add, ha x z, hb x z]
      mul_mem' := by
        intro a b ha hb x z
        calc φ (x * (a * b)) z = φ ((x * a) * b) z := by rw [mul_assoc]
          _ = φ (x * a) (b * z) := hb (x * a) z
          _ = φ x (a * (b * z)) := ha x (b * z)
          _ = φ x ((a * b) * z) := by rw [mul_assoc]
      algebraMap_mem' := by
        intro r x z
        have hx : x * algebraMap K A r = r • x := by
          rw [Algebra.smul_def]
          exact (Algebra.commutes r x).symm
        have hz : algebraMap K A r * z = r • z := (Algebra.smul_def r z).symm
        rw [hx, hz]
        simp }
  have hidem : {e : A | IsIdempotentElem e} ⊆ (R0 : Set A) := by
    intro e he x z
    change IsIdempotentElem e at he
    have h1 : φ (x * e) (z - e * z) = 0 := by
      apply hzero
      have h : (x * e) * (e * z) = (x * e) * z := by
        calc (x * e) * (e * z) = ((x * e) * e) * z := (mul_assoc (x * e) e z).symm
          _ = (x * (e * e)) * z := by rw [mul_assoc x e e]
          _ = (x * e) * z := by rw [he.eq]
      change (x * e) * (z - e * z) = 0
      rw [mul_sub, h, sub_self]
    have h2 : φ (x - x * e) (e * z) = 0 := by
      apply hzero
      have h : (x * e) * (e * z) = x * (e * z) := by
        calc (x * e) * (e * z) = x * (e * (e * z)) := mul_assoc x e (e * z)
          _ = x * ((e * e) * z) := by rw [(mul_assoc e e z).symm]
          _ = x * (e * z) := by rw [he.eq]
      change (x - x * e) * (e * z) = 0
      rw [sub_mul, h, sub_self]
    have h1' : φ (x * e) z = φ (x * e) (e * z) := by
      have h := h1
      rw [map_sub] at h
      exact sub_eq_zero.mp h
    have h2' : φ x (e * z) = φ (x * e) (e * z) := by
      have h := h2
      simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
      exact h
    exact h1'.trans h2'.symm
  have hle : Algebra.adjoin K {e : A | IsIdempotentElem e} ≤ R0 :=
    Algebra.adjoin_le_iff.mpr hidem
  have hR0_top : R0 = ⊤ := by
    apply le_antisymm le_top
    rwa [hgen] at hle
  have hprop : ∀ y x z : A, φ (x * y) z = φ x (y * z) := by
    intro y x z
    have hy : y ∈ R0 := by
      rw [hR0_top]
      trivial
    exact hy x z
  let τ : A →ₗ[K] K :=
    { toFun := fun t => φ t 1
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  refine ⟨τ, ?_⟩
  intro x y
  have h := hprop y x 1
  have h' : φ (x * y) 1 = φ x y := by simpa using h
  exact h'.symm

end Zpd

namespace Zpd

namespace JordanIdem

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

lemma peirce_decomp (e x : A) :
    x = e * x * e + (1 - e) * x * e + e * x * (1 - e) + (1 - e) * x * (1 - e) := by
  noncomm_ring

lemma one_sub_idem_sq {e : A} (he : e * e = e) : (1 - e) * (1 - e) = 1 - e := by
  have h : (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
  rw [h, he]
  abel

lemma one_sub_anticomm {e : A} (he : e * e = e) :
    e * (1 - e) = 0 ∧ (1 - e) * e = 0 := by
  constructor
  · rw [mul_sub, mul_one, he, sub_self]
  · rw [sub_mul, one_mul, he, sub_self]

lemma mul_two_e_sub_one_left {e : A} (he : e * e = e) :
    e * (e + e - 1) = e := by
  have h : e * (e + e - 1) = e * e + e * e - e := by noncomm_ring
  rw [h, he]; abel

lemma mul_two_e_sub_one_right {e : A} (he : e * e = e) :
    (e + e - 1) * e = e := by
  have h : (e + e - 1) * e = e * e + e * e - e := by noncomm_ring
  rw [h, he]; abel

lemma mul_one_sub_two_e_sub_one {e : A} (he : e * e = e) :
    (1 - e) * (e + e - 1) = -(1 - e) := by
  have h : (1 - e) * (e + e - 1) = -(1 - e) + (e - e * e) + (e - e * e) := by
    noncomm_ring
  rw [h, he]; abel

lemma mul_two_e_sub_one_one_sub {e : A} (he : e * e = e) :
    (e + e - 1) * (1 - e) = -(1 - e) := by
  have h : (e + e - 1) * (1 - e) = -(1 - e) + (e - e * e) + (e - e * e) := by
    noncomm_ring
  rw [h, he]; abel

/-- Base case of Brešar's proof of Theorem 3.15: an idempotent lies in the
set `S = {s | 2 φ(x,s) = φ(x ∘ s, 1) for all x}`. -/
lemma base_idem
    (φ : A →ₗ[K] A →ₗ[K] K)
    (hzero : ∀ x y : A, x * y + y * x = 0 → φ x y = 0)
    {e : A} (he : e * e = e) (x : A) :
    (2 : K) * φ x e = φ (x * e + e * x) 1 := by
  obtain ⟨hef, hfe⟩ := one_sub_anticomm (A := A) he
  have hf2 : (1 - e) * (1 - e) = 1 - e := one_sub_idem_sq he
  have he_mul : ∀ y : A, e * (e * y) = e * y := fun y => by
    rw [← mul_assoc, he]
  have hef_mul : ∀ y : A, e * ((1 - e) * y) = 0 := fun y => by
    rw [← mul_assoc, hef, zero_mul]
  have hfe_mul : ∀ y : A, (1 - e) * (e * y) = 0 := fun y => by
    rw [← mul_assoc, hfe, zero_mul]
  set a : A := e * x * e
  set b : A := (1 - e) * x * e
  set c : A := e * x * (1 - e)
  set d : A := (1 - e) * x * (1 - e)
  have hx : x = a + b + c + d := peirce_decomp e x
  have htwo : (2 : K) • e - 1 = e + e - 1 := by rw [two_smul]
  -- vanishings from anticommutation with `2e - 1` or `e`
  have hb0 : φ b ((2 : K) • e - 1) = 0 := by
    apply hzero
    rw [htwo]
    have h1 : b * (e + e - 1) = b := by
      simp only [b, mul_assoc]
      rw [mul_two_e_sub_one_left he]
    have h2 : (e + e - 1) * b = -b := by
      simp only [b]
      rw [← mul_assoc, ← mul_assoc, mul_two_e_sub_one_one_sub he]
      noncomm_ring
    rw [h1, h2, add_neg_cancel]
  have hc0 : φ c ((2 : K) • e - 1) = 0 := by
    apply hzero
    rw [htwo]
    have h1 : c * (e + e - 1) = -c := by
      have hinner : (1 - e) * (e + e - 1) = -(1 - e) :=
        mul_one_sub_two_e_sub_one he
      simp only [c, mul_assoc]
      rw [hinner]
      noncomm_ring
    have h2 : (e + e - 1) * c = c := by
      simp only [c]
      rw [← mul_assoc, ← mul_assoc, mul_two_e_sub_one_right he]
    rw [h1, h2, neg_add_cancel]
  have hd0 : φ d e = 0 := by
    apply hzero
    have h1 : d * e = 0 := by
      simp only [d, mul_assoc]
      rw [hfe, mul_zero, mul_zero]
    have h2 : e * d = 0 := by
      simp only [d]
      rw [mul_assoc (1 - e) x (1 - e)]
      exact hef_mul (x * (1 - e))
    rw [h1, h2, add_zero]
  have ha0 : φ a (1 - e) = 0 := by
    apply hzero
    have h1 : a * (1 - e) = 0 := by
      simp only [a, mul_assoc]
      rw [hef, mul_zero, mul_zero]
    have h2 : (1 - e) * a = 0 := by
      simp only [a]
      rw [← mul_assoc, ← mul_assoc, hfe]
      noncomm_ring
    rw [h1, h2, add_zero]
  -- consequences for the four values
  have ha : φ a e = φ a 1 := by
    have h := ha0
    rw [map_sub] at h
    rw [sub_eq_zero] at h
    exact h.symm
  have hb : (2 : K) * φ b e = φ b 1 := by
    have h := hb0
    rw [map_sub, map_smul, smul_eq_mul] at h
    exact sub_eq_zero.mp h
  have hc : (2 : K) * φ c e = φ c 1 := by
    have h := hc0
    rw [map_sub, map_smul, smul_eq_mul] at h
    exact sub_eq_zero.mp h
  -- expand φ(x,e)
  have hphi : φ x e = φ a 1 + φ b e + φ c e := by
    have h1 : φ x e = φ a e + φ b e + φ c e + φ d e := by
      conv_lhs => rw [hx]
      simp [map_add, add_assoc]
    rw [h1, ha, hd0, add_zero]
  -- the sum x*e + e*x
  have hxe : x * e = a + b := by
    conv_lhs => rw [hx]
    simp only [a, b, c, d, add_mul, mul_assoc]
    rw [he, hfe]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
  have hex : e * x = a + c := by
    conv_lhs => rw [hx]
    simp only [a, b, c, d, mul_add, mul_assoc]
    simp only [he_mul, hef_mul, add_zero, zero_add]
  have hsum : x * e + e * x = a + b + a + c := by
    rw [hxe, hex]
    abel
  rw [hphi, hsum]
  have hlin : φ (a + b + a + c) 1 = (2 : K) * φ a 1 + φ b 1 + φ c 1 := by
    have h2 : φ (a + b + a + c) 1 = φ a 1 + φ b 1 + φ a 1 + φ c 1 := by
      simp [map_add, add_assoc]
    rw [h2]
    ring
  rw [hlin]
  have hmul : (2 : K) * (φ a 1 + φ b e + φ c e) =
      (2 : K) * φ a 1 + (2 : K) * φ b e + (2 : K) * φ c e := by ring
  rw [hmul, hb, hc]

/-- The set `S = {s | 2 φ(x,s) = φ(x ∘ s, 1) for all x}` of Brešar's proof. -/
def InS (φ : A →ₗ[K] A →ₗ[K] K) (s : A) : Prop :=
  ∀ x : A, (2 : K) * φ x s = φ (x * s + s * x) 1

lemma pair_zero (φ : A →ₗ[K] A →ₗ[K] K)
    (hzero : ∀ x y : A, x * y + y * x = 0 → φ x y = 0)
    {p q : A} (hpq : p * q = 0) (hqp : q * p = 0) : φ p q = 0 := by
  apply hzero
  rw [hpq, hqp, add_zero]

lemma step_idem
    (φ : A →ₗ[K] A →ₗ[K] K)
    (hzero : ∀ x y : A, x * y + y * x = 0 → φ x y = 0)
    {e1 en : A} (he1 : e1 * e1 = e1) (hen : en * en = en) (t : A)
    (hA : InS (K := K) φ (t * en))
    (hB : InS (K := K) φ ((1 - e1) * t))
    (hC : InS (K := K) φ (e1 * t)) :
    InS (K := K) φ (e1 * t * en) := by
  intro x
  set f1 : A := 1 - e1
  set fn : A := 1 - en
  set a : A := en * x * e1
  set b : A := fn * x * e1
  set c : A := en * x * f1
  set d : A := fn * x * f1
  set s : A := e1 * t * en
  have he1f1 : e1 * f1 = 0 := by simp [f1, mul_sub, he1]
  have hf1e1 : f1 * e1 = 0 := by simp [f1, sub_mul, he1]
  have henfn : en * fn = 0 := by simp [fn, mul_sub, hen]
  have hfnen : fn * en = 0 := by simp [fn, sub_mul, hen]
  have h1 : ∀ y : A, e1 * (f1 * y) = 0 := fun y => by
    rw [← mul_assoc, he1f1, zero_mul]
  have h2 : ∀ y : A, f1 * (e1 * y) = 0 := fun y => by
    rw [← mul_assoc, hf1e1, zero_mul]
  have h3 : ∀ y : A, en * (fn * y) = 0 := fun y => by
    rw [← mul_assoc, henfn, zero_mul]
  have h4 : ∀ y : A, fn * (en * y) = 0 := fun y => by
    rw [← mul_assoc, hfnen, zero_mul]
  have hx : x = a + b + c + d := by
    simp only [a, b, c, d, f1, fn]
    noncomm_ring
  -- four vanishing terms
  have hva : φ a (f1 * t * fn) = 0 := by
    apply pair_zero φ hzero
    · simp only [a, mul_assoc, h1, mul_zero]
    · simp only [a, mul_assoc, h4, mul_zero]
  have hvb : φ b (f1 * t * en) = 0 := by
    apply pair_zero φ hzero
    · simp only [b, mul_assoc, h1, mul_zero]
    · simp only [b, mul_assoc, h3, mul_zero]
  have hvc : φ c (e1 * t * fn) = 0 := by
    apply pair_zero φ hzero
    · simp only [c, mul_assoc, h2, mul_zero]
    · simp only [c, mul_assoc, h4, mul_zero]
  have hvd : φ d s = 0 := by
    apply pair_zero φ hzero
    · simp only [d, s, mul_assoc, h2, mul_zero]
    · simp only [d, s, mul_assoc, h3, mul_zero]
  -- rewrite φ of the four pieces
  have hs_a : s = (t * en - f1 * t) + f1 * t * fn := by
    simp only [s, f1, fn]
    noncomm_ring
  have hs_b : s = t * en - f1 * t * en := by
    simp only [s, f1]
    noncomm_ring
  have hs_c : s = e1 * t - e1 * t * fn := by
    simp only [s, fn]
    noncomm_ring
  have hpa : φ a s = φ a (t * en) - φ a (f1 * t) := by
    rw [hs_a, map_add, map_sub, hva, add_zero]
  have hpb : φ b s = φ b (t * en) := by
    rw [hs_b, map_sub, hvb, sub_zero]
  have hpc : φ c s = φ c (e1 * t) := by
    rw [hs_c, map_sub, hvc, sub_zero]
  have hpfull : φ x s = φ a (t * en) - φ a (f1 * t) + φ b (t * en) + φ c (e1 * t) := by
    have hsplit : φ x s = φ a s + φ b s + φ c s + φ d s := by
      conv_lhs => rw [hx]
      simp [map_add, add_assoc]
    rw [hsplit, hpa, hpb, hpc, hvd, add_zero]
  -- apply the induction hypotheses
  have hA' := hA a
  have hB' := hB a
  have hA'' := hA b
  have hC' := hC c
  rw [hpfull]
  have hmul : (2 : K) * (φ a (t * en) - φ a (f1 * t) + φ b (t * en) + φ c (e1 * t))
      = (2 : K) * φ a (t * en) - (2 : K) * φ a (f1 * t)
        + (2 : K) * φ b (t * en) + (2 : K) * φ c (e1 * t) := by ring
  rw [hmul, hA', hB', hA'', hC']
  -- combine via linearity in the first argument
  have hlin : φ (a * (t * en) + (t * en) * a) 1
        - φ (a * (f1 * t) + (f1 * t) * a) 1
        + φ (b * (t * en) + (t * en) * b) 1
        + φ (c * (e1 * t) + (e1 * t) * c) 1
      = φ ((a * (t * en) + (t * en) * a) - (a * (f1 * t) + (f1 * t) * a)
          + (b * (t * en) + (t * en) * b) + (c * (e1 * t) + (e1 * t) * c)) 1 := by
    simp [map_add, map_sub, add_assoc, sub_eq_add_neg]
  rw [hlin]
  congr 1
  simp only [a, b, c, s, f1, fn]
  noncomm_ring


/-- Every finite product of idempotents lies in `S`. -/
lemma prod_idem_InS
    (φ : A →ₗ[K] A →ₗ[K] K)
    (hzero : ∀ x y : A, x * y + y * x = 0 → φ x y = 0) :
    ∀ (n : ℕ) (l : List A), l.length = n →
      (∀ e ∈ l, e * e = e) → InS (K := K) φ l.prod := by
  intro n
  induction n with
  | zero =>
    intro l hl hmem
    have hnil : l = [] := List.length_eq_zero_iff.mp hl
    subst hnil
    intro x
    exact base_idem (K := K) φ hzero (e := (1 : A)) (by rw [mul_one]) x
  | succ n ih =>
    intro l hl hmem
    cases l with
    | nil => simp at hl
    | cons e1 rest =>
      cases rest with
      | nil =>
        have he1 : e1 * e1 = e1 := hmem e1 (by simp)
        simp only [List.prod_singleton]
        intro x
        exact base_idem (K := K) φ hzero he1 x
      | cons e2 rest' =>
        have hrest_ne : (e2 :: rest') ≠ [] := List.cons_ne_nil e2 rest'
        have hlen_rest : (e2 :: rest').length = n := by simpa using hl
        have hn : 1 ≤ n := by
          have hpos : 0 < (e2 :: rest').length := by
            rw [List.length_cons]
            exact Nat.succ_pos _
          rw [hlen_rest] at hpos
          exact hpos
        -- the prefix without the last element
        set rest0 : List A := (e2 :: rest').dropLast
        set en : A := (e2 :: rest').getLast hrest_ne
        have hrest_eq : rest0 ++ [en] = e2 :: rest' :=
          List.dropLast_append_getLast hrest_ne
        have hlen_rest0 : rest0.length = n - 1 := by
          have h := congrArg List.length hrest_eq
          simp only [List.length_append, List.length_singleton] at h
          rw [hlen_rest] at h
          rw [← h]
          exact (Nat.add_sub_cancel rest0.length 1).symm
        have hmem_rest : ∀ e ∈ (e2 :: rest'), e * e = e := by
          intro e he
          exact hmem e (List.mem_cons_of_mem e1 he)
        have hmem_rest0 : ∀ e ∈ rest0, e * e = e := by
          intro e he
          apply hmem_rest e
          have h' : e ∈ rest0 ++ [en] := List.mem_append_left _ he
          rwa [hrest_eq] at h'
        have hen : en * en = en := by
          apply hmem_rest en
          have h' : en ∈ rest0 ++ [en] := List.mem_append_right _ (List.mem_singleton_self en)
          rwa [hrest_eq] at h'
        have he1 : e1 * e1 = e1 := hmem e1 (by simp)
        set t : A := rest0.prod
        have hA0 : InS (K := K) φ ((e2 :: rest').prod) :=
          ih (e2 :: rest') hlen_rest hmem_rest
        have hA : InS (K := K) φ (t * en) := by
          have : (e2 :: rest').prod = t * en := by
            rw [← hrest_eq, List.prod_append, List.prod_singleton]
          rwa [this] at hA0
        have hB0 : InS (K := K) φ ((1 - e1) * t) := by
          have hmemB : ∀ e ∈ ((1 - e1) :: rest0), e * e = e := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact one_sub_idem_sq he1
            · exact hmem_rest0 e he'
          have hlenB : ((1 - e1) :: rest0).length = n := by
            simp only [List.length_cons, hlen_rest0]
            exact Nat.sub_add_cancel hn
          have hres := ih ((1 - e1) :: rest0) hlenB hmemB
          simpa using hres
        have hC0 : InS (K := K) φ (e1 * t) := by
          have hmemC : ∀ e ∈ (e1 :: rest0), e * e = e := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact he1
            · exact hmem_rest0 e he'
          have hlenC : (e1 :: rest0).length = n := by
            simp only [List.length_cons, hlen_rest0]
            exact Nat.sub_add_cancel hn
          have hres := ih (e1 :: rest0) hlenC hmemC
          simpa using hres
        have hstep := step_idem (K := K) φ hzero he1 hen t hA hB0 hC0
        have hlprod : (e1 :: e2 :: rest').prod = e1 * t * en := by
          rw [List.prod_cons, ← hrest_eq, List.prod_append, List.prod_singleton, mul_assoc]
        rw [hlprod]
        exact hstep

end JordanIdem

/-- Brešar Theorem 3.15: a unital associative algebra over a field of
characteristic not two that is generated by idempotents is zJpd. -/
theorem isZJPD_of_generatedByIdempotents
    {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h2 : (2 : K) ≠ 0)
    (hgen : GeneratedByIdempotents (K := K) (A := A)) :
    IsZJPDAlgebra (K := K) (A := A) := by
  intro φ hzeroJ
  have hzero : ∀ x y : A, x * y + y * x = 0 → φ x y = 0 := by
    intro x y hxy
    apply hzeroJ x y
    simpa [jordanBilin_apply] using hxy
  let Sset : Set A := {e : A | IsIdempotentElem e}
  let Ssub : Submodule K A :=
    { carrier := {s : A | JordanIdem.InS (K := K) φ s}
      zero_mem' := by
        intro x
        show (2 : K) * φ x 0 = φ (x * 0 + 0 * x) 1
        simp only [mul_zero, zero_mul, add_zero, map_zero, LinearMap.zero_apply]
      add_mem' := by
        intro s t hs ht x
        have hsx := hs x
        have htx := ht x
        have harg : x * (s + t) + (s + t) * x = (x * s + s * x) + (x * t + t * x) := by
          noncomm_ring
        rw [map_add, harg, map_add, LinearMap.add_apply, mul_add, hsx, htx]
      smul_mem' := by
        intro c s hs x
        have hsx := hs x
        have harg : x * (c • s) + (c • s) * x = c • (x * s + s * x) := by
          rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
        rw [map_smul, harg, map_smul, LinearMap.smul_apply]
        simp only [smul_eq_mul]
        rw [mul_left_comm (2 : K) c (φ x s), hsx] }
  have hspan : Submodule.span K (Submonoid.closure Sset : Set A) ≤ Ssub := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    have hmem : ∀ e ∈ l, e * e = e := by
      intro e he
      exact hl e he
    exact JordanIdem.prod_idem_InS (K := K) φ hzero l.length l rfl hmem
  have htop : ∀ s : A, JordanIdem.InS (K := K) φ s := by
    intro s
    have hle : (Algebra.adjoin K Sset).toSubmodule ≤ Ssub := by
      rw [Algebra.adjoin_eq_span]
      exact hspan
    have hs : s ∈ (Algebra.adjoin K Sset).toSubmodule := by
      rw [hgen]
      trivial
    exact hle hs
  let τ : A →ₗ[K] K :=
    { toFun := fun z => (2 : K)⁻¹ * φ z 1
      map_add' := by intro a b; simp only [map_add, LinearMap.add_apply, mul_add]
      map_smul' := by
        intro c a
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨τ, fun x y => ?_⟩
  have h := htop y x
  change (2 : K) * φ x y = φ (x * y + y * x) 1 at h
  have hτ : τ (jordanBilin (K := K) x y) = (2 : K)⁻¹ * ((2 : K) * φ x y) := by
    simp only [τ, LinearMap.coe_mk, AddHom.coe_mk, jordanBilin_apply, h]
  rw [show jordanBilin (K := K) x y = x * y + y * x from jordanBilin_apply x y]
  rw [show τ (x * y + y * x) = (2 : K)⁻¹ * ((2 : K) * φ x y) from hτ]
  rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Trivial multiplication also gives 2-zpd and zJpd. -/
theorem isTwoSidedZPD_of_trivial_mul (h : ∀ x y : A, x * y = 0) :
    IsTwoSidedZPDAlgebra (K := K) (A := A) := by
  intro φ hzero
  refine ⟨0, 0, ?_⟩
  intro x y
  simp [hzero x y (h x y) (h y x)]

theorem isZJPD_of_trivial_mul (h : ∀ x y : A, x * y = 0) :
    IsZJPDAlgebra (K := K) (A := A) := by
  intro φ hzero
  refine ⟨0, ?_⟩
  intro x y
  have hj : jordanBilin (K := K) x y = 0 := by simp [h]
  have hφ : φ x y = 0 := hzero x y hj
  simp [hφ]

/-- Sanity check: the identically zero multilinear form makes every algebra 2-variable f-zpd. -/
example : IsFZPD (K := K) (A := A) 2
    (0 : MultilinearMap (RingHom.id K) (fun _ : Fin 2 => A) A) :=
  isFZPD_of_forall_apply_eq_zero (by intro a; simp)

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma update_vec2_zero {A : Type*} (x y z : A) :
    Function.update ![x, y] (0 : Fin 2) z = ![z, y] := by
  funext i; fin_cases i <;> simp

private lemma update_vec2_one {A : Type*} (x y z : A) :
    Function.update ![x, y] (1 : Fin 2) z = ![x, z] := by
  funext i; fin_cases i <;> simp

/-- Reinterpret a 2-multilinear `K`-functional on `A` as a bilinear functional. -/
def multilinearToBilin2 (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 2 => A) K) :
    A →ₗ[K] A →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => φ ![x, y])
    (fun x₁ x₂ y => by
      have h := φ.map_update_add ![x₁, y] 0 x₁ x₂
      rw [update_vec2_zero x₁ y (x₁ + x₂), update_vec2_zero x₁ y x₁,
        update_vec2_zero x₁ y x₂] at h
      exact h)
    (fun c x y => by
      have h := φ.map_update_smul ![x, y] 0 c x
      rw [update_vec2_zero x y (c • x), update_vec2_zero x y x] at h
      exact h)
    (fun x y₁ y₂ => by
      have h := φ.map_update_add ![x, y₁] 1 y₁ y₂
      rw [update_vec2_one x y₁ (y₁ + y₂), update_vec2_one x y₁ y₁,
        update_vec2_one x y₁ y₂] at h
      exact h)
    (fun c x y => by
      have h := φ.map_update_smul ![x, y] 1 c y
      rw [update_vec2_one x y (c • y), update_vec2_one x y y] at h
      exact h)

/-- Reinterpret a bilinear functional as a 2-multilinear functional. -/
def bilinToMultilinear2 (φ : A →ₗ[K] A →ₗ[K] K) :
    MultilinearMap (RingHom.id K) (fun _ : Fin 2 => A) K :=
  MultilinearMap.mk' (fun a => φ (a 0) (a 1))
    (fun m i x y => by
      fin_cases i <;> simp)
    (fun m i c x => by
      fin_cases i <;> simp)

@[simp]
lemma multilinearToBilin2_apply (φ : MultilinearMap (RingHom.id K) (fun _ : Fin 2 => A) K) (x y : A) :
    multilinearToBilin2 φ x y = φ ![x, y] := rfl

@[simp]
lemma bilinToMultilinear2_apply (φ : A →ₗ[K] A →ₗ[K] K) (a : Fin 2 → A) :
    bilinToMultilinear2 φ a = φ (a 0) (a 1) := rfl

/-- The `f = x₁x₂` case of `f`-zpd is zpd. -/
theorem isFZPD_mulMultilinear_iff_isZPDAlgebra :
    IsFZPD (K := K) (A := A) 2 (mulMultilinear (K := K) (A := A)) ↔
      IsZPDAlgebra (K := K) (A := A) := by
  constructor
  · intro hF φ hzero
    let φM : MultilinearMap (RingHom.id K) (fun _ : Fin 2 => A) K := bilinToMultilinear2 φ
    have hφM_zero : ∀ a : Fin 2 → A,
        mulMultilinear (K := K) (A := A) a = 0 → φM a = 0 := by
      intro a ha
      have h : a 0 * a 1 = 0 := by simpa using ha
      simpa [φM] using hzero (a 0) (a 1) h
    obtain ⟨τ, hτ⟩ := hF φM hφM_zero
    refine ⟨τ, ?_⟩
    intro x y
    have h := hτ ![x, y]
    simpa [φM] using h
  · intro hZ φM hzeroM
    let φ : A →ₗ[K] A →ₗ[K] K := multilinearToBilin2 φM
    have hφzero : ∀ x y : A, x * y = 0 → φ x y = 0 := by
      intro x y hxy
      have h : mulMultilinear (K := K) (A := A) ![x, y] = 0 := by simpa using hxy
      have h0 := hzeroM ![x, y] h
      simpa [φ] using h0
    obtain ⟨τ, hτ⟩ := hZ φ hφzero
    refine ⟨τ, ?_⟩
    intro a
    have ha : a = ![a 0, a 1] := by
      funext i
      fin_cases i <;> simp
    calc φM a = φM ![a 0, a 1] := congrArg φM ha
      _ = φ (a 0) (a 1) := rfl
      _ = τ ((a 0) * (a 1)) := hτ _ _
      _ = τ (mulMultilinear (K := K) (A := A) a) := by rw [mulMultilinear_apply]

end Zpd

namespace Zpd

section CharP

variable {K : Type*} [Field K]

/-- `CharP K 2` gives `(2 : K) = 0`. -/
lemma two_eq_zero_of_charP_two [CharP K 2] : (2 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 2

end CharP

section Additive

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- In characteristic two, every element is its own negative. -/
lemma add_self_eq_zero_of_two_eq_zero (h2 : (2 : K) = 0) (y : A) : y + y = 0 := by
  have h : (2 : K) • y = 0 := by rw [h2, zero_smul]
  rwa [two_smul K y] at h

/-- In characteristic two, negation is the identity. -/
lemma neg_eq_self_of_two_eq_zero (h2 : (2 : K) = 0) (y : A) : -y = y := by
  rw [neg_eq_iff_add_eq_zero]
  exact add_self_eq_zero_of_two_eq_zero h2 y

/-- In characteristic two, addition and subtraction coincide. -/
lemma add_eq_sub_of_two_eq_zero (h2 : (2 : K) = 0) (x y : A) : x + y = x - y := by
  rw [sub_eq_add_neg, neg_eq_self_of_two_eq_zero h2 y]

end Additive

section Mul

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Pointwise equality of the Jordan product and the commutator. -/
lemma mul_add_mul_eq_mul_sub_mul_of_two_eq_zero (h2 : (2 : K) = 0) (x y : A) :
    x * y + y * x = x * y - y * x :=
  add_eq_sub_of_two_eq_zero h2 (x * y) (y * x)

end Mul

section Algebra

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Over a field with `(2 : K) = 0`, the bilinear Jordan and Lie maps agree. -/
theorem jordanBilin_eq_lieBilin_of_two_eq_zero (h2 : (2 : K) = 0) :
    jordanBilin (K := K) (A := A) = lieBilin (K := K) (A := A) := by
  ext x y
  rw [jordanBilin_apply, lieBilin_apply]
  exact mul_add_mul_eq_mul_sub_mul_of_two_eq_zero h2 x y

/-- Over a field of characteristic `2`, the bilinear Jordan and Lie maps agree. -/
theorem jordanBilin_eq_lieBilin_of_charP_two [CharP K 2] :
    jordanBilin (K := K) (A := A) = lieBilin (K := K) (A := A) :=
  jordanBilin_eq_lieBilin_of_two_eq_zero (A := A) (two_eq_zero_of_charP_two (K := K))

/-- Induced tensor multiplication maps agree in characteristic two. -/
lemma tensorMul_jordanBilin_eq_tensorMul_lieBilin_of_two_eq_zero (h2 : (2 : K) = 0) :
    tensorMul (jordanBilin (K := K) (A := A)) =
      tensorMul (lieBilin (K := K) (A := A)) := by
  rw [jordanBilin_eq_lieBilin_of_two_eq_zero h2]

/-- Induced tensor multiplication maps agree under `[CharP K 2]`. -/
lemma tensorMul_jordanBilin_eq_tensorMul_lieBilin_of_charP_two [CharP K 2] :
    tensorMul (jordanBilin (K := K) (A := A)) =
      tensorMul (lieBilin (K := K) (A := A)) :=
  tensorMul_jordanBilin_eq_tensorMul_lieBilin_of_two_eq_zero
    (A := A) (two_eq_zero_of_charP_two (K := K))

/-- The Jordan and Lie zero-product tensor spans coincide in characteristic two. -/
lemma Z2Jordan_eq_Z2Lie_of_two_eq_zero (h2 : (2 : K) = 0) :
    Z2Jordan (K := K) (A := A) = Z2Lie (K := K) (A := A) := by
  unfold Z2Jordan Z2Lie
  rw [jordanBilin_eq_lieBilin_of_two_eq_zero h2]

/-- The Jordan and Lie zero-product tensor spans coincide under `[CharP K 2]`. -/
lemma Z2Jordan_eq_Z2Lie_of_charP_two [CharP K 2] :
    Z2Jordan (K := K) (A := A) = Z2Lie (K := K) (A := A) :=
  Z2Jordan_eq_Z2Lie_of_two_eq_zero (A := A) (two_eq_zero_of_charP_two (K := K))

/-- For a fixed bilinear map, zpd transfers across equality of products. -/
theorem isZPD_jordanBilin_iff_lieBilin_of_two_eq_zero (h2 : (2 : K) = 0) :
    IsZPD (jordanBilin (K := K) (A := A)) ↔
      IsZPD (lieBilin (K := K) (A := A)) := by
  rw [jordanBilin_eq_lieBilin_of_two_eq_zero h2]

/-- Over a field with `(2 : K) = 0`, `A` is zJpd iff it is zLpd. -/
theorem isZJPDAlgebra_iff_isZLPDAlgebra_of_two_eq_zero (h2 : (2 : K) = 0) :
    IsZJPDAlgebra (K := K) (A := A) ↔ IsZLPDAlgebra (K := K) (A := A) :=
  isZPD_jordanBilin_iff_lieBilin_of_two_eq_zero h2

/-- Over a field of characteristic `2`, `A` is zJpd iff it is zLpd. -/
theorem isZJPDAlgebra_iff_isZLPDAlgebra_of_charP_two [CharP K 2] :
    IsZJPDAlgebra (K := K) (A := A) ↔ IsZLPDAlgebra (K := K) (A := A) :=
  isZJPDAlgebra_iff_isZLPDAlgebra_of_two_eq_zero
    (A := A) (two_eq_zero_of_charP_two (K := K))

end Algebra

end Zpd

namespace Zpd

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-! ## Characteristic-two results for commutative algebras -/

/-- The identically zero bilinear multiplication is zpd. -/
lemma isZPD_zero : IsZPD (0 : A →ₗ[K] A →ₗ[K] A) := by
  intro φ hzero
  refine ⟨0, ?_⟩
  intro x y
  have h : φ x y = 0 := hzero x y (by simp)
  simp [h]

/-- If the Jordan product vanishes identically, the algebra is zJpd. -/
lemma isZJPDAlgebra_of_jordanBilin_eq_zero
    (hj : jordanBilin (K := K) (A := A) = 0) :
    IsZJPDAlgebra (K := K) (A := A) := by
  change IsZPD (jordanBilin (K := K) (A := A))
  rw [hj]
  exact isZPD_zero

/-- In a commutative algebra over a field of characteristic two the Jordan
product `x ∘ y = x * y + y * x` is identically zero. -/
lemma jordanBilin_eq_zero_of_commutative_of_two_eq_zero
    (hcomm : ∀ x y : A, x * y = y * x) (h2 : (2 : K) = 0) :
    jordanBilin (K := K) (A := A) = 0 := by
  ext x y
  simp only [LinearMap.zero_apply, jordanBilin_apply]
  rw [hcomm y x]
  exact add_self_eq_zero_of_two_eq_zero (K := K) h2 (x * y)

/-- Every commutative algebra over a field of characteristic two is zJpd. -/
theorem isZJPDAlgebra_of_commutative_of_two_eq_zero
    (hcomm : ∀ x y : A, x * y = y * x) (h2 : (2 : K) = 0) :
    IsZJPDAlgebra (K := K) (A := A) :=
  isZJPDAlgebra_of_jordanBilin_eq_zero
    (jordanBilin_eq_zero_of_commutative_of_two_eq_zero hcomm h2)

lemma jordanBilin_eq_zero_of_commutative_of_charP_two [CharP K 2]
    (hcomm : ∀ x y : A, x * y = y * x) :
    jordanBilin (K := K) (A := A) = 0 :=
  jordanBilin_eq_zero_of_commutative_of_two_eq_zero hcomm
    (CharP.cast_eq_zero (R := K) (p := 2))

/-- Every commutative algebra over a field of characteristic `2` is zJpd. -/
theorem isZJPDAlgebra_of_commutative_of_charP_two [CharP K 2]
    (hcomm : ∀ x y : A, x * y = y * x) :
    IsZJPDAlgebra (K := K) (A := A) :=
  isZJPDAlgebra_of_commutative_of_two_eq_zero hcomm
    (CharP.cast_eq_zero (R := K) (p := 2))

section Associative

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every commutative associative algebra over a field of characteristic `2`
is zJpd. Associativity is not actually needed; this is the associative
specialisation of `isZJPDAlgebra_of_commutative_of_charP_two`. -/
theorem isZJPDAlgebra_of_commutative_ring_of_charP_two [CharP K 2]
    (hcomm : ∀ x y : A, x * y = y * x) :
    IsZJPDAlgebra (K := K) (A := A) :=
  isZJPDAlgebra_of_commutative_of_charP_two (K := K) (A := A) hcomm

end Associative

section CommutativeRing

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Every commutative associative unital algebra over a field of
characteristic `2` is zJpd. No commutativity hypothesis is needed: the
`CommRing` instance supplies it. -/
theorem isZJPDAlgebra_of_commutative_ring [CharP K 2] :
    IsZJPDAlgebra (K := K) (A := A) :=
  isZJPDAlgebra_of_commutative_ring_of_charP_two (K := K) (A := A)
    (fun x y => mul_comm x y)

end CommutativeRing

end Zpd

namespace Zpd

/-! ## Missing scalar-compatibility instances for `DualNumber` -/

section DualNumberInstances

variable (K : Type*) [Field K]

/-- The `K`-scalar action on `DualNumber K` commutes with multiplication. -/
instance dualNumberSMulCommClass :
    SMulCommClass K (DualNumber K) (DualNumber K) where
  smul_comm c x y := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, smul_eq_mul]
      ring
    · simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, smul_eq_mul]
      ring

/-- The `K`-scalar action on `DualNumber K` is compatible with multiplication
as a scalar tower. -/
instance dualNumberIsScalarTower :
    IsScalarTower K (DualNumber K) (DualNumber K) where
  smul_assoc c x y := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, smul_eq_mul]
      ring
    · simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_smul, smul_eq_mul]
      ring

end DualNumberInstances

/-! ## The separating bilinear form and non-zpd -/

section DualNumberModel

variable (K : Type*) [Field K]

/-- The bilinear form `B(x, y) = x.fst * y.snd` on the dual numbers. -/
noncomputable def dualForm : DualNumber K →ₗ[K] DualNumber K →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun x y : DualNumber K => TrivSqZeroExt.fst x * TrivSqZeroExt.snd y)
    (by intro x₁ x₂ y; simp [add_mul])
    (by intro c x y; simp [smul_eq_mul, mul_assoc])
    (by intro x y₁ y₂; simp [mul_add])
    (by intro c x y; simp [smul_eq_mul, mul_left_comm])

@[simp]
theorem dualForm_apply (x y : DualNumber K) :
    dualForm K x y = TrivSqZeroExt.fst x * TrivSqZeroExt.snd y := rfl

/-- Coordinate decomposition `x = fst x • 1 + snd x • ε` in the dual numbers. -/
theorem dualNumber_eq_fst_smul_one_add_snd_smul_eps (x : DualNumber K) :
    x = TrivSqZeroExt.fst x • (1 : DualNumber K) +
        TrivSqZeroExt.snd x • DualNumber.eps := by
  ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.fst_one, DualNumber.fst_eps, smul_eq_mul, mul_zero, add_zero,
      mul_one]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
      TrivSqZeroExt.snd_one, DualNumber.snd_eps, mul_zero, smul_eq_mul, zero_add,
      mul_one]

/-- `dualForm K` vanishes on zero products of dual numbers. -/
theorem dualForm_eq_zero_of_mul_eq_zero {x y : DualNumber K} (hxy : x * y = 0) :
    dualForm K x y = 0 := by
  have h1 : TrivSqZeroExt.fst x * TrivSqZeroExt.fst y = 0 := by
    have := congrArg TrivSqZeroExt.fst hxy
    simpa using this
  have h2 : TrivSqZeroExt.fst x * TrivSqZeroExt.snd y +
      TrivSqZeroExt.snd x * TrivSqZeroExt.fst y = 0 := by
    have := congrArg TrivSqZeroExt.snd hxy
    simpa [DualNumber.snd_mul] using this
  rw [dualForm_apply]
  by_cases hx : TrivSqZeroExt.fst x = 0
  · simp [hx]
  · have hy : TrivSqZeroExt.fst y = 0 :=
      (mul_eq_zero.mp h1).resolve_left hx
    have := h2
    simpa [hy] using this

/-- The dual numbers over any field are not zpd (Brešar Example 2.23). -/
theorem dualNumber_not_isZPDAlgebra : ¬ IsZPDAlgebra (K := K) (A := DualNumber K) := by
  intro h
  have hcond : ∀ x y : DualNumber K,
      mulBilin (K := K) x y = 0 → dualForm K x y = 0 := by
    intro x y hxy
    apply dualForm_eq_zero_of_mul_eq_zero K
    simpa [mulBilin] using hxy
  obtain ⟨τ, hτ⟩ := h (dualForm K) hcond
  have h1 : τ (DualNumber.eps) = 1 := by
    have h' := hτ 1 DualNumber.eps
    rw [dualForm_apply] at h'
    have hm : mulBilin (K := K) (1 : DualNumber K) DualNumber.eps = DualNumber.eps := by
      simp [mulBilin]
    rw [hm] at h'
    have hval : TrivSqZeroExt.fst (1 : DualNumber K) *
        TrivSqZeroExt.snd (DualNumber.eps) = 1 := by
      rw [TrivSqZeroExt.fst_one, DualNumber.snd_eps, mul_one]
    rw [hval] at h'
    exact h'.symm
  have h2 : τ (DualNumber.eps) = 0 := by
    have h' := hτ DualNumber.eps 1
    rw [dualForm_apply] at h'
    have hm : mulBilin (K := K) DualNumber.eps (1 : DualNumber K) = DualNumber.eps := by
      simp [mulBilin]
    rw [hm] at h'
    have hval : TrivSqZeroExt.fst (DualNumber.eps) *
        TrivSqZeroExt.snd (1 : DualNumber K) = 0 := by
      rw [DualNumber.fst_eps, zero_mul]
    rw [hval] at h'
    exact h'.symm
  rw [h1] at h2
  norm_num at h2

/-- The dual numbers over any field are zLpd (by commutativity). -/
theorem dualNumber_isZLPDAlgebra : IsZLPDAlgebra (K := K) (A := DualNumber K) :=
  isZLPD_of_commutative (fun x y => mul_comm x y)

/-! ## Characteristic two: the dual numbers are zJpd -/

/-- The Jordan product on the dual numbers vanishes when `2 = 0` in `K`. -/
theorem dualNumber_jordanBilin_eq_zero_of_two_eq_zero (h2 : (2 : K) = 0)
    (x y : DualNumber K) :
    jordanBilin (K := K) x y = 0 := by
  rw [jordanBilin_apply, mul_comm y x]
  calc x * y + x * y = (2 : K) • (x * y) := (two_smul K (x * y)).symm
    _ = 0 := by rw [h2, zero_smul]

/-- In characteristic two, the Jordan product on the dual numbers vanishes
identically. -/
theorem dualNumber_jordanBilin_eq_zero [CharP K 2] (x y : DualNumber K) :
    jordanBilin (K := K) x y = 0 :=
  dualNumber_jordanBilin_eq_zero_of_two_eq_zero K (CharP.cast_eq_zero K 2) x y

/-- Over a field in which `2 = 0`, the dual numbers are zJpd. -/
theorem dualNumber_isZJPDAlgebra_of_two_eq_zero (h2 : (2 : K) = 0) :
    IsZJPDAlgebra (K := K) (A := DualNumber K) := by
  intro φ hzero
  refine ⟨0, ?_⟩
  intro x y
  have hj := dualNumber_jordanBilin_eq_zero_of_two_eq_zero K h2 x y
  have hφ : φ x y = 0 := hzero x y hj
  rw [hφ, hj, map_zero]

/-- Over a field of characteristic two, the dual numbers are zJpd. -/
theorem dualNumber_isZJPDAlgebra [CharP K 2] :
    IsZJPDAlgebra (K := K) (A := DualNumber K) :=
  dualNumber_isZJPDAlgebra_of_two_eq_zero K (CharP.cast_eq_zero K 2)

/-- Kernel/zero-product-span form of the dual-number counterexample. -/
theorem dualNumber_ker_ne_Z2 :
    LinearMap.ker (tensorMul (mulBilin (K := K) (A := DualNumber K))) ≠
      Z2 (mulBilin (K := K) (A := DualNumber K)) := by
  intro h
  exact dualNumber_not_isZPDAlgebra K
    ((isZPD_iff_ker_eq (mulBilin (K := K) (A := DualNumber K))).mpr h)

/-! ## Explicit zero-product tensor computation -/

/-- The linear functional on `D ⊗ D` induced by `dualForm`. -/
noncomputable def dualTensorForm :
    DualNumber K ⊗[K] DualNumber K →ₗ[K] K :=
  TensorProduct.lift (dualForm K)

@[simp]
theorem dualTensorForm_tmul (x y : DualNumber K) :
    dualTensorForm K (x ⊗ₜ[K] y) =
      TrivSqZeroExt.fst x * TrivSqZeroExt.snd y := by
  simp [dualTensorForm]

/-- Exact computation: `Z₂(DualNumber K)` is the one-dimensional span of
`ε ⊗ ε` over any field. -/
theorem dualNumber_Z2Algebra :
    Z2Algebra (K := K) (A := DualNumber K) =
      K ∙ (DualNumber.eps ⊗ₜ[K] DualNumber.eps) := by
  rw [Z2Algebra_eq_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro t ⟨x, y, hxy, rfl⟩
    change x ⊗ₜ[K] y ∈ K ∙ (DualNumber.eps ⊗ₜ[K] DualNumber.eps)
    rw [Submodule.mem_span_singleton]
    have h1 : TrivSqZeroExt.fst x * TrivSqZeroExt.fst y = 0 := by
      have := congrArg TrivSqZeroExt.fst hxy
      simpa using this
    have h2 : TrivSqZeroExt.fst x * TrivSqZeroExt.snd y +
        TrivSqZeroExt.snd x * TrivSqZeroExt.fst y = 0 := by
      have := congrArg TrivSqZeroExt.snd hxy
      simpa [DualNumber.snd_mul] using this
    by_cases hx : TrivSqZeroExt.fst x = 0
    · have hx_eq : x = TrivSqZeroExt.snd x • DualNumber.eps := by
        have h := dualNumber_eq_fst_smul_one_add_snd_smul_eps K x
        simp only [hx, zero_smul, zero_add] at h
        exact h
      by_cases hxb : TrivSqZeroExt.snd x = 0
      · have hx0 : x = 0 := by
          apply TrivSqZeroExt.ext
          · exact hx
          · exact hxb
        refine ⟨0, ?_⟩
        simp [hx0]
      · have hy : TrivSqZeroExt.fst y = 0 := by
          have hzero : TrivSqZeroExt.snd x * TrivSqZeroExt.fst y = 0 := by
            simpa [hx] using h2
          exact (mul_eq_zero.mp hzero).resolve_left hxb
        have hy_eq : y = TrivSqZeroExt.snd y • DualNumber.eps := by
          have h := dualNumber_eq_fst_smul_one_add_snd_smul_eps K y
          simp only [hy, zero_smul, zero_add] at h
          exact h
        refine ⟨TrivSqZeroExt.snd x * TrivSqZeroExt.snd y, ?_⟩
        conv_rhs => rw [hx_eq, hy_eq]
        exact (TensorProduct.smul_tmul_smul (R := K) (M := DualNumber K)
          (N := DualNumber K) (TrivSqZeroExt.snd x)
          (TrivSqZeroExt.snd y)
          (DualNumber.eps : DualNumber K) (DualNumber.eps : DualNumber K)).symm
    · have hy : TrivSqZeroExt.fst y = 0 := by
        rcases mul_eq_zero.mp h1 with h' | h'
        · exact absurd h' hx
        · exact h'
      have hyb : TrivSqZeroExt.snd y = 0 := by
        have hzero : TrivSqZeroExt.fst x * TrivSqZeroExt.snd y = 0 := by
          simpa [hy] using h2
        exact (mul_eq_zero.mp hzero).resolve_left hx
      have hy0 : y = 0 := by
        apply TrivSqZeroExt.ext
        · exact hy
        · exact hyb
      refine ⟨0, ?_⟩
      simp [hy0]
  · rw [Submodule.span_le]
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    subst t
    exact Submodule.subset_span ⟨DualNumber.eps, DualNumber.eps,
      DualNumber.eps_mul_eps, rfl⟩

/-- The explicit witness: `ε ⊗ 1 - 1 ⊗ ε` lies in the kernel of the
multiplication map `D ⊗ D → D` but not in the zero-product tensor span
`Z₂(D)`. -/
theorem dualNumber_witness_ker_not_Z2 :
    (DualNumber.eps ⊗ₜ[K] (1 : DualNumber K) -
        (1 : DualNumber K) ⊗ₜ[K] DualNumber.eps) ∈
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := DualNumber K))) ∧
    (DualNumber.eps ⊗ₜ[K] (1 : DualNumber K) -
        (1 : DualNumber K) ⊗ₜ[K] DualNumber.eps) ∉
      Z2Algebra (K := K) (A := DualNumber K) := by
  constructor
  · rw [LinearMap.mem_ker, map_sub]
    simp [tensorMul, mulBilin]
  · rw [dualNumber_Z2Algebra]
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval := congrArg (dualTensorForm K) hc
    have hcval : dualTensorForm K
        (c • (DualNumber.eps ⊗ₜ[K] DualNumber.eps)) = 0 := by
      simp only [map_smul, dualTensorForm_tmul, DualNumber.fst_eps, zero_mul, smul_zero]
    rw [hcval] at hval
    have hleft : dualTensorForm K
        (DualNumber.eps ⊗ₜ[K] (1 : DualNumber K) -
          (1 : DualNumber K) ⊗ₜ[K] DualNumber.eps) = -1 := by
      simp only [map_sub, dualTensorForm_tmul, DualNumber.fst_eps, DualNumber.snd_eps,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, zero_mul, mul_one, sub_zero,
        zero_sub]
    rw [hleft] at hval
    norm_num at hval

end DualNumberModel

end Zpd
