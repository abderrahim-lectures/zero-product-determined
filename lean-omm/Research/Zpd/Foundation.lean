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

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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
  simp [tensorMul, lieBilin]

lemma tensorMul_jordanBilin_tmul (x y : A) :
    tensorMul (jordanBilin (K := K) (A := A)) (x ⊗ₜ[K] y) = x * y + y * x := by
  simp [tensorMul, jordanBilin]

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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
        simp [mul_one, one_mul]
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

end Research.Zpd

namespace Research.Zpd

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

end Research.Zpd

namespace Research.Zpd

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
      _ = τ (mulMultilinear (K := K) (A := A) a) := by simp

end Research.Zpd
