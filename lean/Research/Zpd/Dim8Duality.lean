import Research.Zpd.Dim8NonSplit

/-!
# Duality and annihilator characterization of two-sided ZPD algebras

This file develops the dual-space formulation of the two-sided zero product
determined (2-zpd) condition for a finite-dimensional unital associative
`F`-algebra `A`, complementing the primal tensor criterion
`ZpdPaper.lem_two_sided_criterion`.

The main objects are:
* `formEquiv`: the linear equivalence between bilinear forms on `A` and linear
  functionals on `A ⊗[F] A`;
* `twoSidedZeroFormSpace`: bilinear forms vanishing on every two-sided zero
  pair `(x, y)` (i.e. `x * y = y * x = 0`);
* `dualFactorSpace`: the range of the dual map `T_A^*`, i.e. functionals on
  `A ⊗[F] A` of the form `x ⊗ y ↦ τ₁ (x * y) + τ₂ (y * x)`;
* `factorFormSpace`: the corresponding space of bilinear forms of the shape
  `(x, y) ↦ τ₁ (x * y) + τ₂ (y * x)`.

The central results are:
* `isTwoSidedZPDAlgebra_iff_dualFactorSpace_eq_dualAnnihilator`:
  `A` is 2-zpd iff `range T_A^* = W_0(A)^⊥`;
* `delta_eq_finrank_dualAnnihilator_sub`:
  `δ(A) = dim W_0(A)^⊥ - rank T_A`;
* `delta_eq_finrank_twoSidedZeroFormSpace_sub`: the same formula in terms of
  spaces of bilinear forms;
* `delta_eq_zero_iff_isTwoSidedZPDAlgebra`: `δ(A) = 0 ↔ A` is 2-zpd.
-/

open scoped TensorProduct
open LinearMap
open Zpd

set_option linter.unusedSectionVars false

namespace ZpdPaper
namespace Duality

universe u v

noncomputable section

variable {F : Type u} {A : Type v} [Field F] [Ring A] [Algebra F A]

/-! ## Bilinear forms versus functionals on the tensor square -/

/-- Linear equivalence between bilinear forms on `A` and linear functionals on
`A ⊗[F] A`. -/
def formEquiv : (A →ₗ[F] A →ₗ[F] F) ≃ₗ[F] Module.Dual F (A ⊗[F] A) :=
  TensorProduct.lift.equiv (RingHom.id F) A A F

/-- Evaluation of `formEquiv φ` on a pure tensor. -/
@[simp]
lemma formEquiv_apply_tmul (φ : A →ₗ[F] A →ₗ[F] F) (x y : A) :
    formEquiv (F := F) (A := A) φ (x ⊗ₜ[F] y) = φ x y := by
  change TensorProduct.lift.equiv (RingHom.id F) A A F φ (x ⊗ₜ[F] y) = φ x y
  exact TensorProduct.lift.equiv_apply (RingHom.id F) A A F φ x y

/-- Evaluation of the inverse equivalence on a pure tensor. -/
@[simp]
lemma formEquiv_symm_apply (Φ : Module.Dual F (A ⊗[F] A)) (x y : A) :
    (formEquiv (F := F) (A := A)).symm Φ x y = Φ (x ⊗ₜ[F] y) := rfl

/-- Evaluation of the coerced linear map `formEquiv` on a pure tensor. -/
@[simp]
lemma formEquiv_toLinearMap_apply_tmul (φ : A →ₗ[F] A →ₗ[F] F) (x y : A) :
    (formEquiv (F := F) (A := A)).toLinearMap φ (x ⊗ₜ[F] y) = φ x y :=
  formEquiv_apply_tmul φ x y

/-! ## The space of forms vanishing on two-sided zero pairs -/

/-- Bilinear forms on `A` that vanish on every two-sided zero pair
`(x, y)` with `x * y = y * x = 0`. -/
def twoSidedZeroFormSpace : Submodule F (A →ₗ[F] A →ₗ[F] F) where
  carrier := {φ | ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0}
  zero_mem' := by
    intro x y _ _
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
  add_mem' := by
    intro φ ψ hφ hψ x y hxy hyx
    rw [LinearMap.add_apply, LinearMap.add_apply, hφ x y hxy hyx,
      hψ x y hxy hyx, add_zero]
  smul_mem' := by
    intro c φ hφ x y hxy hyx
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hφ x y hxy hyx, smul_zero]

lemma mem_twoSidedZeroFormSpace (φ : A →ₗ[F] A →ₗ[F] F) :
    φ ∈ twoSidedZeroFormSpace (F := F) (A := A) ↔
      ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0 :=
  Iff.rfl

/-- A functional on `A ⊗[F] A` belongs to the dual annihilator of `W_0(A)` iff
the associated bilinear form vanishes on every two-sided zero pair. -/
lemma formEquiv_mem_dualAnnihilator_iff (φ : A →ₗ[F] A →ₗ[F] F) :
    formEquiv (F := F) (A := A) φ ∈ (W0 F A).dualAnnihilator ↔
      ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h x y hxy hyx
    have hmem : x ⊗ₜ[F] y ∈ W0 F A := by
      change x ⊗ₜ[F] y ∈ Zpd.Z2TwoSided (K := F) (A := A)
      exact Submodule.subset_span ⟨x, y, hxy, hyx, rfl⟩
    have hval := h (x ⊗ₜ[F] y) hmem
    rwa [formEquiv_apply_tmul] at hval
  · intro h w hw
    change w ∈ Submodule.span F
      {t : A ⊗[F] A | ∃ x y : A, x * y = 0 ∧ y * x = 0 ∧ t = x ⊗ₜ[F] y} at hw
    induction hw using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨x, y, hxy, hyx, rfl⟩
      rw [formEquiv_apply_tmul]
      exact h x y hxy hyx
    | zero => exact map_zero _
    | add u v _ _ ihu ihv =>
      rw [map_add, ihu, ihv, add_zero]
    | smul c u _ ihu =>
      rw [map_smul, ihu, smul_zero]

/-- Identifying the space of forms vanishing on two-sided zero pairs with the
annihilator of `W_0(A)` via `formEquiv`. -/
lemma twoSidedZeroFormSpace_eq_comap :
    twoSidedZeroFormSpace (F := F) (A := A) =
      (W0 F A).dualAnnihilator.comap
        (formEquiv (F := F) (A := A)).toLinearMap := by
  ext φ
  rw [Submodule.mem_comap, mem_twoSidedZeroFormSpace]
  exact (formEquiv_mem_dualAnnihilator_iff φ).symm

/-- The image of `twoSidedZeroFormSpace` under `formEquiv` is `W_0(A)^⊥`. -/
lemma map_formEquiv_twoSidedZeroFormSpace :
    Submodule.map (formEquiv (F := F) (A := A)).toLinearMap
        (twoSidedZeroFormSpace (F := F) (A := A)) =
      (W0 F A).dualAnnihilator := by
  apply le_antisymm
  · rintro Φ ⟨φ, hφ, rfl⟩
    exact (formEquiv_mem_dualAnnihilator_iff φ).mpr hφ
  · intro Φ hΦ
    refine ⟨(formEquiv (F := F) (A := A)).symm Φ, ?_, ?_⟩
    · have hmem : formEquiv (F := F) (A := A)
          ((formEquiv (F := F) (A := A)).symm Φ) ∈ (W0 F A).dualAnnihilator := by
        rw [LinearEquiv.apply_symm_apply]
        exact hΦ
      exact (formEquiv_mem_dualAnnihilator_iff _).mp hmem
    · exact LinearEquiv.apply_symm_apply (formEquiv (F := F) (A := A)) Φ

/-! ## The factorizable forms (the range of `T_A^*`) -/

/-- The range of the dual map `T_A^*`. -/
def dualFactorSpace : Submodule F (Module.Dual F (A ⊗[F] A)) :=
  LinearMap.range (TA F A).dualMap

/-- Bilinear forms of the form `(x, y) ↦ τ₁ (x * y) + τ₂ (y * x)`. -/
def factorFormSpace : Submodule F (A →ₗ[F] A →ₗ[F] F) :=
  (dualFactorSpace (F := F) (A := A)).comap
    (formEquiv (F := F) (A := A)).toLinearMap

/-- Membership in `factorFormSpace` is exactly factorization through the two
products `(x, y) ↦ (x * y, y * x)`. -/
lemma mem_factorFormSpace_iff (φ : A →ₗ[F] A →ₗ[F] F) :
    φ ∈ factorFormSpace (F := F) (A := A) ↔
      ∃ τ₁ τ₂ : A →ₗ[F] F, ∀ x y : A, φ x y = τ₁ (x * y) + τ₂ (y * x) := by
  constructor
  · intro hφ
    rw [factorFormSpace, Submodule.mem_comap] at hφ
    rcases hφ with ⟨β, hβ⟩
    refine ⟨β.comp (LinearMap.inl F A A), β.comp (LinearMap.inr F A A), ?_⟩
    intro x y
    have hsum : β (x * y, y * x) =
        β (x * y, 0) + β (0, y * x) := by
      have hp : ((x * y, y * x) : A × A) = (x * y, 0) + (0, y * x) := by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
      rw [hp, map_add]
    have hval : (formEquiv (F := F) (A := A)).toLinearMap φ (x ⊗ₜ[F] y) = φ x y :=
      formEquiv_toLinearMap_apply_tmul φ x y
    have h := congrArg (fun Φ : Module.Dual F (A ⊗[F] A) => Φ (x ⊗ₜ[F] y)) hβ
    rw [LinearMap.dualMap_apply, TA_tmul, hval] at h
    exact (show φ x y = β (x * y, y * x) from h.symm).trans hsum
  · rintro ⟨τ₁, τ₂, hφ⟩
    rw [factorFormSpace, Submodule.mem_comap]
    let β : Module.Dual F (A × A) :=
      { toFun := fun p => τ₁ p.1 + τ₂ p.2
        map_add' := by
          intro p q
          rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
          ring
        map_smul' := by
          intro c p
          rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, smul_add]
          rfl }
    refine ⟨β, ?_⟩
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.dualMap_apply, TA_tmul]
      change β (x * y, y * x) =
        (formEquiv (F := F) (A := A)).toLinearMap φ (x ⊗ₜ[F] y)
      rw [formEquiv_toLinearMap_apply_tmul]
      rw [hφ x y]
      rfl
    | add u v ihu ihv =>
      rw [map_add, map_add, ihu, ihv]

/-- The image of `factorFormSpace` under `formEquiv` is `range T_A^*`. -/
lemma map_formEquiv_factorFormSpace :
    Submodule.map (formEquiv (F := F) (A := A)).toLinearMap
        (factorFormSpace (F := F) (A := A)) =
      dualFactorSpace (F := F) (A := A) := by
  apply le_antisymm
  · rintro Φ ⟨φ, hφ, rfl⟩
    exact hφ
  · intro Φ hΦ
    refine ⟨(formEquiv (F := F) (A := A)).symm Φ, ?_,
      LinearEquiv.apply_symm_apply (formEquiv (F := F) (A := A)) Φ⟩
    change (formEquiv (F := F) (A := A)).toLinearMap
        ((formEquiv (F := F) (A := A)).symm Φ) ∈ dualFactorSpace (F := F) (A := A)
    have hconv : (formEquiv (F := F) (A := A)).toLinearMap
        ((formEquiv (F := F) (A := A)).symm Φ) = Φ :=
      LinearEquiv.apply_symm_apply (formEquiv (F := F) (A := A)) Φ
    rw [hconv]
    exact hΦ

/-- Every factorizable form vanishes on two-sided zero pairs. -/
lemma factorFormSpace_le_twoSidedZeroFormSpace :
    factorFormSpace (F := F) (A := A) ≤
      twoSidedZeroFormSpace (F := F) (A := A) := by
  intro φ hφ
  rw [mem_factorFormSpace_iff] at hφ
  rcases hφ with ⟨τ₁, τ₂, hφ⟩
  intro x y hxy hyx
  rw [hφ x y, hxy, hyx, map_zero, map_zero, add_zero]

/-! ## Equivalence with the bilinear-map definition of 2-zpd -/

/-- The bilinear-map definition of two-sided ZPD is equivalent to the equality
of the space of forms vanishing on two-sided zero pairs with the factorizable
forms `τ₁(xy) + τ₂(yx)`. -/
theorem isTwoSidedZPDAlgebra_iff_factorFormSpace_eq :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔
      factorFormSpace (F := F) (A := A) =
        twoSidedZeroFormSpace (F := F) (A := A) := by
  constructor
  · intro hz
    apply le_antisymm factorFormSpace_le_twoSidedZeroFormSpace
    intro φ hφ
    have hzero : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0 := hφ
    obtain ⟨τ₁, τ₂, hτ⟩ := hz φ hzero
    rw [mem_factorFormSpace_iff]
    exact ⟨τ₁, τ₂, fun x y => hτ x y⟩
  · intro heq φ hzero
    have hmem : φ ∈ twoSidedZeroFormSpace (F := F) (A := A) := hzero
    rw [← heq] at hmem
    rw [mem_factorFormSpace_iff] at hmem
    exact hmem

/-- Inclusion `W_0(A) ≤ ker T_A`, already implicit in the definition of
`W_0(A)` as the span of two-sided zero-product tensors. -/
lemma W0_le_ker_TA : W0 F A ≤ LinearMap.ker (TA F A) := by
  rw [W0, Zpd.Z2TwoSided, Submodule.span_le]
  rintro t ⟨x, y, hxy, hyx, rfl⟩
  change TA F A (x ⊗ₜ[F] y) = 0
  rw [TA_tmul, hxy, hyx]
  rfl

/-- The dual range of `T_A` is exactly the annihilator of `ker T_A`
(finite-dimensional version). -/
theorem range_TA_dualMap_eq_dualAnnihilator_ker [FiniteDimensional F A] :
    LinearMap.range (TA F A).dualMap =
      (LinearMap.ker (TA F A)).dualAnnihilator :=
  LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective
    (TA F A)
    (LinearMap.dualMap_surjective_of_injective
      (LinearMap.range (TA F A)).injective_subtype)

/-- The range of `T_A^*` is contained in the annihilator of `W_0(A)`. -/
lemma dualFactorSpace_le_dualAnnihilator :
    dualFactorSpace (F := F) (A := A) ≤ (W0 F A).dualAnnihilator := by
  intro Φ hΦ
  rcases hΦ with ⟨β, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro w hw
  rw [LinearMap.dualMap_apply]
  have hwker : w ∈ LinearMap.ker (TA F A) := W0_le_ker_TA (F := F) (A := A) hw
  rw [LinearMap.mem_ker.mp hwker, map_zero]

/-- Dual annihilator form of the 2-zpd criterion:
`A` is 2-zpd iff `range T_A^* = W_0(A)^⊥`. -/
theorem isTwoSidedZPDAlgebra_iff_dualFactorSpace_eq_dualAnnihilator :
    IsTwoSidedZPDAlgebra (K := F) (A := A) ↔
      dualFactorSpace (F := F) (A := A) = (W0 F A).dualAnnihilator := by
  constructor
  · intro hz
    apply le_antisymm dualFactorSpace_le_dualAnnihilator
    · intro Φ hΦ
      let φ : A →ₗ[F] A →ₗ[F] F := (formEquiv (F := F) (A := A)).symm Φ
      have hφeq : formEquiv (F := F) (A := A) φ = Φ :=
        LinearEquiv.apply_symm_apply (formEquiv (F := F) (A := A)) Φ
      have hφmem : φ ∈ twoSidedZeroFormSpace (F := F) (A := A) := by
        have hmem : formEquiv (F := F) (A := A) φ ∈ (W0 F A).dualAnnihilator := by
          rw [hφeq]
          exact hΦ
        exact (formEquiv_mem_dualAnnihilator_iff φ).mp hmem
      have hφfac : φ ∈ factorFormSpace (F := F) (A := A) := by
        have heq := (isTwoSidedZPDAlgebra_iff_factorFormSpace_eq).mp hz
        rw [heq]
        exact hφmem
      rw [factorFormSpace, Submodule.mem_comap] at hφfac
      have hconv : (formEquiv (F := F) (A := A)).toLinearMap φ = Φ := hφeq
      rw [hconv] at hφfac
      exact hφfac
  · intro heq
    rw [isTwoSidedZPDAlgebra_iff_factorFormSpace_eq]
    apply le_antisymm factorFormSpace_le_twoSidedZeroFormSpace
    intro φ hφ
    rw [factorFormSpace, Submodule.mem_comap]
    have hann : formEquiv (F := F) (A := A) φ ∈ (W0 F A).dualAnnihilator := by
      have := (formEquiv_mem_dualAnnihilator_iff φ).mpr hφ
      exact this
    rwa [heq]

/-! ## Kernel of `T_A^*` and the commutator subspace -/

/-- The linear map `A^* → (A × A)^*`, `τ ↦ ((u, v) ↦ τ (u - v))`. -/
def commFunctionalToProdDual : (A →ₗ[F] F) →ₗ[F] Module.Dual F (A × A) where
  toFun τ := τ.comp (pairDiff F A)
  map_add' τ σ := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    change (τ + σ) (u - v) = τ (u - v) + σ (u - v)
    rw [LinearMap.add_apply]
  map_smul' c τ := by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    change (c • τ) (u - v) = c • (τ (u - v))
    rw [LinearMap.smul_apply]

lemma commFunctionalToProdDual_apply (τ : A →ₗ[F] F) (u v : A) :
    commFunctionalToProdDual (F := F) (A := A) τ (u, v) = τ (u - v) :=
  rfl

/-- The kernel of `T_A^*` consists of functionals of the form
`(u, v) ↦ τ (u - v)` with `τ` vanishing on the commutator subspace `[A, A]`. -/
lemma mem_ker_TA_dualMap_iff (β : Module.Dual F (A × A)) :
    β ∈ LinearMap.ker (TA F A).dualMap ↔
      ∃ τ : A →ₗ[F] F,
        τ ∈ (commutatorSubspace F A).dualAnnihilator ∧
          β = commFunctionalToProdDual (F := F) (A := A) τ := by
  constructor
  · intro hβ
    have hβ0 : (TA F A).dualMap β = 0 := LinearMap.mem_ker.mp hβ
    have hzero : ∀ z : A ⊗[F] A, β (TA F A z) = 0 := by
      intro z
      have h := congrArg (fun Φ : Module.Dual F (A ⊗[F] A) => Φ z) hβ0
      rw [LinearMap.zero_apply, LinearMap.dualMap_apply] at h
      exact h
    let τ : A →ₗ[F] F := β.comp (LinearMap.inl F A A)
    have hsplit : ∀ u v : A, β (u, v) = β (u, 0) + β (0, v) := by
      intro u v
      have hp : ((u, v) : A × A) = (u, 0) + (0, v) := by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
      rw [hp, map_add]
    have hneg : ∀ v : A, β (0, v) = -β (v, 0) := by
      intro v
      have hvv : β (v, v) = 0 := by
        have h := hzero (v ⊗ₜ[F] (1 : A))
        rw [TA_tmul, mul_one, one_mul] at h
        exact h
      have hsum : β (v, 0) + β (0, v) = 0 := by
        rw [← hsplit v v]
        exact hvv
      calc β (0, v) = (β (v, 0) + β (0, v)) - β (v, 0) := by abel
        _ = -β (v, 0) := by rw [hsum]; abel
    have hβeq : ∀ u v : A, β (u, v) = τ (u - v) := by
      intro u v
      have hsub : β (u - v, 0) = β (u, 0) - β (v, 0) := by
        have hp : ((u - v, 0) : A × A) = (u, 0) - (v, 0) := by
          apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
        rw [hp, map_sub]
      change β (u, v) = β (u - v, 0)
      rw [hsplit u v, hneg v, hsub, sub_eq_add_neg]
    have hτann : τ ∈ (commutatorSubspace F A).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨x, y, rfl⟩
        change τ (x * y - y * x) = 0
        rw [← hβeq (x * y) (y * x)]
        exact hzero (x ⊗ₜ[F] y)
      | zero => exact map_zero τ
      | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
      | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
    refine ⟨τ, hτann, ?_⟩
    apply LinearMap.ext
    rintro ⟨u, v⟩
    exact hβeq u v
  · rintro ⟨τ, hτ, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.zero_apply, LinearMap.dualMap_apply, TA_tmul]
      change commFunctionalToProdDual (F := F) (A := A) τ
        (x * y, y * x) = 0
      rw [commFunctionalToProdDual_apply]
      have hτval : τ (x * y - y * x) = 0 := by
        have h := hτ
        rw [Submodule.mem_dualAnnihilator] at h
        exact h (x * y - y * x) (Submodule.subset_span ⟨x, y, rfl⟩)
      exact hτval
    | add u v ihu ihv =>
      rw [map_add, map_add, ihu, ihv]

/-- Kernel description in range form: `ker T_A^*` is the image of
`[A, A]^⊥` under `τ ↦ ((u, v) ↦ τ (u - v))`. -/
theorem ker_TA_dualMap_eq_map :
    LinearMap.ker (TA F A).dualMap =
      Submodule.map (commFunctionalToProdDual (F := F) (A := A))
        (commutatorSubspace F A).dualAnnihilator := by
  ext β
  rw [Submodule.mem_map, mem_ker_TA_dualMap_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, rfl⟩

/-! ## Dimension formulas for the defect `δ(A)` -/

/-- The dual range has the same dimension as `range T_A`, namely
`dim A + dim [A, A]`. -/
theorem finrank_dualFactorSpace_eq [FiniteDimensional F A] :
    Module.finrank F (dualFactorSpace (F := F) (A := A)) =
      Module.finrank F A + Module.finrank F (commutatorSubspace F A) := by
  rw [dualFactorSpace, LinearMap.finrank_range_dualMap_eq_finrank_range]
  exact (lem_rank_identity (F := F) (A := A)).1

/-- The annihilator of `W_0(A)` has dimension `(dim A)^2 - dim W_0(A)`. -/
theorem finrank_dualAnnihilator_W0_eq [FiniteDimensional F A] :
    Module.finrank F ((W0 F A).dualAnnihilator) =
      (Module.finrank F A) ^ 2 - Module.finrank F (W0 F A) := by
  classical
  have hdim : Module.finrank F (A ⊗[F] A) = Module.finrank F A * Module.finrank F A :=
    Module.finrank_tensorProduct
  have hsum : Module.finrank F (W0 F A) +
      Module.finrank F ((W0 F A).dualAnnihilator) =
        Module.finrank F A * Module.finrank F A := by
    rw [← hdim]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq (W0 F A)
  rw [pow_two]
  exact (by rw [← hsum, Nat.add_sub_cancel_left] :
    Module.finrank F ((W0 F A).dualAnnihilator) =
      Module.finrank F A * Module.finrank F A - Module.finrank F (W0 F A))

/-- The space of forms vanishing on two-sided zero pairs has dimension
`(dim A)^2 - dim W_0(A)`. -/
theorem finrank_twoSidedZeroFormSpace_eq [FiniteDimensional F A] :
    Module.finrank F (twoSidedZeroFormSpace (F := F) (A := A)) =
      (Module.finrank F A) ^ 2 - Module.finrank F (W0 F A) := by
  classical
  have hmap : Module.finrank F (twoSidedZeroFormSpace (F := F) (A := A)) =
      Module.finrank F ((W0 F A).dualAnnihilator) := by
    rw [← map_formEquiv_twoSidedZeroFormSpace (F := F) (A := A)]
    exact (Submodule.equivMapOfInjective
      (formEquiv (F := F) (A := A)).toLinearMap
      (formEquiv (F := F) (A := A)).injective
      (twoSidedZeroFormSpace (F := F) (A := A))).finrank_eq
  rw [hmap, finrank_dualAnnihilator_W0_eq]

/-- The dimension of `factorFormSpace` equals `rank T_A`. -/
theorem finrank_factorFormSpace_eq [FiniteDimensional F A] :
    Module.finrank F (factorFormSpace (F := F) (A := A)) =
      Module.finrank F (dualFactorSpace (F := F) (A := A)) := by
  rw [← map_formEquiv_factorFormSpace (F := F) (A := A)]
  exact (Submodule.equivMapOfInjective
    (formEquiv (F := F) (A := A)).toLinearMap
    (formEquiv (F := F) (A := A)).injective
    (factorFormSpace (F := F) (A := A))).finrank_eq

/-- Defect formula in dual annihilator form:
`δ(A) = dim W_0(A)^⊥ - rank T_A`. -/
theorem delta_eq_finrank_dualAnnihilator_sub [FiniteDimensional F A] :
    delta F A =
      Module.finrank F ((W0 F A).dualAnnihilator) -
        Module.finrank F (dualFactorSpace (F := F) (A := A)) := by
  classical
  set n := Module.finrank F A
  set r := Module.finrank F (LinearMap.range (TA F A))
  set w := Module.finrank F (W0 F A)
  set a := Module.finrank F ((W0 F A).dualAnnihilator)
  have hker : Module.finrank F (LinearMap.ker (TA F A)) = n * n - r := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (TA F A)
    rw [Module.finrank_tensorProduct] at hrank
    have hsum : r + Module.finrank F (LinearMap.ker (TA F A)) = n * n := hrank
    calc Module.finrank F (LinearMap.ker (TA F A))
        = (r + Module.finrank F (LinearMap.ker (TA F A))) - r := by
            rw [Nat.add_sub_cancel_left]
      _ = n * n - r := by rw [hsum]
  have hann : a = n * n - w := by
    have hsum : w + a = n * n := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (W0 F A)
      rw [Module.finrank_tensorProduct] at h
      exact h
    calc a = (w + a) - w := by rw [Nat.add_sub_cancel_left]
      _ = n * n - w := by rw [hsum]
  have hdualr : Module.finrank F (dualFactorSpace (F := F) (A := A)) = r := by
    rw [dualFactorSpace, LinearMap.finrank_range_dualMap_eq_finrank_range]
  rw [delta, hker, hdualr, hann, Nat.sub_sub, Nat.sub_sub]
  rw [add_comm r w]

/-- Defect formula in terms of bilinear forms:
`δ(A) = dim (forms vanishing on two-sided zero pairs) - dim (factorizable forms)`. -/
theorem delta_eq_finrank_twoSidedZeroFormSpace_sub [FiniteDimensional F A] :
    delta F A =
      Module.finrank F (twoSidedZeroFormSpace (F := F) (A := A)) -
        Module.finrank F (factorFormSpace (F := F) (A := A)) := by
  rw [delta_eq_finrank_dualAnnihilator_sub (F := F) (A := A)]
  rw [finrank_twoSidedZeroFormSpace_eq (F := F) (A := A)]
  rw [finrank_factorFormSpace_eq (F := F) (A := A)]
  rw [finrank_dualAnnihilator_W0_eq (F := F) (A := A)]

/-- The defect vanishes exactly for two-sided ZPD algebras. -/
theorem delta_eq_zero_iff_isTwoSidedZPDAlgebra [FiniteDimensional F A] :
    delta F A = 0 ↔ IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  set Z : Submodule F (A →ₗ[F] A →ₗ[F] F) :=
    twoSidedZeroFormSpace (F := F) (A := A)
  set W : Submodule F (A →ₗ[F] A →ₗ[F] F) :=
    factorFormSpace (F := F) (A := A)
  have hdelta : delta F A = Module.finrank F Z - Module.finrank F W := by
    dsimp only [Z, W]
    exact delta_eq_finrank_twoSidedZeroFormSpace_sub (F := F) (A := A)
  have hcrit : IsTwoSidedZPDAlgebra (K := F) (A := A) ↔ W = Z := by
    dsimp only [Z, W]
    exact isTwoSidedZPDAlgebra_iff_factorFormSpace_eq (F := F) (A := A)
  have hle : W ≤ Z := by
    dsimp only [Z, W]
    exact factorFormSpace_le_twoSidedZeroFormSpace (F := F) (A := A)
  rw [hcrit, hdelta]
  constructor
  · intro hδ
    have hZleW : Module.finrank F Z ≤ Module.finrank F W :=
      Nat.sub_eq_zero_iff_le.mp hδ
    have hWleZ : Module.finrank F W ≤ Module.finrank F Z :=
      Submodule.finrank_mono hle
    have hfin : Module.finrank F W = Module.finrank F Z :=
      le_antisymm hWleZ hZleW
    apply le_antisymm hle
    intro φ hφZ
    by_contra hφW
    have hnotle : ¬ Z ≤ W := by
      intro hZW
      exact hφW (hZW hφZ)
    have hproper : ∃ ψ, ψ ∈ Z ∧ ψ ∉ W := by
      by_contra h
      apply hnotle
      intro ψ hψZ
      by_contra hψW
      exact h ⟨ψ, hψZ, hψW⟩
    rcases hproper with ⟨ψ, hψZ, hψW⟩
    have hPZ : W ⊔ Submodule.span F {ψ} ≤ Z := by
      apply sup_le hle
      rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact hψZ
    have hmono : Module.finrank F
          (W ⊔ Submodule.span F {ψ} : Submodule F (A →ₗ[F] A →ₗ[F] F)) ≤
        Module.finrank F Z :=
      Submodule.finrank_mono hPZ
    have hsup := Submodule.finrank_sup_span_singleton
      (K := F) (V := A →ₗ[F] A →ₗ[F] F) (p := W) (v := ψ) hψW
    rw [hsup, hfin] at hmono
    exact Nat.not_succ_le_self (Module.finrank F Z) hmono
  · intro heq
    rw [heq]
    exact Nat.sub_self _

/-- Nonvanishing of the defect is equivalent to failure of the two-sided
condition. -/
theorem delta_ne_zero_iff_not_isTwoSidedZPDAlgebra [FiniteDimensional F A] :
    delta F A ≠ 0 ↔ ¬ IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  rw [Ne, delta_eq_zero_iff_isTwoSidedZPDAlgebra]

/-! ## Separating functionals as certificates of a positive defect -/

/-- Restriction of a functional on `A ⊗[F] A` to `ker T_A`. -/
def restrictToKer :
    Module.Dual F (A ⊗[F] A) →ₗ[F] Module.Dual F (LinearMap.ker (TA F A)) :=
  (LinearMap.ker (TA F A)).subtype.dualMap

/-- The restriction map kills exactly the annihilator of `ker T_A`. -/
lemma ker_restrictToKer :
    LinearMap.ker (restrictToKer (F := F) (A := A)) =
      (LinearMap.ker (TA F A)).dualAnnihilator := by
  rw [restrictToKer]
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range (R := F)
    (f := (LinearMap.ker (TA F A)).subtype)]
  rw [Submodule.range_subtype]

/-- In finite dimension the kernel of the restriction map is the range of
`T_A^*`. -/
lemma ker_restrictToKer_eq_dualFactorSpace [FiniteDimensional F A] :
    LinearMap.ker (restrictToKer (F := F) (A := A)) =
      dualFactorSpace (F := F) (A := A) := by
  rw [ker_restrictToKer, dualFactorSpace]
  exact (range_TA_dualMap_eq_dualAnnihilator_ker (F := F) (A := A)).symm

/-- If a functional vanishing on `W_0(A)` does not vanish on `ker T_A`, then `A`
is not two-sided ZPD. This is the dual-space form of the separating-functional
argument used for `D_8` and `Q_D`. -/
theorem not_isTwoSidedZPD_of_separating_functional
    (Φ : Module.Dual F (A ⊗[F] A))
    (hΦ : Φ ∈ (W0 F A).dualAnnihilator)
    (z : A ⊗[F] A) (hz : z ∈ LinearMap.ker (TA F A))
    (hval : Φ z ≠ 0) :
    ¬ IsTwoSidedZPDAlgebra (K := F) (A := A) := by
  intro hzpd
  have heq := (isTwoSidedZPDAlgebra_iff_dualFactorSpace_eq_dualAnnihilator).mp hzpd
  have hmem : Φ ∈ dualFactorSpace (F := F) (A := A) := by
    rw [heq]
    exact hΦ
  rcases hmem with ⟨β, hβ⟩
  have hzero : ((TA F A).dualMap β) z = 0 := by
    rw [LinearMap.dualMap_apply, LinearMap.mem_ker.mp hz, map_zero]
  have hΦz : Φ z = 0 := by
    rw [← hβ]
    exact hzero
  exact hval hΦz

/-- With a separating functional as above, the defect `δ(A)` is positive. -/
theorem delta_pos_of_separating_functional [FiniteDimensional F A]
    (Φ : Module.Dual F (A ⊗[F] A))
    (hΦ : Φ ∈ (W0 F A).dualAnnihilator)
    (z : A ⊗[F] A) (hz : z ∈ LinearMap.ker (TA F A))
    (hval : Φ z ≠ 0) :
    0 < delta F A := by
  have hnot := not_isTwoSidedZPD_of_separating_functional Φ hΦ z hz hval
  have hne : delta F A ≠ 0 := by
    rw [delta_ne_zero_iff_not_isTwoSidedZPDAlgebra]
    exact hnot
  exact Nat.pos_of_ne_zero hne

end

end Duality
end ZpdPaper
