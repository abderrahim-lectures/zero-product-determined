import Research.Zpd.Foundation

open Research.Zpd

/-!
# Bilinear-map layer for the Munn algebra paper (Block B)

This file develops the general bilinear-map vocabulary needed for the
structural reductions of `papers/zpd-munn-algebras.tex` (Block B):

* `zeroProd`, `Z2B`, `tensorB`: zero-product tensors and the linearization of
  an arbitrary bilinear map `f : V →ₗ[F] V →ₗ[F] W`;
* `IsZPDBilin`: the zero-product-determined criterion for a bilinear map
  (every bilinear form vanishing on zero pairs factors through `f`);
* `isZPDBilin_iff_ker_eq`: the kernel form `ker f̃ = Z₂(f)`;
* `IsZPBBilin`: zero-product balancedness for a bilinear multiplication on
  one space;
* transport of these notions along linear equivalences and along split
  coordinate projections (`isZPDBilin_comp_of_sections`).
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd
namespace MunnB

/-! ## Bilinear maps between possibly different spaces -/

section GeneralBilinear

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The set of pure tensors `x ⊗ y` on which the bilinear map `f` vanishes. -/
def zeroProd (f : V →ₗ[F] V →ₗ[F] W) : Set (V ⊗[F] V) :=
  {t | ∃ x y : V, f x y = 0 ∧ t = x ⊗ₜ[F] y}

/-- The zero-product tensor span `Z₂(f) = span {x ⊗ y | f x y = 0}`. -/
noncomputable def Z2B (f : V →ₗ[F] V →ₗ[F] W) : Submodule F (V ⊗[F] V) :=
  Submodule.span F (zeroProd f)

/-- Membership in the set of zero-product pure tensors. -/
@[simp]
lemma mem_zeroProd {f : V →ₗ[F] V →ₗ[F] W} {t : V ⊗[F] V} :
    t ∈ zeroProd f ↔ ∃ x y : V, f x y = 0 ∧ t = x ⊗ₜ[F] y := Iff.rfl

/-- A pure tensor on which `f` vanishes lies in `Z₂(f)`. -/
lemma tmul_mem_Z2B {f : V →ₗ[F] V →ₗ[F] W} {x y : V} (h : f x y = 0) :
    x ⊗ₜ[F] y ∈ Z2B f :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The linearization `f̃ : V ⊗_F V → W` of the bilinear map `f`. -/
noncomputable def tensorB (f : V →ₗ[F] V →ₗ[F] W) : V ⊗[F] V →ₗ[F] W :=
  TensorProduct.lift f

/-- `tensorB f` sends a pure tensor to `f x y`. -/
@[simp]
lemma tensorB_tmul (f : V →ₗ[F] V →ₗ[F] W) (x y : V) :
    tensorB f (x ⊗ₜ[F] y) = f x y := rfl

/-- The zero-product span is contained in the kernel of the linearization. -/
lemma Z2B_le_ker_tensorB (f : V →ₗ[F] V →ₗ[F] W) :
    Z2B f ≤ LinearMap.ker (tensorB f) := by
  rw [Z2B, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, tensorB_tmul, hxy]

/-- The bilinear-form criterion for a bilinear map `f : V × V → W`: every
bilinear form on `V` that vanishes on the zero pairs of `f` factors through
`f`. -/
def IsZPDBilin (f : V →ₗ[F] V →ₗ[F] W) : Prop :=
  ∀ ψ : V →ₗ[F] V →ₗ[F] F,
    (∀ x y : V, f x y = 0 → ψ x y = 0) →
    ∃ τ : W →ₗ[F] F, ∀ x y : V, ψ x y = τ (f x y)

/-- Kernel form of the bilinear-form criterion: `IsZPDBilin f` holds exactly
when `ker f̃ = Z₂(f)`. -/
theorem isZPDBilin_iff_ker_eq (f : V →ₗ[F] V →ₗ[F] W) :
    IsZPDBilin f ↔ LinearMap.ker (tensorB f) = Z2B f := by
  constructor
  · intro h
    -- One inclusion is automatic; for the converse separate a missing tensor
    -- by a linear functional vanishing on `Z₂(f)`.
    refine le_antisymm ?_ (Z2B_le_ker_tensorB f)
    intro z hz
    by_contra hzZ
    obtain ⟨g, hgz, hgker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (p := Z2B f) hzZ
        (inferInstance : Module.Projective F ((V ⊗[F] V) ⧸ Z2B f))
    have hgZ : ∀ y ∈ Z2B f, g y = 0 := by
      intro y hy
      have hmem : g y ∈ (Z2B f).map g := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [hgker] at hmem
      simpa only [Submodule.mem_bot] using hmem
    let ψ : V →ₗ[F] V →ₗ[F] F := TensorProduct.curry g
    have hψ : ∀ x y, ψ x y = g (x ⊗ₜ[F] y) := by
      intro x y
      rfl
    have hψzero : ∀ x y, f x y = 0 → ψ x y = 0 := by
      intro x y hxy
      rw [hψ]
      exact hgZ _ (tmul_mem_Z2B hxy)
    obtain ⟨τ, hτ⟩ := h ψ hψzero
    have hgeq : g = τ.comp (tensorB f) := by
      apply TensorProduct.ext'
      intro x y
      rw [← hψ, hτ]
      simp only [LinearMap.comp_apply, tensorB_tmul]
    have hgz0 : g z = 0 := by
      rw [hgeq, LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero]
    exact hgz hgz0
  · intro hker ψ hzero
    -- Conversely, a bilinear form vanishing on `ker f̃` descends to `range f̃`
    -- and extends from there to `W`.
    let Ψ : V ⊗[F] V →ₗ[F] F := TensorProduct.lift ψ
    have hΨt : ∀ x y, Ψ (x ⊗ₜ[F] y) = ψ x y := by
      intro x y
      simp only [Ψ, TensorProduct.lift.tmul]
    have hZ2ker : Z2B f ≤ LinearMap.ker Ψ := by
      rw [Z2B, Submodule.span_le]
      rintro t ⟨x, y, hxy, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hΨt]
      exact hzero x y hxy
    have hkerΨ : LinearMap.ker (tensorB f) ≤ LinearMap.ker Ψ := by
      rw [hker]
      exact hZ2ker
    let q := (LinearMap.ker (tensorB f)).liftQ Ψ hkerΨ
    let e := (tensorB f).quotKerEquivRange
    let τrange : LinearMap.range (tensorB f) →ₗ[F] F := q.comp e.symm.toLinearMap
    obtain ⟨τ, hτ⟩ := LinearMap.exists_extend τrange
    refine ⟨τ, ?_⟩
    intro x y
    let r : LinearMap.range (tensorB f) :=
      ⟨f x y, ⟨x ⊗ₜ[F] y, by simp only [tensorB_tmul]⟩⟩
    have hτr : τ (f x y) = τrange r := by
      have h := congr($hτ r)
      change τ ((LinearMap.range (tensorB f)).subtype r) = τrange r at h
      exact h
    have he_apply : e (Submodule.Quotient.mk (x ⊗ₜ[F] y)) = r := by
      apply Subtype.ext
      exact (LinearMap.quotKerEquivRange_apply_mk (f := tensorB f) (x ⊗ₜ[F] y)).trans
        (tensorB_tmul f x y)
    have he : e.symm r = Submodule.Quotient.mk (x ⊗ₜ[F] y) := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he_apply]
    calc ψ x y = q (e.symm r) := by
          rw [he]
          simp only [q, Submodule.liftQ_apply, hΨt]
      _ = τrange r := rfl
      _ = τ (f x y) := hτr.symm

/-! ### Transport along linear equivalences -/

/-- Reindex a bilinear functional along two linear maps into its argument
space. -/
def bilinComp {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (ψ : V₁ →ₗ[F] V₁ →ₗ[F] F) (u v : V₂ →ₗ[F] V₁) : V₂ →ₗ[F] V₂ →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => ψ (u x) (v y))
    (fun x₁ x₂ y => by
      simp only [map_add, LinearMap.add_apply])
    (fun c x y => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun x y₁ y₂ => by
      simp only [map_add, LinearMap.add_apply])
    (fun c x y => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])

/-- `bilinComp` evaluates as expected. -/
@[simp]
lemma bilinComp_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    (ψ : V₁ →ₗ[F] V₁ →ₗ[F] F) (u v : V₂ →ₗ[F] V₁) (x y : V₂) :
    bilinComp ψ u v x y = ψ (u x) (v y) := rfl

/-- `IsZPDBilin` is invariant under linear equivalences of source and target. -/
lemma isZPDBilin_congr_equiv {V' W' : Type*} [AddCommGroup V'] [Module F V']
    [AddCommGroup W'] [Module F W']
    (e : V ≃ₗ[F] V') (eW : W ≃ₗ[F] W')
    (f : V →ₗ[F] V →ₗ[F] W) (f' : V' →ₗ[F] V' →ₗ[F] W')
    (h : ∀ x y, f' (e x) (e y) = eW (f x y)) :
    IsZPDBilin f ↔ IsZPDBilin f' := by
  constructor
  · intro hf ψ' hψ'
    -- Pull `ψ'` back to `V` along `e`.
    let ψ : V →ₗ[F] V →ₗ[F] F := bilinComp ψ' e.toLinearMap e.toLinearMap
    have hψzero : ∀ x y, f x y = 0 → ψ x y = 0 := by
      intro x y hxy
      have h' : f' (e x) (e y) = 0 := by
        rw [h x y, hxy, map_zero]
      have hz := hψ' (e x) (e y) h'
      change ψ' (e x) (e y) = 0 at hz
      change ψ' (e x) (e y) = 0
      exact hz
    obtain ⟨τ, hτ⟩ := hf ψ hψzero
    refine ⟨τ.comp eW.symm.toLinearMap, ?_⟩
    intro x' y'
    have hxy := hτ (e.symm x') (e.symm y')
    have hψ'val : ψ' x' y' = ψ (e.symm x') (e.symm y') := by
      change ψ' x' y' = ψ' (e (e.symm x')) (e (e.symm y'))
      rw [e.apply_symm_apply x', e.apply_symm_apply y']
    have hval : f' x' y' = eW (f (e.symm x') (e.symm y')) := by
      conv_lhs => rw [← e.apply_symm_apply x', ← e.apply_symm_apply y']
      exact h (e.symm x') (e.symm y')
    calc ψ' x' y' = ψ (e.symm x') (e.symm y') := hψ'val
      _ = τ (f (e.symm x') (e.symm y')) := hxy
      _ = (τ.comp eW.symm.toLinearMap) (f' x' y') := by
            rw [hval]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [eW.symm_apply_apply]
  · intro hf' ψ hψ
    -- Push `ψ` forward to `V'` along `e`.
    let ψ' : V' →ₗ[F] V' →ₗ[F] F :=
      bilinComp ψ e.symm.toLinearMap e.symm.toLinearMap
    have hψ'zero : ∀ x' y', f' x' y' = 0 → ψ' x' y' = 0 := by
      intro x' y' hxy
      have hmem : f (e.symm x') (e.symm y') = 0 := by
        have hval : eW (f (e.symm x') (e.symm y')) = 0 := by
          rw [← h (e.symm x') (e.symm y'), e.apply_symm_apply, e.apply_symm_apply, hxy]
        exact eW.map_eq_zero_iff.mp hval
      have hz := hψ (e.symm x') (e.symm y') hmem
      change ψ (e.symm x') (e.symm y') = 0 at hz
      change ψ (e.symm x') (e.symm y') = 0
      exact hz
    obtain ⟨τ', hτ'⟩ := hf' ψ' hψ'zero
    refine ⟨τ'.comp eW.toLinearMap, ?_⟩
    intro x y
    have hxy' := hτ' (e x) (e y)
    have hval : ψ x y = ψ' (e x) (e y) := by
      change ψ x y = ψ (e.symm (e x)) (e.symm (e y))
      rw [e.symm_apply_apply x, e.symm_apply_apply y]
    calc ψ x y = ψ' (e x) (e y) := hval
      _ = τ' (f' (e x) (e y)) := hxy'
      _ = (τ'.comp eW.toLinearMap) (f x y) := by
            rw [h x y]
            change τ' (eW (f x y)) = τ' (eW (f x y))
            rfl

/-! ### Split coordinate projections -/

/-- If a bilinear map `f` factors through split surjections `π₁`, `π₂`, the
bilinear-form criterion for `f` is equivalent to the criterion for the
descended map `g`.  The sections guarantee that every coordinate pair of the
descended space occurs in `f`. -/
lemma isZPDBilin_comp_of_sections {X C : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup C] [Module F C]
    (π₁ π₂ : V →ₗ[F] X) (s₁ s₂ : X →ₗ[F] V)
    (h₁ : ∀ x, π₁ (s₁ x) = x) (h₂ : ∀ x, π₂ (s₂ x) = x)
    (f : V →ₗ[F] V →ₗ[F] C) (g : X →ₗ[F] X →ₗ[F] C)
    (hf : ∀ x y, f x y = g (π₁ x) (π₂ y)) :
    IsZPDBilin f ↔ IsZPDBilin g := by
  constructor
  · intro hfZ ψ hψ
    -- Compose `ψ` with `(π₁, π₂)` and apply the criterion for `f`.
    let ψV : V →ₗ[F] V →ₗ[F] F := bilinComp ψ π₁ π₂
    have hψVzero : ∀ x y, f x y = 0 → ψV x y = 0 := by
      intro x y hxy
      have hgxy : g (π₁ x) (π₂ y) = 0 := by
        rw [← hf x y]
        exact hxy
      simpa only [ψV, bilinComp_apply] using hψ (π₁ x) (π₂ y) hgxy
    obtain ⟨τ, hτ⟩ := hfZ ψV hψVzero
    refine ⟨τ, ?_⟩
    intro a b
    have h := hτ (s₁ a) (s₂ b)
    simpa only [ψV, bilinComp_apply, h₁, h₂, hf] using h
  · intro hgZ ψ hψ
    -- Restrict `ψ` to the sections and apply the criterion for `g`.
    let ψX : X →ₗ[F] X →ₗ[F] F := bilinComp ψ s₁ s₂
    have hψXzero : ∀ a b, g a b = 0 → ψX a b = 0 := by
      intro a b hab
      have hf0 : f (s₁ a) (s₂ b) = 0 := by
        rw [hf]
        simp only [h₁, h₂, hab]
      simpa only [ψX, bilinComp_apply] using hψ (s₁ a) (s₂ b) hf0
    obtain ⟨τ, hτ⟩ := hgZ ψX hψXzero
    refine ⟨τ, ?_⟩
    intro x y
    -- Split off the kernel parts `x₀` and `y₀`.
    let x₀ : V := x - s₁ (π₁ x)
    let y₀ : V := y - s₂ (π₂ y)
    have hx : x = s₁ (π₁ x) + x₀ := by
      simp only [x₀]
      exact (add_sub_cancel (s₁ (π₁ x)) x).symm
    have hy : y = s₂ (π₂ y) + y₀ := by
      simp only [y₀]
      exact (add_sub_cancel (s₂ (π₂ y)) y).symm
    have hπx : π₁ x₀ = 0 := by
      simp only [x₀, map_sub, LinearMap.comp_apply, h₁, sub_self]
    have hπy : π₂ y₀ = 0 := by
      simp only [y₀, map_sub, LinearMap.comp_apply, h₂, sub_self]
    have hx0y : ∀ z : V, ψ x₀ z = 0 := by
      intro z
      apply hψ
      rw [hf]
      simp only [hπx, LinearMap.map_zero, LinearMap.zero_apply]
    have hsy0 : ψ (s₁ (π₁ x)) y₀ = 0 := by
      apply hψ
      rw [hf]
      simp only [hπy, map_zero]
    have hxy : ψ x y = ψ (s₁ (π₁ x)) (s₂ (π₂ y)) := by
      conv_lhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply]
      rw [hsy0, hx0y, hx0y, add_zero, add_zero, add_zero]
    rw [hxy, hf x y]
    exact hτ (π₁ x) (π₂ y)

end GeneralBilinear

/-! ## Zero-product balancedness for a bilinear multiplication -/

section Balanced

variable {F : Type*} [Field F]
variable {A : Type*} [AddCommGroup A] [Module F A]

/-- Zero-product balancedness of a bilinear multiplication `μ : A × A → A`:
the associator tensors `(μ a b) ⊗ c - a ⊗ μ b c` lie in `Z₂(μ)`. -/
def IsZPBBilin (μ : A →ₗ[F] A →ₗ[F] A) : Prop :=
  ∀ a b c : A, (μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c) ∈ Z2B μ

/-- A bilinear form vanishing on zero products of a zero-product balanced
bilinear multiplication is balanced: `φ (μ a b) c = φ a (μ b c)`. -/
lemma balanced_apply_eq_of_zpb {μ : A →ₗ[F] A →ₗ[F] A} (hbal : IsZPBBilin μ)
    (φ : A →ₗ[F] A →ₗ[F] F) (hzero : ∀ x y, μ x y = 0 → φ x y = 0)
    (a b c : A) : φ (μ a b) c = φ a (μ b c) := by
  let Φ : A ⊗[F] A →ₗ[F] F := TensorProduct.lift φ
  have hΦt : ∀ x y, Φ (x ⊗ₜ[F] y) = φ x y := by
    intro x y
    simp only [Φ, TensorProduct.lift.tmul]
  have hkill : ∀ t ∈ Z2B μ, Φ t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      rcases ht with ⟨x, y, hxy, rfl⟩
      simp only [hΦt, hzero x y hxy]
    | zero => simp only [map_zero]
    | add x y hx hy ihx ihy =>
      simp only [map_add, ihx, ihy, add_zero]
    | smul k x hx ih =>
      simp only [map_smul, ih, smul_zero]
  have h0 : Φ ((μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c)) = 0 := hkill _ (hbal a b c)
  rw [map_sub, sub_eq_zero] at h0
  simp only [hΦt] at h0
  exact h0

/-- Every zero product determined bilinear multiplication is zero-product
balanced, provided it is associative. -/
lemma zpb_of_zpd {μ : A →ₗ[F] A →ₗ[F] A}
    (hassoc : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    (hzpd : IsZPDBilin μ) : IsZPBBilin μ := by
  intro a b c
  have hker : LinearMap.ker (tensorB μ) = Z2B μ := (isZPDBilin_iff_ker_eq μ).mp hzpd
  rw [← hker, LinearMap.mem_ker]
  simp only [map_sub, tensorB_tmul, hassoc, sub_self]

/-- A zero-product balanced bilinear multiplication with a (two-sided) unit is
zero product determined. -/
lemma zpd_of_zpb_of_unit {μ : A →ₗ[F] A →ₗ[F] A} (e : A)
    (_hleft : ∀ x, μ e x = x) (hright : ∀ x, μ x e = x)
    (hbal : IsZPBBilin μ) : IsZPDBilin μ := by
  intro φ hzero
  -- The candidate factorisation is `τ z = φ z e`.
  let τ : A →ₗ[F] F :=
    { toFun := fun z => φ z e
      map_add' := by
        intro z₁ z₂
        simp only [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c z
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] }
  refine ⟨τ, ?_⟩
  intro a b
  -- `φ a b = φ a (μ b e) = φ (μ a b) e = τ (μ a b)`.
  have hb : φ a b = φ a (μ b e) := by rw [hright b]
  have hbal_id := balanced_apply_eq_of_zpb hbal φ hzero a b e
  calc φ a b = φ a (μ b e) := hb
    _ = φ (μ a b) e := hbal_id.symm
    _ = τ (μ a b) := rfl

/-- The tensor square of a linear equivalence is injective. -/
lemma tensorMap_injective_equiv {A' : Type*} [AddCommGroup A'] [Module F A']
    (e : A ≃ₗ[F] A') :
    Function.Injective (TensorProduct.map e.toLinearMap e.toLinearMap) := by
  intro x y hxy
  have h := congrArg (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) hxy
  have hleft : ∀ z, TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
      (TensorProduct.map e.toLinearMap e.toLinearMap z) = z := by
    intro z
    rw [TensorProduct.map_map]
    have hcomp : (e.symm.toLinearMap).comp e.toLinearMap = LinearMap.id := by
      ext a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    rw [hcomp, TensorProduct.map_id]
    rfl
  rw [hleft x, hleft y] at h
  exact h

/-- Transport `Z₂(μ)` along a linear equivalence intertwining two bilinear
multiplications. -/
lemma map_Z2B {A' : Type*} [AddCommGroup A'] [Module F A']
    (e : A ≃ₗ[F] A') (μ : A →ₗ[F] A →ₗ[F] A) (μ' : A' →ₗ[F] A' →ₗ[F] A')
    (h : ∀ x y, μ' (e x) (e y) = e (μ x y)) :
    Submodule.map (TensorProduct.map e.toLinearMap e.toLinearMap) (Z2B μ) = Z2B μ' := by
  apply le_antisymm
  · -- One inclusion: each zero pair maps to a zero pair.
    rw [Z2B, Submodule.map_span, Submodule.span_le]
    rintro t ⟨u, hu, rfl⟩
    rcases hu with ⟨x, y, hxy, rfl⟩
    have hxy' : μ' (e x) (e y) = 0 := by
      rw [h x y, hxy, map_zero]
    have hmem : e x ⊗ₜ[F] e y ∈ Z2B μ' := tmul_mem_Z2B hxy'
    have hval : TensorProduct.map e.toLinearMap e.toLinearMap (x ⊗ₜ[F] y) =
        e x ⊗ₜ[F] e y := by
      rw [TensorProduct.map_tmul]
      rfl
    rw [hval]
    exact hmem
  · -- Reverse inclusion using the inverse equivalence.
    rw [Z2B, Submodule.span_le]
    rintro t ⟨x', y', hxy', rfl⟩
    have hxy : μ (e.symm x') (e.symm y') = 0 := by
      have hval : e (μ (e.symm x') (e.symm y')) = 0 := by
        rw [← h (e.symm x') (e.symm y'), e.apply_symm_apply, e.apply_symm_apply, hxy']
      exact e.map_eq_zero_iff.mp hval
    have hmem : e.symm x' ⊗ₜ[F] e.symm y' ∈ Z2B μ := tmul_mem_Z2B hxy
    have himg : TensorProduct.map e.toLinearMap e.toLinearMap
        (e.symm x' ⊗ₜ[F] e.symm y') = x' ⊗ₜ[F] y' := by
      rw [TensorProduct.map_tmul]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [← himg]
    exact Submodule.mem_map_of_mem hmem

/-- Zero-product balancedness is invariant under a linear equivalence
intertwining two bilinear multiplications. -/
lemma isZPBBilin_congr_equiv {A' : Type*} [AddCommGroup A'] [Module F A']
    (e : A ≃ₗ[F] A') (μ : A →ₗ[F] A →ₗ[F] A) (μ' : A' →ₗ[F] A' →ₗ[F] A')
    (h : ∀ x y, μ' (e x) (e y) = e (μ x y)) :
    IsZPBBilin μ ↔ IsZPBBilin μ' := by
  have hZ := map_Z2B e μ μ' h
  constructor
  · intro hbal a' b' c'
    -- Map the associator tensor from the sources back to the target.
    have hmem : (μ (e.symm a') (e.symm b')) ⊗ₜ[F] (e.symm c') -
        (e.symm a') ⊗ₜ[F] (μ (e.symm b') (e.symm c')) ∈ Z2B μ :=
      hbal _ _ _
    have himg : TensorProduct.map e.toLinearMap e.toLinearMap
        ((μ (e.symm a') (e.symm b')) ⊗ₜ[F] (e.symm c') -
          (e.symm a') ⊗ₜ[F] (μ (e.symm b') (e.symm c'))) ∈ Z2B μ' := by
      rw [← hZ]
      exact Submodule.mem_map_of_mem hmem
    have hval : TensorProduct.map e.toLinearMap e.toLinearMap
        ((μ (e.symm a') (e.symm b')) ⊗ₜ[F] (e.symm c') -
          (e.symm a') ⊗ₜ[F] (μ (e.symm b') (e.symm c'))) =
        (μ' a' b') ⊗ₜ[F] c' - a' ⊗ₜ[F] (μ' b' c') := by
      rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change e (μ (e.symm a') (e.symm b')) ⊗ₜ[F] e (e.symm c') -
        e (e.symm a') ⊗ₜ[F] e (μ (e.symm b') (e.symm c')) =
        (μ' a') b' ⊗ₜ[F] c' - a' ⊗ₜ[F] (μ' b') c'
      have h1 : e (μ (e.symm a') (e.symm b')) = μ' (e (e.symm a')) (e (e.symm b')) :=
        (h (e.symm a') (e.symm b')).symm
      have h2 : e (μ (e.symm b') (e.symm c')) = μ' (e (e.symm b')) (e (e.symm c')) :=
        (h (e.symm b') (e.symm c')).symm
      rw [h1, h2]
      simp only [e.apply_symm_apply]
    rwa [hval] at himg
  · intro hbal a b c
    -- Map the associator tensor forward and reflect through `hZ`.
    have hmem : (μ' (e a) (e b)) ⊗ₜ[F] (e c) -
        (e a) ⊗ₜ[F] (μ' (e b) (e c)) ∈ Z2B μ' := hbal _ _ _
    have hmem' : TensorProduct.map e.toLinearMap e.toLinearMap
        ((μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c)) ∈ Z2B μ' := by
      have hval : TensorProduct.map e.toLinearMap e.toLinearMap
          ((μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c)) =
          (μ' (e a) (e b)) ⊗ₜ[F] (e c) - (e a) ⊗ₜ[F] (μ' (e b) (e c)) := by
        rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
        change e (μ a b) ⊗ₜ[F] e c - e a ⊗ₜ[F] e (μ b c) =
          (μ' (e a) (e b)) ⊗ₜ[F] e c - e a ⊗ₜ[F] (μ' (e b) (e c))
        have h3 : e (μ a b) = μ' (e a) (e b) := (h a b).symm
        have h4 : e (μ b c) = μ' (e b) (e c) := (h b c).symm
        rw [h3, h4]
      rw [hval]
      exact hmem
    rw [← hZ] at hmem'
    rcases Submodule.mem_map.mp hmem' with ⟨u, hu, heq⟩
    have hT : u = (μ a b) ⊗ₜ[F] c - a ⊗ₜ[F] (μ b c) := by
      apply tensorMap_injective_equiv e
      rw [heq]
    rw [hT] at hu
    exact hu

end Balanced

end MunnB
end Zpd
